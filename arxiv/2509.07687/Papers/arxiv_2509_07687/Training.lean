module

/- Source paper attribution (adapted work):
   Adapted from: Sebastian Schaffer and Lukas Exl, "Physics-informed low-rank neural
   operators with application to parametric elliptic PDEs", arXiv:2509.07687 (v1),
   https://arxiv.org/abs/2509.07687v1. Copyright (c) 2025 Sebastian Schaffer and Lukas Exl;
   "For the purpose of Open Access, the authors have applied a CC BY public copyright
   license to any Author Accepted Manuscript (AAM) version arising from this submission."
   Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.NumericalAnalysis.Approximation.BSpline
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import PaperLib.NumericalAnalysis.Transformer.Architecture
public import PaperLib.Probability.Distributions.WelfordVariance
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Physics-Informed Low-Rank Neural Operators: B-Spline Sampling, Welford Scaling, and Training

Formalizes Section 3 (Subsections 3.1–3.3) and the supervised/operator error functionals of
Section 4.1–4.2 of Sebastian Schaffer and Lukas Exl, *Physics-informed low-rank neural operators
with application to parametric elliptic PDEs* (`arXiv:2509.07687v1`), scoped inside
`Papers.arxiv_2509_07687`:
1. **B-spline sampling (`Section 3.1`)**: clamped uniform `univariateBSpline` and exterior
   equidistant ghost-knot `ghostUnivariateBSpline`, Cox–de Boor sparsity (`≤ K`),
   `tensorBSplineBasis` / `ghostTensorBSplineBasis` and `evalBSplineAnsatz` /
   `evalGhostBSplineAnsatz` on `closedBox lo hi`, multivariate sparsity (`≤ K ^ d`),
   basis-dimension formulas, convex-hull and Darcy `(1 / 5, 1)` bounds, sharpness of `max |a| |b|`,
   Borel measurability, and the $L^\infty(\Omega)$ bound.
2. **Sensor standardization & Welford's algorithm (`Section 3.2`)**: `sensorMean` and `sensorVar`
   instantiating `NeuralNetwork.coordMean` / `NeuralNetwork.coordVar` (and linked to
   `ProbabilityTheory.sampleMean` / `ProbabilityTheory.sampleVariance`), `sensorM2`,
   `standardizeSensor`, and Welford's online/batch-incremental variance algorithm imported from
   `PaperLib.Probability.Distributions.WelfordVariance`.
3. **Penalty framework & error metrics (`Section 3.3`, `Section 4.1–4.2`)**: `batchPDELoss`,
   `batchBoundaryLoss`, `batchPILoss`, `penaltySchedule` (`defaultInitialPenalty = 1 / 10`),
   supervised MSE/RMSE (`batchFittingMSE`, `batchFittingRMSE`), and `empiricalOperatorL2Error`.

## Main declarations

* `univariateBSpline`, `sum_univariateBSpline_eq_one`, `card_support_univariateBSpline_le`,
  `ghostUniformKnot`, `ghostUnivariateBSpline`, `sum_ghostUnivariateBSpline_eq_one_Ico`,
  `sum_ghostUnivariateBSpline_eq_one`, `card_support_ghostUnivariateBSpline_le`,
  `closedBox`, `tensorBSplineBasis`, `evalBSplineAnsatz`, `ghostTensorBSplineBasis`,
  `evalGhostBSplineAnsatz`, `card_tensorBSpline_index`,
  `card_tensorBSpline_index_isotropic`, `figure1_bspline_basis_card`,
  `section4_source_bspline_basis_card`, `section4_darcy_bspline_basis_card`,
  `sum_tensorBSplineBasis_eq_one`, `card_support_tensorBSplineBasis_le`,
  `sum_ghostTensorBSplineBasis_eq_one`, `card_support_ghostTensorBSplineBasis_le`,
  `evalBSplineAnsatz_mem_Icc`, `abs_evalBSplineAnsatz_le_max`, `eLpNorm_top_evalBSplineAnsatz_le`,
  `evalGhostBSplineAnsatz_mem_Icc`, `abs_evalGhostBSplineAnsatz_le_max`,
  `eLpNorm_top_evalGhostBSplineAnsatz_le`, `evalGhostBSplineAnsatz_mem_Ioo_darcy`,
  `lt_evalBSplineAnsatz_of_forall_lt`, `evalBSplineAnsatz_mem_Ioo_darcy`,
  `evalBSplineAnsatz_const`, `exists_abs_evalBSplineAnsatz_eq_max`
* `sensorMean`, `sensorM2`, `sensorVar`, `standardizeSensor`, `sensorMean_standardizeSensor`,
  `sensorVar_standardizeSensor`, `WelfordState`, `WelfordState.empty`, `WelfordState.push`,
  `WelfordState.merge`, `welfordList`, `welfordFin`, `welfordList_mean`, `welfordList_m2`,
  `welfordFin_mean`, `welfordFin_m2`, `welfordFin_m2_div`, `welfordList_append_eq_merge`
* `batchPDELoss`, `batchBoundaryLoss`, `batchPILoss`, `defaultInitialPenalty`, `penaltySchedule`,
  `batchPILoss_eq_zero_iff`, `isMinOn_batchPILoss_of_exact`, `batchPILoss_mono_penalty`,
  `batchPILoss_mono_penaltySchedule`, `batchFittingMSE`, `batchFittingRMSE`, `batchFittingRMSE_sq`,
  `batchFittingRMSE_singleton_eq_rootMeanSquareError`, `empiricalOperatorL2Error`,
  `empiricalOperatorL2Error_triangle`, `empiricalOperatorL2Error_eq_zero_iff`

## Source correspondence

`main_arxiv.tex` (`arXiv:2509.07687v1`):
* **Section 3.1 (`main_arxiv.tex:242–258`), Section 4 (`main_arxiv.tex:288, 425–437`)**:
  `univariateBSpline`, `ghostUnivariateBSpline`, `card_support_univariateBSpline_le`,
  `card_support_ghostUnivariateBSpline_le`, `tensorBSplineBasis`, `ghostTensorBSplineBasis`,
  `evalBSplineAnsatz`, `evalGhostBSplineAnsatz`, `card_tensorBSpline_index`,
  `card_tensorBSpline_index_isotropic`, `figure1_bspline_basis_card`,
  `section4_source_bspline_basis_card`, `section4_darcy_bspline_basis_card`,
  `card_support_tensorBSplineBasis_le`, `eLpNorm_top_evalBSplineAnsatz_le`,
  `evalBSplineAnsatz_mem_Ioo_darcy`.
* **Section 3.2 (`main_arxiv.tex:259–261`)**: `sensorMean`, `sensorVar`, `standardizeSensor`,
  `sensorMean_standardizeSensor`, `sensorVar_standardizeSensor`, `WelfordState`, `welfordList`,
  `welfordFin`, `welfordFin_m2_div`, `welfordList_append_eq_merge`.
* **Section 3.3 (`main_arxiv.tex:262–282`) & Section 4.1–4.2 (`main_arxiv.tex:296–366`)**:
  `batchPDELoss`, `batchBoundaryLoss`, `batchPILoss`, `batchPILoss_eq_zero_iff`,
  `isMinOn_batchPILoss_of_exact`, `penaltySchedule`, `batchFittingMSE`, `batchFittingRMSE`,
  `empiricalOperatorL2Error`, `empiricalOperatorL2Error_triangle`.

## Formalization notes

* **Section 3.1 (`main_arxiv.tex:251–254`)**: Line 251 writes $(r_i + K)^d$ while line 253 sums over
  per-axis knot counts $r_1, \dots, r_d$; we formalize both $\prod_{j=1}^d (r_j + K)$ and
  $(r_0 + K)^d$. For $r$ interior equidistant knots on $[a, b]$ and order $K \ge 1$, both
  exterior equidistant ghost knots (`ghostUniformKnot` / `ghostUnivariateBSpline`, with $K - 1$
  exterior ghost knots on each side, i.e. $2(K - 1) = K + 1$ total ghost knots at $K = 3$) and
  clamped repeated-endpoint knots (`univariateBSpline`, repeating $a$ and $b$ with multiplicity $K$)
  yield $r + 2K$ total knots and $r + K$ basis functions with the same partition-of-unity,
  $\le K$ Cox–de Boor sparsity, $L^\infty$ convex-hull, and Darcy $(0.2, 1)$ coefficient bounds.
* **Section 3.3 (`main_arxiv.tex:274`)**: The displayed loss $J_{\mathrm{PDE}}$ prints unbound
  $f_i(\vec{x})$ inside the sum over $y \in \vec{Y}_i$; following $\mathcal{L}(u) = f$ in $\Omega$,
  `batchPDELoss` evaluates `f i` at `y = Y i m`.
-/

public section

namespace Papers.arxiv_2509_07687

/-! ### 1. Univariate and Tensor-Product B-Spline Basis (`Section 3.1`) -/

section UnivariateBSpline

/-- Univariate clamped uniform B-spline basis function of order `K` (degree `K - 1`) on `r`
equidistant interior knots over `[a, b]`, yielding `r + K` basis functions. -/
noncomputable def univariateBSpline (r K : ℕ) (a b : ℝ) (i : Fin (r + K)) (t : ℝ) : ℝ :=
  BSpline.clampedBasis (BSpline.clampedUniformKnot (r + K - 1) (K - 1) a b)
    (K - 1) (r + K - 1) i.val t
/-- Definitional formula for `univariateBSpline`. -/
theorem univariateBSpline_def (r K : ℕ) (a b : ℝ) (i : Fin (r + K)) (t : ℝ) :
    univariateBSpline r K a b i t =
      BSpline.clampedBasis (BSpline.clampedUniformKnot (r + K - 1) (K - 1) a b)
        (K - 1) (r + K - 1) i.val t  := by rfl

/-- Nonnegativity of `univariateBSpline` across all `t : ℝ` whenever `a ≤ b`. -/
theorem univariateBSpline_nonneg {r K : ℕ} {a b : ℝ} (hab : a ≤ b) (i : Fin (r + K)) (t : ℝ) :
    0 ≤ univariateBSpline r K a b i t :=
  BSpline.clampedBasis_nonneg (BSpline.monotone_clampedUniformKnot (r + K - 1) (K - 1) hab)
    (K - 1) (r + K - 1) i.val t

/-- Global upper bound `univariateBSpline r K a b i t ≤ 1` whenever `a ≤ b`. -/
theorem univariateBSpline_le_one {r K : ℕ} {a b : ℝ} (hab : a ≤ b) (i : Fin (r + K)) (t : ℝ) :
    univariateBSpline r K a b i t ≤ 1 :=
  BSpline.clampedBasis_le_one (BSpline.monotone_clampedUniformKnot (r + K - 1) (K - 1) hab)
    (K - 1) (r + K - 1) i.val t

/-- Closed-interval partition of unity for `univariateBSpline` of order `1 ≤ K` on `[a, b]`. -/
theorem sum_univariateBSpline_eq_one {r K : ℕ} (hK : 1 ≤ K) {a b : ℝ} (hab : a < b)
    {t : ℝ} (ht : t ∈ Set.Icc a b) : ∑ i : Fin (r + K), univariateBSpline r K a b i t = 1 := by
  let g : ℕ → ℝ := fun j ↦ BSpline.clampedBasis
    (BSpline.clampedUniformKnot (r + K - 1) (K - 1) a b) (K - 1) (r + K - 1) j t
  have hsum := BSpline.sum_clampedBasis_clampedUniformKnot_eq_one
    (n := r + K - 1) (p := K - 1) (by omega) hab ht
  have hn : r + K - 1 + 1 = r + K := by omega
  change ∑ i : Fin (r + K - 1 + 1), g i.val = 1 at hsum
  change ∑ i : Fin (r + K), g i.val = 1
  rw [Fin.sum_univ_eq_sum_range g (r + K - 1 + 1), hn] at hsum
  rwa [Fin.sum_univ_eq_sum_range g (r + K)]

/-- **Cox–de Boor local-support sparsity bound**: for `1 ≤ K`, `a < b`, and every `t : ℝ`, at most
`K` of the `r + K` univariate B-spline basis functions are nonzero at `t`. -/
theorem card_support_univariateBSpline_le {r K : ℕ} (hK : 1 ≤ K) {a b : ℝ} (hab : a < b)
    (t : ℝ) : ((Finset.univ : Finset (Fin (r + K))).filter
      fun i ↦ univariateBSpline r K a b i t ≠ 0).card ≤ K := by
  let n : ℕ := r + K - 1
  let p : ℕ := K - 1
  let k : ℕ → ℝ := BSpline.clampedUniformKnot n p a b
  have hpn : p ≤ n := by omega
  have hk_mono : Monotone k := BSpline.monotone_clampedUniformKnot n p hab.le
  have hkp : k p = a := BSpline.clampedUniformKnot_of_le n p a b le_rfl
  have hkn : k (n + 1) = b := BSpline.clampedUniformKnot_of_ge hpn a b le_rfl
  have hk_lt : k p < k (n + 1) := by simpa only [hkp, hkn] using hab
  by_cases htb : t = b
  · let iLast : Fin (r + K) := ⟨n, by omega⟩
    have hsub : (Finset.univ.filter fun i : Fin (r + K) ↦ univariateBSpline r K a b i t ≠ 0) ⊆
        {iLast} := fun i hi ↦ by
      have hne := (Finset.mem_filter.mp hi).2
      have hcl : univariateBSpline r K a b i t = if i.val = n then 1 else 0 := by
        change BSpline.clampedBasis k p n i.val t = _
        rw [htb, ← hkn, BSpline.clampedBasis_right hk_lt]
      rw [hcl] at hne; rw [Finset.mem_singleton]; ext; by_contra hval
      exact hne (ite_eq_right hval)
    exact (Finset.card_le_card hsub).trans (by simp [hK])
  · have htb' : t ≠ k (n + 1) := by rwa [hkn]
    by_cases ht_mem : t ∈ Set.Ico a b
    · let S : Finset ℕ := (Finset.range (n + 1)).filter fun m ↦ k m ≤ t
      have hp_mem : p ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), by rw [hkp]; exact ht_mem.1⟩
      let m : ℕ := S.max' ⟨p, hp_mem⟩
      have hm_S : m ∈ S := Finset.max'_mem S ⟨p, hp_mem⟩
      have hm_range : m < n + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hm_S).1
      have hm_le : k m ≤ t := (Finset.mem_filter.mp hm_S).2
      have hm_lt : t < k (m + 1) := by
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hm_range) with hmn | hlt
        · rw [hmn, hkn]; exact ht_mem.2
        · by_contra hge
          exact absurd (Finset.le_max' S (m + 1) (Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega), not_lt.mp hge⟩)) (by omega)
      let active := Finset.univ.filter fun i : Fin (r + K) ↦ univariateBSpline r K a b i t ≠ 0
      have himg : active.image Fin.val ⊆ Finset.Ico (m + 1 - K) (m + 1) := fun v hv ↦ by
        rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
        have hi' : BSpline.clampedBasis k p n i.val t ≠ 0 := (Finset.mem_filter.mp hi).2
        rw [BSpline.clampedBasis_eq_basis_of_ne k p n i.val htb'] at hi'
        have hIco := BSpline.mem_Ico_of_basis_ne_zero hk_mono hi'
        have hi_upper : i.val < m + 1 := by
          by_contra hge; exact not_lt_of_ge ((hk_mono (not_lt.mp hge)).trans hIco.1) hm_lt
        have hi_lower : m < i.val + p + 1 := by
          by_contra hle; exact not_lt_of_ge hm_le (hIco.2.trans_le (hk_mono (not_lt.mp hle)))
        exact Finset.mem_Ico.mpr ⟨by omega, hi_upper⟩
      calc active.card = (active.image Fin.val).card :=
            (Finset.card_image_of_injective active Fin.val_injective).symm
        _ ≤ (Finset.Ico (m + 1 - K) (m + 1)).card := Finset.card_le_card himg
        _ ≤ K := by rw [Nat.card_Ico]; omega
    · have hemp :
          (Finset.univ.filter fun i : Fin (r + K) ↦ univariateBSpline r K a b i t ≠ 0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro i _ hne
        change BSpline.clampedBasis k p n i.val t ≠ 0 at hne
        rw [BSpline.clampedBasis_eq_basis_of_ne k p n i.val htb'] at hne
        have hIco := BSpline.mem_Ico_of_basis_ne_zero hk_mono hne
        exact ht_mem ⟨(BSpline.clampedUniformKnot_mem_Icc n p hab.le i.val).1.trans hIco.1,
          hIco.2.trans_le (BSpline.clampedUniformKnot_mem_Icc n p hab.le (i.val + p + 1)).2⟩
      rw [hemp]; exact Nat.zero_le K

/-- Exterior equidistant ghost-knot sequence on `[a, b]` for order `K` (`1 ≤ K`) and `r`
equidistant interior knots (`k (K - 1) = a`, `k (r + K) = b`, with `K - 1` exterior equidistant
ghost knots below `a` and `K - 1` above `b`, `r + 2 * K` knots in total; `main_arxiv.tex:251`). -/
noncomputable def ghostUniformKnot (r K : ℕ) (a b : ℝ) (j : ℕ) : ℝ :=
  a + ((j : ℝ) - ((K - 1 : ℕ) : ℝ)) / ((r + 1 : ℕ) : ℝ) * (b - a)

theorem ghostUniformKnot_def (r K : ℕ) (a b : ℝ) (j : ℕ) :
    ghostUniformKnot r K a b j =
      a + ((j : ℝ) - ((K - 1 : ℕ) : ℝ)) / ((r + 1 : ℕ) : ℝ) * (b - a)  := by rfl

theorem strictMono_ghostUniformKnot (r K : ℕ) {a b : ℝ} (hab : a < b) :
    StrictMono (ghostUniformKnot r K a b) := by
  intro i j hij
  simp only [ghostUniformKnot_def]
  have hba : 0 < b - a := sub_pos.mpr hab
  have hden : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
  have hij' : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
  gcongr

theorem monotone_ghostUniformKnot (r K : ℕ) {a b : ℝ} (hab : a ≤ b) :
    Monotone (ghostUniformKnot r K a b) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · intro i j _; simp [ghostUniformKnot_def]
  · exact (strictMono_ghostUniformKnot r K hlt).monotone

theorem ghostUniformKnot_left_endpoint (r K : ℕ) (a b : ℝ) :
    ghostUniformKnot r K a b (K - 1) = a := by
  simp [ghostUniformKnot_def]

theorem ghostUniformKnot_right_endpoint (r : ℕ) {K : ℕ} (hK : 1 ≤ K) (a b : ℝ) :
    ghostUniformKnot r K a b (r + K) = b := by
  have hle : K - 1 ≤ r + K := by omega
  have hsub : ((r + K : ℕ) : ℝ) - ((K - 1 : ℕ) : ℝ) = ((r + 1 : ℕ) : ℝ) := by
    have hnat : r + K - (K - 1) = r + 1 := by omega
    rw [← Nat.cast_sub hle, hnat]
  rw [ghostUniformKnot_def, hsub, div_self (by positivity), one_mul]
  ring

/-- Univariate exterior equidistant ghost-knot B-spline basis function of order `K`
(degree `K - 1`) on `r` equidistant interior knots over `[a, b]` (`main_arxiv.tex:251`). -/
noncomputable def ghostUnivariateBSpline (r K : ℕ) (a b : ℝ) (i : Fin (r + K)) (t : ℝ) : ℝ :=
  BSpline.basis (ghostUniformKnot r K a b) (K - 1) i.val t

theorem ghostUnivariateBSpline_def (r K : ℕ) (a b : ℝ) (i : Fin (r + K)) (t : ℝ) :
    ghostUnivariateBSpline r K a b i t =
      BSpline.basis (ghostUniformKnot r K a b) (K - 1) i.val t  := by rfl

theorem ghostUnivariateBSpline_nonneg {r K : ℕ} {a b : ℝ} (hab : a ≤ b)
    (i : Fin (r + K)) (t : ℝ) : 0 ≤ ghostUnivariateBSpline r K a b i t :=
  BSpline.basis_nonneg (monotone_ghostUniformKnot r K hab) (K - 1) i.val t

theorem ghostUnivariateBSpline_le_one {r K : ℕ} {a b : ℝ} (hab : a ≤ b)
    (i : Fin (r + K)) (t : ℝ) : ghostUnivariateBSpline r K a b i t ≤ 1 :=
  BSpline.basis_le_one (monotone_ghostUniformKnot r K hab) (K - 1) i.val t

/-- Half-open partition of unity `[a, b)` for `ghostUnivariateBSpline` of any order `1 ≤ K`. -/
theorem sum_ghostUnivariateBSpline_eq_one_Ico {r K : ℕ} (hK : 1 ≤ K) {a b : ℝ} (hab : a < b)
    {t : ℝ} (ht : t ∈ Set.Ico a b) :
    ∑ i : Fin (r + K), ghostUnivariateBSpline r K a b i t = 1 := by
  let g : ℕ → ℝ := fun j ↦ BSpline.basis (ghostUniformKnot r K a b) (K - 1) j t
  have hk_mono := monotone_ghostUniformKnot r K hab.le
  have hkp : ghostUniformKnot r K a b (K - 1) = a := ghostUniformKnot_left_endpoint r K a b
  have hkn : ghostUniformKnot r K a b (r + K) = b := ghostUniformKnot_right_endpoint r hK a b
  have hsum := BSpline.sum_basis_fin_eq_one hk_mono (p := K - 1) (n := r + K - 1) (by omega)
    (by rwa [hkp, show r + K - 1 + 1 = r + K by omega, hkn])
  have hn : r + K - 1 + 1 = r + K := by omega
  change ∑ i : Fin (r + K - 1 + 1), g i.val = 1 at hsum
  change ∑ i : Fin (r + K), g i.val = 1
  rw [Fin.sum_univ_eq_sum_range g (r + K - 1 + 1), hn] at hsum
  rwa [Fin.sum_univ_eq_sum_range g (r + K)]

private theorem basis_at_knot_eq_zero_of_strictMono {k : ℕ → ℝ} (hk : StrictMono k) :
    ∀ {p : ℕ}, 1 ≤ p → ∀ {m j : ℕ}, m ≤ j → BSpline.basis k p j (k m) = 0
  | 0, hp, _, _, _ => absurd hp (by decide)
  | 1, _, m, j, hmj => by
    rw [BSpline.basis_succ_apply]
    have hne1 : k (j + 1) ≠ k j := (hk (Nat.lt_succ_self j)).ne'
    have hne2 : k (j + 2) ≠ k (j + 1) := (hk (Nat.lt_succ_self (j + 1))).ne'
    rw [ite_eq_right hne1, ite_eq_right hne2]
    have hright : BSpline.basis k 0 (j + 1) (k m) = 0 := by
      rw [BSpline.basis_zero_apply, ite_eq_right]
      intro ⟨hle, _⟩
      exact absurd (hk (show m < j + 1 by omega)) (not_lt_of_ge hle)
    rcases eq_or_lt_of_le hmj with rfl | hlt
    · simp [hright]
    · have hb0 : BSpline.basis k 0 j (k m) = 0 := by
        rw [BSpline.basis_zero_apply, ite_eq_right]
        intro ⟨hle, _⟩; exact absurd (hk hlt) (not_lt_of_ge hle)
      rw [hb0, mul_zero, hright, mul_zero, add_zero]
  | p + 2, _, m, j, hmj => by
    rw [BSpline.basis_succ_apply]
    have h1 := basis_at_knot_eq_zero_of_strictMono hk (by omega : 1 ≤ p + 1) hmj
    have h2 := basis_at_knot_eq_zero_of_strictMono hk (by omega : 1 ≤ p + 1)
      (show m ≤ j + 1 by omega)
    simp [h1, h2]

/-- Closed-interval partition of unity `[a, b]` for `ghostUnivariateBSpline` of order `2 ≤ K`
(including the paper's quadratic `K = 3` splines). -/
theorem sum_ghostUnivariateBSpline_eq_one {r K : ℕ} (hK : 2 ≤ K) {a b : ℝ} (hab : a < b)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ∑ i : Fin (r + K), ghostUnivariateBSpline r K a b i t = 1 := by
  rcases eq_or_lt_of_le ht.2 with htb | hlt
  · rw [htb]
    have hk_strict := strictMono_ghostUniformKnot r K hab
    have hK1 : 1 ≤ K := by omega
    have hkp : ghostUniformKnot r K a b (K - 1) = a := ghostUniformKnot_left_endpoint r K a b
    have hkn : ghostUniformKnot r K a b (r + K) = b := ghostUniformKnot_right_endpoint r hK1 a b
    have hmem : b ∈ Set.Ico (ghostUniformKnot r K a b (K - 1))
        (ghostUniformKnot r K a b (r + K + 1)) := by
      rw [hkp]
      exact ⟨hab.le, by have h1 := hk_strict (Nat.lt_succ_self (r + K)); rwa [hkn] at h1⟩
    have hsum := BSpline.sum_basis_eq_one hk_strict.monotone (p := K - 1) (n := r + K)
      (by omega) hmem
    have hlast : BSpline.basis (ghostUniformKnot r K a b) (K - 1) (r + K) b = 0 := by
      have h0 := basis_at_knot_eq_zero_of_strictMono hk_strict (by omega : 1 ≤ K - 1)
        (le_refl (r + K))
      rwa [hkn] at h0
    rw [Finset.sum_range_succ, hlast, add_zero] at hsum
    change ∑ i : Fin (r + K), BSpline.basis (ghostUniformKnot r K a b) (K - 1) i.val b = 1
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ BSpline.basis (ghostUniformKnot r K a b) (K - 1) j b)
      (r + K)]
    exact hsum
  · exact sum_ghostUnivariateBSpline_eq_one_Ico (by omega) hab ⟨ht.1, hlt⟩

/-- **Cox–de Boor local-support sparsity bound for `ghostUnivariateBSpline`**: for `1 ≤ K`,
`a < b`, and every `t : ℝ`, at most `K` basis functions are nonzero at `t`. -/
theorem card_support_ghostUnivariateBSpline_le {r K : ℕ} (hK : 1 ≤ K) {a b : ℝ} (hab : a < b)
    (t : ℝ) : ((Finset.univ : Finset (Fin (r + K))).filter
      fun i ↦ ghostUnivariateBSpline r K a b i t ≠ 0).card ≤ K := by
  let k : ℕ → ℝ := ghostUniformKnot r K a b
  let p : ℕ := K - 1
  have hk_strict := strictMono_ghostUniformKnot r K hab
  have hk_mono := hk_strict.monotone
  let active := Finset.univ.filter fun i : Fin (r + K) ↦ ghostUnivariateBSpline r K a b i t ≠ 0
  by_cases ht_mem : t ∈ Set.Ico (k 0) (k (r + 2 * K - 1))
  · let S : Finset ℕ := (Finset.range (r + 2 * K - 1)).filter fun m ↦ k m ≤ t
    have h0_mem : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ht_mem.1⟩
    let m : ℕ := S.max' ⟨0, h0_mem⟩
    have hm_S : m ∈ S := Finset.max'_mem S ⟨0, h0_mem⟩
    have hm_range : m < r + 2 * K - 1 := Finset.mem_range.mp (Finset.mem_filter.mp hm_S).1
    have hm_le : k m ≤ t := (Finset.mem_filter.mp hm_S).2
    have hm_lt : t < k (m + 1) := by
      rcases eq_or_lt_of_le (show m + 1 ≤ r + 2 * K - 1 from hm_range) with hmn | hlt
      · rw [hmn]; exact ht_mem.2
      · by_contra hge
        exact absurd (Finset.le_max' S (m + 1) (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), not_lt.mp hge⟩)) (by omega)
    have himg : active.image Fin.val ⊆ Finset.Ico (m + 1 - K) (m + 1) := fun v hv ↦ by
      rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
      have hi' : BSpline.basis k p i.val t ≠ 0 := (Finset.mem_filter.mp hi).2
      have hIco := BSpline.mem_Ico_of_basis_ne_zero hk_mono hi'
      have hi_upper : i.val < m + 1 := by
        by_contra hge; exact not_lt_of_ge ((hk_mono (not_lt.mp hge)).trans hIco.1) hm_lt
      have hi_lower : m < i.val + p + 1 := by
        by_contra hle; exact not_lt_of_ge hm_le (hIco.2.trans_le (hk_mono (not_lt.mp hle)))
      exact Finset.mem_Ico.mpr ⟨by omega, hi_upper⟩
    calc active.card = (active.image Fin.val).card :=
          (Finset.card_image_of_injective active Fin.val_injective).symm
      _ ≤ (Finset.Ico (m + 1 - K) (m + 1)).card := Finset.card_le_card himg
      _ ≤ K := by rw [Nat.card_Ico]; omega
  · have hemp : active = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro i _ hne
      have hIco := BSpline.mem_Ico_of_basis_ne_zero hk_mono hne
      have hle_top : i.val + p + 1 ≤ r + 2 * K - 1 := by omega
      exact ht_mem ⟨(hk_mono (Nat.zero_le i.val)).trans hIco.1,
        hIco.2.trans_le (hk_mono hle_top)⟩
    change active.card ≤ K
    rw [hemp]; exact Nat.zero_le K

end UnivariateBSpline

section TensorBSpline

variable {d : ℕ}

/-- Closed axis-aligned box $\prod_{j=1}^d [\mathrm{lo}_j, \mathrm{hi}_j]$ in
`EuclideanSpace ℝ (Fin d)`. -/
def closedBox (lo hi : Fin d → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ j, x j ∈ Set.Icc (lo j) (hi j)}
/-- Definitional formula for `closedBox`. -/
theorem closedBox_def (lo hi : Fin d → ℝ) :
    closedBox lo hi = {x | ∀ j, x j ∈ Set.Icc (lo j) (hi j)}  := by rfl
@[simp, grind =]
theorem mem_closedBox {lo hi : Fin d → ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ closedBox lo hi ↔ ∀ j, x j ∈ Set.Icc (lo j) (hi j)  := by exact Iff.rfl

private lemma measurableSet_closedBox (lo hi : Fin d → ℝ) : MeasurableSet (closedBox lo hi) := by
  have heq : closedBox lo hi = ⋂ j : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x j) ⁻¹'
      Set.Icc (lo j) (hi j) := by ext x; simp
  rw [heq]
  exact (isClosed_iInter fun j ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ j)).measurableSet

/-- Multivariate tensor-product B-spline basis function on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def tensorBSplineBasis (r : Fin d → ℕ) (K : ℕ) (lo hi : Fin d → ℝ)
    (idx : ∀ j, Fin (r j + K)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  BSpline.piTensorBasis (fun j ↦ univariateBSpline (r j) K (lo j) (hi j)) idx (WithLp.ofLp x)
/-- Definitional formula for `tensorBSplineBasis`. -/
theorem tensorBSplineBasis_def (r : Fin d → ℕ) (K : ℕ) (lo hi : Fin d → ℝ)
    (idx : ∀ j, Fin (r j + K)) (x : EuclideanSpace ℝ (Fin d)) :
    tensorBSplineBasis r K lo hi idx x =
      BSpline.piTensorBasis (fun j ↦ univariateBSpline (r j) K (lo j) (hi j))
        idx (WithLp.ofLp x)  := by rfl
@[simp, grind =]
theorem tensorBSplineBasis_apply (r : Fin d → ℕ) (K : ℕ) (lo hi : Fin d → ℝ)
    (idx : ∀ j, Fin (r j + K)) (x : EuclideanSpace ℝ (Fin d)) :
    tensorBSplineBasis r K lo hi idx x =
      ∏ j : Fin d, univariateBSpline (r j) K (lo j) (hi j) (idx j) (x j)  := by rfl

/-- Anisotropic tensor-product B-spline basis count `∏ j, (r j + K)`. -/
theorem card_tensorBSpline_index (r : Fin d → ℕ) (K : ℕ) :
    Fintype.card (∀ j, Fin (r j + K)) = ∏ j : Fin d, (r j + K) := by
  simp only [Fintype.card_pi, Fintype.card_fin]
/-- Isotropic tensor-product B-spline basis count `(r₀ + K) ^ d`. -/
theorem card_tensorBSpline_index_isotropic (d r₀ K : ℕ) :
    Fintype.card (Fin d → Fin (r₀ + K)) = (r₀ + K) ^ d := by
  simp only [Fintype.card_fun, Fintype.card_fin]
/-- Figure 1 benchmark dimension (`d = 1`, `r = 7`, `K = 3`): `7 + 3 = 10` basis functions. -/
theorem figure1_bspline_basis_card : Fintype.card (Fin 1 → Fin (7 + 3)) = 10 := by
  rw [card_tensorBSpline_index_isotropic]; norm_num
/-- Section 4 source B-spline space dimension (`d = 2`, `r = 10`, `K = 3`): `(10 + 3) ^ 2 = 169`. -/
theorem section4_source_bspline_basis_card : Fintype.card (Fin 2 → Fin (10 + 3)) = 169 := by
  rw [card_tensorBSpline_index_isotropic]; norm_num
/-- Section 4.4 Darcy B-spline space dimension (`d = 2`, `r = 5`, `K = 3`): `(5 + 3) ^ 2 = 64`. -/
theorem section4_darcy_bspline_basis_card : Fintype.card (Fin 2 → Fin (5 + 3)) = 64 := by
  rw [card_tensorBSpline_index_isotropic]; norm_num

section BasisBounds

variable {r : Fin d → ℕ} {K : ℕ} {lo hi : Fin d → ℝ}

/-- Nonnegativity of `tensorBSplineBasis` whenever `∀ j, lo j ≤ hi j`. -/
theorem tensorBSplineBasis_nonneg (hlo : ∀ j, lo j ≤ hi j) (idx : ∀ j, Fin (r j + K))
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ tensorBSplineBasis r K lo hi idx x :=
  BSpline.piTensorBasis_nonneg (fun j i ↦ univariateBSpline_nonneg (hlo j) i (x j)) idx

/-- Upper bound `tensorBSplineBasis r K lo hi idx x ≤ 1` whenever `∀ j, lo j ≤ hi j`. -/
theorem tensorBSplineBasis_le_one (hlo : ∀ j, lo j ≤ hi j) (idx : ∀ j, Fin (r j + K))
    (x : EuclideanSpace ℝ (Fin d)) : tensorBSplineBasis r K lo hi idx x ≤ 1 :=
  BSpline.piTensorBasis_le_one (fun j i ↦ univariateBSpline_nonneg (hlo j) i (x j))
    (fun j i ↦ univariateBSpline_le_one (hlo j) i (x j)) idx

/-- Partition of unity for `tensorBSplineBasis` on `closedBox lo hi`. -/
theorem sum_tensorBSplineBasis_eq_one (r : Fin d → ℕ) (hK : 1 ≤ K) (hlo : ∀ j, lo j < hi j)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closedBox lo hi) :
    ∑ idx : ∀ j, Fin (r j + K), tensorBSplineBasis r K lo hi idx x = 1 :=
  BSpline.sum_piTensorBasis_eq_one fun j ↦ sum_univariateBSpline_eq_one hK (hlo j) (hx j)

/-- **Multivariate Cox–de Boor sparsity bound**: for `1 ≤ K`, `∀ j, lo j < hi j`, and any query
point `x`, at most `K ^ d` tensor-product basis functions are nonzero at `x`. -/
theorem card_support_tensorBSplineBasis_le (r : Fin d → ℕ) (hK : 1 ≤ K)
    (hlo : ∀ j, lo j < hi j) (x : EuclideanSpace ℝ (Fin d)) :
    ((Finset.univ : Finset (∀ j, Fin (r j + K))).filter
      fun idx ↦ tensorBSplineBasis r K lo hi idx x ≠ 0).card ≤ K ^ d := by
  let S : ∀ j : Fin d, Finset (Fin (r j + K)) := fun j ↦
    Finset.univ.filter fun i ↦ univariateBSpline (r j) K (lo j) (hi j) i (x j) ≠ 0
  have hsub : (Finset.univ.filter fun idx : ∀ j, Fin (r j + K) ↦
      tensorBSplineBasis r K lo hi idx x ≠ 0) ⊆ Fintype.piFinset S := fun idx hidx ↦ by
    have hprod := (Finset.mem_filter.mp hidx).2
    rw [tensorBSplineBasis_apply, Finset.prod_ne_zero_iff] at hprod
    exact Fintype.mem_piFinset.mpr fun j ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprod j (Finset.mem_univ j)⟩
  calc (Finset.univ.filter fun idx : ∀ j, Fin (r j + K) ↦
          tensorBSplineBasis r K lo hi idx x ≠ 0).card
      ≤ (Fintype.piFinset S).card := Finset.card_le_card hsub
    _ = ∏ j : Fin d, (S j).card := Fintype.card_piFinset S
    _ ≤ ∏ _j : Fin d, K :=
      Finset.prod_le_prod fun j _ ↦ card_support_univariateBSpline_le hK (hlo j) (x j)
    _ = K ^ d := by simp

end BasisBounds

/-- Tensor-product B-spline ansatz expansion
$f(x) = \sum_{\mathrm{idx}} \mathcal{C}_{\mathrm{idx}}\, \rho_{\mathrm{idx}}(x)$. -/
noncomputable def evalBSplineAnsatz (r : Fin d → ℕ) (K : ℕ) (lo hi : Fin d → ℝ)
    (C : (∀ j, Fin (r j + K)) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ idx, C idx * tensorBSplineBasis r K lo hi idx x
/-- Definitional formula for `evalBSplineAnsatz`. -/
theorem evalBSplineAnsatz_def (r : Fin d → ℕ) (K : ℕ) (lo hi : Fin d → ℝ)
    (C : (∀ j, Fin (r j + K)) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    evalBSplineAnsatz r K lo hi C x = ∑ idx, C idx * tensorBSplineBasis r K lo hi idx x  := by rfl

section AnsatzBounds

variable {r : Fin d → ℕ} {K : ℕ} {lo hi : Fin d → ℝ}

/-- Constant reproduction on `closedBox lo hi` when `1 ≤ K` and `∀ j, lo j < hi j`. -/
theorem evalBSplineAnsatz_const (hK : 1 ≤ K) (hlo : ∀ j, lo j < hi j) (c : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closedBox lo hi) :
    evalBSplineAnsatz r K lo hi (fun _ ↦ c) x = c := by
  rw [evalBSplineAnsatz_def, ← Finset.mul_sum, sum_tensorBSplineBasis_eq_one r hK hlo hx, mul_one]

/-- **Convex-hull interval containment**: if `1 ≤ K`, `∀ j, lo j < hi j`, and every `C idx` lies
in `[a, b]`, then `evalBSplineAnsatz r K lo hi C x ∈ [a, b]` on `closedBox lo hi`. -/
theorem evalBSplineAnsatz_mem_Icc (hK : 1 ≤ K) (hlo : ∀ j, lo j < hi j)
    {C : (∀ j, Fin (r j + K)) → ℝ} {a b : ℝ} (hC : ∀ idx, C idx ∈ Set.Icc a b)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closedBox lo hi) :
    evalBSplineAnsatz r K lo hi C x ∈ Set.Icc a b := by
  have hb : ∀ idx, 0 ≤ tensorBSplineBasis r K lo hi idx x := fun idx ↦
    tensorBSplineBasis_nonneg (fun j ↦ (hlo j).le) idx x
  have hsum := sum_tensorBSplineBasis_eq_one r hK hlo hx
  refine ⟨?_, ?_⟩
  · calc a = ∑ idx, a * tensorBSplineBasis r K lo hi idx x := by
          rw [← Finset.mul_sum, hsum, mul_one]
      _ ≤ ∑ idx, C idx * tensorBSplineBasis r K lo hi idx x :=
          Finset.sum_le_sum fun idx _ ↦ mul_le_mul_of_nonneg_right (hC idx).1 (hb idx)
  · calc ∑ idx, C idx * tensorBSplineBasis r K lo hi idx x
        ≤ ∑ idx, b * tensorBSplineBasis r K lo hi idx x :=
          Finset.sum_le_sum fun idx _ ↦ mul_le_mul_of_nonneg_right (hC idx).2 (hb idx)
      _ = b := by rw [← Finset.mul_sum, hsum, mul_one]

/-- **Pointwise supremum bound**: if `1 ≤ K`, `∀ j, lo j < hi j`, and `∀ idx, C idx ∈ [a, b]`,
then `|evalBSplineAnsatz r K lo hi C x| ≤ max |a| |b|` for all `x ∈ closedBox lo hi`. -/
theorem abs_evalBSplineAnsatz_le_max (hK : 1 ≤ K) (hlo : ∀ j, lo j < hi j)
    {C : (∀ j, Fin (r j + K)) → ℝ} {a b : ℝ} (hC : ∀ idx, C idx ∈ Set.Icc a b)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closedBox lo hi) :
    |evalBSplineAnsatz r K lo hi C x| ≤ max |a| |b| := by
  have hmem := evalBSplineAnsatz_mem_Icc hK hlo hC hx
  exact abs_le.mpr ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hmem.1],
    hmem.2.trans ((le_abs_self b).trans (le_max_right |a| |b|))⟩

/-- **Sharpness of `max |a| |b|`**: whenever `1 ≤ K`, `∀ j, lo j < hi j`, and `a ≤ b`, some `C`
valued in `[a, b]` attains `|evalBSplineAnsatz r K lo hi C x| = max |a| |b|` on
`closedBox lo hi`. -/
theorem exists_abs_evalBSplineAnsatz_eq_max (r : Fin d → ℕ) (hK : 1 ≤ K)
    (hlo : ∀ j, lo j < hi j) {a b : ℝ} (hab : a ≤ b) :
    ∃ C : (∀ j, Fin (r j + K)) → ℝ, (∀ idx, C idx ∈ Set.Icc a b) ∧
      ∀ x ∈ closedBox lo hi, |evalBSplineAnsatz r K lo hi C x| = max |a| |b| := by
  rcases le_total |a| |b| with hle | hge
  · exact ⟨fun _ ↦ b, fun _ ↦ ⟨hab, le_rfl⟩, fun x hx ↦ by
      rw [evalBSplineAnsatz_const hK hlo b hx, max_eq_right hle]⟩
  · exact ⟨fun _ ↦ a, fun _ ↦ ⟨le_rfl, hab⟩, fun x hx ↦ by
      rw [evalBSplineAnsatz_const hK hlo a hx, max_eq_left hge]⟩

/-- **Strict lower bound for PDE coefficients**: if `1 ≤ K`, `∀ j, lo j < hi j`, and
`∀ idx, c_min < C idx`, then `c_min < evalBSplineAnsatz r K lo hi C x` on `closedBox lo hi`. -/
theorem lt_evalBSplineAnsatz_of_forall_lt (hK : 1 ≤ K) (hlo : ∀ j, lo j < hi j)
    {C : (∀ j, Fin (r j + K)) → ℝ} {c_min : ℝ} (hC : ∀ idx, c_min < C idx)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closedBox lo hi) :
    c_min < evalBSplineAnsatz r K lo hi C x := by
  have hb : ∀ idx, 0 ≤ tensorBSplineBasis r K lo hi idx x := fun idx ↦
    tensorBSplineBasis_nonneg (fun j ↦ (hlo j).le) idx x
  have hsum := sum_tensorBSplineBasis_eq_one r hK hlo hx
  have hex_pos : ∃ idx, 0 < tensorBSplineBasis r K lo hi idx x := by
    by_contra hnot; push Not at hnot
    have hzero : ∀ idx, tensorBSplineBasis r K lo hi idx x = 0 := fun idx ↦
      le_antisymm (hnot idx) (hb idx)
    simp_rw [hzero] at hsum; norm_num at hsum
  obtain ⟨idx₀, hpos₀⟩ := hex_pos
  calc c_min = ∑ idx, c_min * tensorBSplineBasis r K lo hi idx x := by
        rw [← Finset.mul_sum, hsum, mul_one]
    _ < ∑ idx, C idx * tensorBSplineBasis r K lo hi idx x :=
        Finset.sum_lt_sum (fun idx _ ↦ mul_le_mul_of_nonneg_right (hC idx).le (hb idx))
          ⟨idx₀, Finset.mem_univ idx₀, mul_lt_mul_of_pos_right (hC idx₀) hpos₀⟩

/-- **Strict open-interval preservation**: `∀ idx, C idx ∈ Set.Ioo a b` implies
`evalBSplineAnsatz r K lo hi C x ∈ Set.Ioo a b` on `closedBox lo hi`. -/
theorem evalBSplineAnsatz_mem_Ioo (hK : 1 ≤ K) (hlo : ∀ j, lo j < hi j)
    {C : (∀ j, Fin (r j + K)) → ℝ} {a b : ℝ} (hC : ∀ idx, C idx ∈ Set.Ioo a b)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closedBox lo hi) :
    evalBSplineAnsatz r K lo hi C x ∈ Set.Ioo a b := by
  refine ⟨lt_evalBSplineAnsatz_of_forall_lt hK hlo (fun idx ↦ (hC idx).1) hx, ?_⟩
  have hneg := lt_evalBSplineAnsatz_of_forall_lt hK hlo (C := -C) (c_min := -b)
    (fun idx ↦ neg_lt_neg (hC idx).2) hx
  have heq : evalBSplineAnsatz r K lo hi (-C) x = -evalBSplineAnsatz r K lo hi C x := by
    simp only [evalBSplineAnsatz_def, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  linarith

/-- Section 4.4 Darcy diffusion-coefficient range guarantee: coefficients in `(1 / 5, 1)` keep
`evalBSplineAnsatz` strictly inside `(1 / 5, 1)` across `closedBox lo hi`. -/
theorem evalBSplineAnsatz_mem_Ioo_darcy (hK : 1 ≤ K) (hlo : ∀ j, lo j < hi j)
    {C : (∀ j, Fin (r j + K)) → ℝ} (hC : ∀ idx, C idx ∈ Set.Ioo (1 / 5 : ℝ) 1)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closedBox lo hi) :
    evalBSplineAnsatz r K lo hi C x ∈ Set.Ioo (1 / 5 : ℝ) 1 :=
  evalBSplineAnsatz_mem_Ioo hK hlo hC hx

end AnsatzBounds

/-! #### Borel Measurability and Measure-Theoretic $L^\infty(\Omega)$ Bound -/

/-- Every Cox–de Boor B-spline `BSpline.basis k p i` is Borel measurable on `ℝ`. -/
theorem measurable_bsplineBasis (k : ℕ → ℝ) (p i : ℕ) : Measurable (BSpline.basis k p i) := by
  induction p generalizing i with
  | zero =>
    rw [BSpline.basis_zero_def]
    have hset : {x : ℝ | k i ≤ x ∧ x < k (i + 1)} = Set.Ico (k i) (k (i + 1)) := rfl
    exact Measurable.ite (hset ▸ measurableSet_Ico) measurable_const measurable_const
  | succ p ih =>
    rw [funext (BSpline.basis_succ_apply k p i)]; refine Measurable.add ?_ ?_
    · split_ifs; · exact measurable_const
      · exact ((measurable_id.sub measurable_const).div_const _).mul (ih i)
    · split_ifs; · exact measurable_const
      · exact ((measurable_const.sub measurable_id).div_const _).mul (ih (i + 1))
/-- Every right-clamped B-spline `BSpline.clampedBasis k p n i` is Borel measurable on `ℝ`. -/
theorem measurable_bsplineClampedBasis (k : ℕ → ℝ) (p n i : ℕ) :
    Measurable (BSpline.clampedBasis k p n i) := by
  rw [funext (BSpline.clampedBasis_def k p n i)]
  have hset : {x : ℝ | x = k (n + 1) ∧ k p < k (n + 1)} =
      ({k (n + 1)} : Set ℝ) ∩ {x : ℝ | k p < k (n + 1)} := by ext x; simp
  exact Measurable.ite (hset ▸ (measurableSet_singleton _).inter (MeasurableSet.const _))
    measurable_const (measurable_bsplineBasis k p i)
/-- Every `univariateBSpline r K a b i` is Borel measurable on `ℝ`. -/
theorem measurable_univariateBSpline (r K : ℕ) (a b : ℝ) (i : Fin (r + K)) :
    Measurable (univariateBSpline r K a b i) := measurable_bsplineClampedBasis _ _ _ _
/-- Every `tensorBSplineBasis r K lo hi idx` is Borel measurable on `EuclideanSpace ℝ (Fin d)`. -/
theorem measurable_tensorBSplineBasis (r : Fin d → ℕ) (K : ℕ) (lo hi : Fin d → ℝ)
    (idx : ∀ j, Fin (r j + K)) : Measurable (tensorBSplineBasis r K lo hi idx) := by
  rw [funext (tensorBSplineBasis_apply r K lo hi idx)]
  exact Finset.measurable_prod Finset.univ fun j _ ↦
    (measurable_univariateBSpline (r j) K (lo j) (hi j) (idx j)).comp
      (PiLp.continuous_apply 2 _ j).measurable
/-- Every `evalBSplineAnsatz r K lo hi C` is Borel measurable on `EuclideanSpace ℝ (Fin d)`. -/
theorem measurable_evalBSplineAnsatz (r : Fin d → ℕ) (K : ℕ) (lo hi : Fin d → ℝ)
    (C : (∀ j, Fin (r j + K)) → ℝ) : Measurable (evalBSplineAnsatz r K lo hi C) :=
  Finset.measurable_sum Finset.univ fun idx _ ↦
    measurable_const.mul (measurable_tensorBSplineBasis r K lo hi idx)

/-- **Measure-theoretic $L^\infty(\Omega)$ bound**: if `1 ≤ K`, `∀ j, lo j < hi j`,
`∀ idx, C idx ∈ [a, b]`, and `Ω ⊆ closedBox lo hi`, then
`eLpNorm (evalBSplineAnsatz r K lo hi C) ⊤ (volume.restrict Ω) ≤ ENNReal.ofReal (max |a| |b|)`. -/
theorem eLpNorm_top_evalBSplineAnsatz_le {r : Fin d → ℕ} {K : ℕ} (hK : 1 ≤ K)
    {lo hi : Fin d → ℝ} (hlo : ∀ j, lo j < hi j)
    {C : (∀ j, Fin (r j + K)) → ℝ} {a b : ℝ} (hC : ∀ idx, C idx ∈ Set.Icc a b)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : Ω ⊆ closedBox lo hi) :
    MeasureTheory.eLpNorm (evalBSplineAnsatz r K lo hi C) ⊤
      (MeasureTheory.volume.restrict Ω) ≤ ENNReal.ofReal (max |a| |b|) := by
  refine (MeasureTheory.eLpNorm_mono_measure _
    (MeasureTheory.Measure.restrict_mono hΩ le_rfl)).trans ?_
  rw [MeasureTheory.eLpNorm_exponent_top
    (measurable_evalBSplineAnsatz r K lo hi C).aestronglyMeasurable]
  refine MeasureTheory.eLpNormEssSup_le_of_ae_bound ?_
  filter_upwards [MeasureTheory.ae_restrict_mem (measurableSet_closedBox lo hi)] with x hx
  simpa only [Real.norm_eq_abs] using abs_evalBSplineAnsatz_le_max hK hlo hC hx

/-! #### Exterior Equidistant Ghost-Knot Tensor-Product B-Spline Basis (`Section 3.1`) -/

/-- Multivariate tensor-product B-spline basis built from `ghostUnivariateBSpline`
(`main_arxiv.tex:251`). -/
noncomputable def ghostTensorBSplineBasis (r : Fin d → ℕ) (K : ℕ) (lo hi : Fin d → ℝ)
    (idx : ∀ j, Fin (r j + K)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  BSpline.piTensorBasis (fun j ↦ ghostUnivariateBSpline (r j) K (lo j) (hi j)) idx
    (WithLp.ofLp x)

theorem ghostTensorBSplineBasis_def (r : Fin d → ℕ) (K : ℕ) (lo hi : Fin d → ℝ)
    (idx : ∀ j, Fin (r j + K)) (x : EuclideanSpace ℝ (Fin d)) :
    ghostTensorBSplineBasis r K lo hi idx x =
      BSpline.piTensorBasis (fun j ↦ ghostUnivariateBSpline (r j) K (lo j) (hi j))
        idx (WithLp.ofLp x)  := by rfl

@[simp, grind =]
theorem ghostTensorBSplineBasis_apply (r : Fin d → ℕ) (K : ℕ) (lo hi : Fin d → ℝ)
    (idx : ∀ j, Fin (r j + K)) (x : EuclideanSpace ℝ (Fin d)) :
    ghostTensorBSplineBasis r K lo hi idx x =
      ∏ j : Fin d, ghostUnivariateBSpline (r j) K (lo j) (hi j) (idx j) (x j)  := by rfl

theorem ghostTensorBSplineBasis_nonneg {r : Fin d → ℕ} {K : ℕ} {lo hi : Fin d → ℝ}
    (hlo : ∀ j, lo j ≤ hi j) (idx : ∀ j, Fin (r j + K)) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ghostTensorBSplineBasis r K lo hi idx x :=
  BSpline.piTensorBasis_nonneg (fun j i ↦ ghostUnivariateBSpline_nonneg (hlo j) i (x j)) idx

theorem ghostTensorBSplineBasis_le_one {r : Fin d → ℕ} {K : ℕ} {lo hi : Fin d → ℝ}
    (hlo : ∀ j, lo j ≤ hi j) (idx : ∀ j, Fin (r j + K)) (x : EuclideanSpace ℝ (Fin d)) :
    ghostTensorBSplineBasis r K lo hi idx x ≤ 1 :=
  BSpline.piTensorBasis_le_one (fun j i ↦ ghostUnivariateBSpline_nonneg (hlo j) i (x j))
    (fun j i ↦ ghostUnivariateBSpline_le_one (hlo j) i (x j)) idx

/-- Closed-box partition of unity for `ghostTensorBSplineBasis` of order `2 ≤ K`. -/
theorem sum_ghostTensorBSplineBasis_eq_one (r : Fin d → ℕ) {K : ℕ} (hK : 2 ≤ K)
    {lo hi : Fin d → ℝ} (hlo : ∀ j, lo j < hi j) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ closedBox lo hi) :
    ∑ idx : ∀ j, Fin (r j + K), ghostTensorBSplineBasis r K lo hi idx x = 1 :=
  BSpline.sum_piTensorBasis_eq_one fun j ↦ sum_ghostUnivariateBSpline_eq_one hK (hlo j) (hx j)

/-- **Multivariate Cox–de Boor sparsity bound** for `ghostTensorBSplineBasis`: at most `K ^ d`
basis functions are nonzero at any query point `x`. -/
theorem card_support_ghostTensorBSplineBasis_le (r : Fin d → ℕ) {K : ℕ} (hK : 1 ≤ K)
    {lo hi : Fin d → ℝ} (hlo : ∀ j, lo j < hi j) (x : EuclideanSpace ℝ (Fin d)) :
    ((Finset.univ : Finset (∀ j, Fin (r j + K))).filter
      fun idx ↦ ghostTensorBSplineBasis r K lo hi idx x ≠ 0).card ≤ K ^ d := by
  let S : ∀ j : Fin d, Finset (Fin (r j + K)) := fun j ↦
    Finset.univ.filter fun i ↦ ghostUnivariateBSpline (r j) K (lo j) (hi j) i (x j) ≠ 0
  have hsub : (Finset.univ.filter fun idx : ∀ j, Fin (r j + K) ↦
      ghostTensorBSplineBasis r K lo hi idx x ≠ 0) ⊆ Fintype.piFinset S := fun idx hidx ↦ by
    have hprod := (Finset.mem_filter.mp hidx).2
    rw [ghostTensorBSplineBasis_apply, Finset.prod_ne_zero_iff] at hprod
    exact Fintype.mem_piFinset.mpr fun j ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprod j (Finset.mem_univ j)⟩
  calc (Finset.univ.filter fun idx : ∀ j, Fin (r j + K) ↦
          ghostTensorBSplineBasis r K lo hi idx x ≠ 0).card
      ≤ (Fintype.piFinset S).card := Finset.card_le_card hsub
    _ = ∏ j : Fin d, (S j).card := Fintype.card_piFinset S
    _ ≤ ∏ _j : Fin d, K :=
      Finset.prod_le_prod fun j _ ↦ card_support_ghostUnivariateBSpline_le hK (hlo j) (x j)
    _ = K ^ d := by simp

/-- Tensor-product B-spline ansatz using exterior equidistant ghost knots (`main_arxiv.tex:251`). -/
noncomputable def evalGhostBSplineAnsatz (r : Fin d → ℕ) (K : ℕ) (lo hi : Fin d → ℝ)
    (C : (∀ j, Fin (r j + K)) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ idx, C idx * ghostTensorBSplineBasis r K lo hi idx x

theorem evalGhostBSplineAnsatz_def (r : Fin d → ℕ) (K : ℕ) (lo hi : Fin d → ℝ)
    (C : (∀ j, Fin (r j + K)) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    evalGhostBSplineAnsatz r K lo hi C x =
      ∑ idx, C idx * ghostTensorBSplineBasis r K lo hi idx x  := by rfl

theorem evalGhostBSplineAnsatz_const {r : Fin d → ℕ} {K : ℕ} (hK : 2 ≤ K)
    {lo hi : Fin d → ℝ} (hlo : ∀ j, lo j < hi j) (c : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closedBox lo hi) :
    evalGhostBSplineAnsatz r K lo hi (fun _ ↦ c) x = c := by
  rw [evalGhostBSplineAnsatz_def, ← Finset.mul_sum,
    sum_ghostTensorBSplineBasis_eq_one r hK hlo hx, mul_one]

theorem evalGhostBSplineAnsatz_mem_Icc {r : Fin d → ℕ} {K : ℕ} (hK : 2 ≤ K)
    {lo hi : Fin d → ℝ} (hlo : ∀ j, lo j < hi j) {C : (∀ j, Fin (r j + K)) → ℝ} {a b : ℝ}
    (hC : ∀ idx, C idx ∈ Set.Icc a b) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closedBox lo hi) :
    evalGhostBSplineAnsatz r K lo hi C x ∈ Set.Icc a b := by
  have hb : ∀ idx, 0 ≤ ghostTensorBSplineBasis r K lo hi idx x := fun idx ↦
    ghostTensorBSplineBasis_nonneg (fun j ↦ (hlo j).le) idx x
  have hsum := sum_ghostTensorBSplineBasis_eq_one r hK hlo hx
  refine ⟨?_, ?_⟩
  · calc a = ∑ idx, a * ghostTensorBSplineBasis r K lo hi idx x := by
          rw [← Finset.mul_sum, hsum, mul_one]
      _ ≤ ∑ idx, C idx * ghostTensorBSplineBasis r K lo hi idx x :=
          Finset.sum_le_sum fun idx _ ↦ mul_le_mul_of_nonneg_right (hC idx).1 (hb idx)
  · calc ∑ idx, C idx * ghostTensorBSplineBasis r K lo hi idx x
        ≤ ∑ idx, b * ghostTensorBSplineBasis r K lo hi idx x :=
          Finset.sum_le_sum fun idx _ ↦ mul_le_mul_of_nonneg_right (hC idx).2 (hb idx)
      _ = b := by rw [← Finset.mul_sum, hsum, mul_one]

theorem abs_evalGhostBSplineAnsatz_le_max {r : Fin d → ℕ} {K : ℕ} (hK : 2 ≤ K)
    {lo hi : Fin d → ℝ} (hlo : ∀ j, lo j < hi j) {C : (∀ j, Fin (r j + K)) → ℝ} {a b : ℝ}
    (hC : ∀ idx, C idx ∈ Set.Icc a b) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closedBox lo hi) :
    |evalGhostBSplineAnsatz r K lo hi C x| ≤ max |a| |b| := by
  have hmem := evalGhostBSplineAnsatz_mem_Icc hK hlo hC hx
  exact abs_le.mpr ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hmem.1],
    hmem.2.trans ((le_abs_self b).trans (le_max_right |a| |b|))⟩

theorem lt_evalGhostBSplineAnsatz_of_forall_lt {r : Fin d → ℕ} {K : ℕ} (hK : 2 ≤ K)
    {lo hi : Fin d → ℝ} (hlo : ∀ j, lo j < hi j) {C : (∀ j, Fin (r j + K)) → ℝ} {c_min : ℝ}
    (hC : ∀ idx, c_min < C idx) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closedBox lo hi) :
    c_min < evalGhostBSplineAnsatz r K lo hi C x := by
  have hb : ∀ idx, 0 ≤ ghostTensorBSplineBasis r K lo hi idx x := fun idx ↦
    ghostTensorBSplineBasis_nonneg (fun j ↦ (hlo j).le) idx x
  have hsum := sum_ghostTensorBSplineBasis_eq_one r hK hlo hx
  have hex_pos : ∃ idx, 0 < ghostTensorBSplineBasis r K lo hi idx x := by
    by_contra hnot; push Not at hnot
    have hzero : ∀ idx, ghostTensorBSplineBasis r K lo hi idx x = 0 := fun idx ↦
      le_antisymm (hnot idx) (hb idx)
    simp_rw [hzero] at hsum; norm_num at hsum
  obtain ⟨idx₀, hpos₀⟩ := hex_pos
  calc c_min = ∑ idx, c_min * ghostTensorBSplineBasis r K lo hi idx x := by
        rw [← Finset.mul_sum, hsum, mul_one]
    _ < ∑ idx, C idx * ghostTensorBSplineBasis r K lo hi idx x :=
        Finset.sum_lt_sum (fun idx _ ↦ mul_le_mul_of_nonneg_right (hC idx).le (hb idx))
          ⟨idx₀, Finset.mem_univ idx₀, mul_lt_mul_of_pos_right (hC idx₀) hpos₀⟩

theorem evalGhostBSplineAnsatz_mem_Ioo_darcy {r : Fin d → ℕ} {K : ℕ} (hK : 2 ≤ K)
    {lo hi : Fin d → ℝ} (hlo : ∀ j, lo j < hi j) {C : (∀ j, Fin (r j + K)) → ℝ}
    (hC : ∀ idx, C idx ∈ Set.Ioo (1 / 5 : ℝ) 1) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ closedBox lo hi) : evalGhostBSplineAnsatz r K lo hi C x ∈ Set.Ioo (1 / 5 : ℝ) 1 := by
  refine ⟨lt_evalGhostBSplineAnsatz_of_forall_lt hK hlo (fun idx ↦ (hC idx).1) hx, ?_⟩
  have hneg := lt_evalGhostBSplineAnsatz_of_forall_lt hK hlo (C := -C) (c_min := -1)
    (fun idx ↦ neg_lt_neg (hC idx).2) hx
  have heq : evalGhostBSplineAnsatz r K lo hi (-C) x = -evalGhostBSplineAnsatz r K lo hi C x := by
    simp only [evalGhostBSplineAnsatz_def, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  linarith

theorem measurable_ghostUnivariateBSpline (r K : ℕ) (a b : ℝ) (i : Fin (r + K)) :
    Measurable (ghostUnivariateBSpline r K a b i) := measurable_bsplineBasis _ _ _

theorem measurable_ghostTensorBSplineBasis (r : Fin d → ℕ) (K : ℕ) (lo hi : Fin d → ℝ)
    (idx : ∀ j, Fin (r j + K)) : Measurable (ghostTensorBSplineBasis r K lo hi idx) := by
  rw [funext (ghostTensorBSplineBasis_apply r K lo hi idx)]
  exact Finset.measurable_prod Finset.univ fun j _ ↦
    (measurable_ghostUnivariateBSpline (r j) K (lo j) (hi j) (idx j)).comp
      (PiLp.continuous_apply 2 _ j).measurable

theorem measurable_evalGhostBSplineAnsatz (r : Fin d → ℕ) (K : ℕ) (lo hi : Fin d → ℝ)
    (C : (∀ j, Fin (r j + K)) → ℝ) : Measurable (evalGhostBSplineAnsatz r K lo hi C) :=
  Finset.measurable_sum Finset.univ fun idx _ ↦
    measurable_const.mul (measurable_ghostTensorBSplineBasis r K lo hi idx)

theorem eLpNorm_top_evalGhostBSplineAnsatz_le {r : Fin d → ℕ} {K : ℕ} (hK : 2 ≤ K)
    {lo hi : Fin d → ℝ} (hlo : ∀ j, lo j < hi j)
    {C : (∀ j, Fin (r j + K)) → ℝ} {a b : ℝ} (hC : ∀ idx, C idx ∈ Set.Icc a b)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : Ω ⊆ closedBox lo hi) :
    MeasureTheory.eLpNorm (evalGhostBSplineAnsatz r K lo hi C) ⊤
      (MeasureTheory.volume.restrict Ω) ≤ ENNReal.ofReal (max |a| |b|) := by
  refine (MeasureTheory.eLpNorm_mono_measure _
    (MeasureTheory.Measure.restrict_mono hΩ le_rfl)).trans ?_
  rw [MeasureTheory.eLpNorm_exponent_top
    (measurable_evalGhostBSplineAnsatz r K lo hi C).aestronglyMeasurable]
  refine MeasureTheory.eLpNormEssSup_le_of_ae_bound ?_
  filter_upwards [MeasureTheory.ae_restrict_mem (measurableSet_closedBox lo hi)] with x hx
  simpa only [Real.norm_eq_abs] using abs_evalGhostBSplineAnsatz_le_max hK hlo hC hx

end TensorBSpline

/-! ### 2. Sensor Standardization and Welford's Variance Algorithm (`Section 3.2`) -/

section InputScaling

/-- Empirical mean $\bar{x} = \frac{1}{N} \sum_{i=1}^N x_i$ across `N` sensor evaluations,
instantiating `NeuralNetwork.coordMean`. -/
noncomputable abbrev sensorMean {N : ℕ} (x : Fin N → ℝ) : ℝ := NeuralNetwork.coordMean x
/-- Definitional formula for `sensorMean`. -/
theorem sensorMean_def {N : ℕ} (x : Fin N → ℝ) :
    sensorMean x = (∑ i : Fin N, x i) / (N : ℝ) := NeuralNetwork.coordMean_def x
/-- Bridge identifying `sensorMean` with `ProbabilityTheory.sampleMean`. -/
theorem sensorMean_eq_sampleMean {N : ℕ} (x : Fin N → ℝ) :
    sensorMean x = ProbabilityTheory.sampleMean x := by
  rw [sensorMean_def, ProbabilityTheory.sampleMean_apply, Fintype.card_fin]
/-- Centered sum of squares $M_2(x) = \sum_{i=1}^N (x_i - \bar{x})^2$ across `N` sensor points. -/
noncomputable def sensorM2 {N : ℕ} (x : Fin N → ℝ) : ℝ := ∑ i : Fin N, (x i - sensorMean x) ^ 2
/-- Definitional formula for `sensorM2`. -/
theorem sensorM2_def {N : ℕ} (x : Fin N → ℝ) :
    sensorM2 x = ∑ i : Fin N, (x i - sensorMean x) ^ 2  := by rfl
/-- Empirical population variance $\sigma^2(x) = M_2(x) / N$ across `N` sensor points,
instantiating `NeuralNetwork.coordVar`. -/
noncomputable abbrev sensorVar {N : ℕ} (x : Fin N → ℝ) : ℝ := NeuralNetwork.coordVar x
/-- Definitional formula for `sensorVar`. -/
theorem sensorVar_def {N : ℕ} (x : Fin N → ℝ) :
    sensorVar x = sensorM2 x / (N : ℝ) := NeuralNetwork.coordVar_def x
/-- Bridge identifying `sensorVar` with `ProbabilityTheory.sampleVariance`. -/
theorem sensorVar_eq_sampleVariance {N : ℕ} (x : Fin N → ℝ) :
    sensorVar x = ProbabilityTheory.sampleVariance x := by
  rw [sensorVar_def, sensorM2_def, ProbabilityTheory.sampleVariance_def,
    ProbabilityTheory.sampleCentralMoment_def, Fintype.card_fin]
  simp only [sensorMean_eq_sampleMean]
/-- `sensorVar` is always nonnegative. -/
theorem sensorVar_nonneg {N : ℕ} (x : Fin N → ℝ) : 0 ≤ sensorVar x :=
  NeuralNetwork.coordVar_nonneg x
/-- Standardized sensor profile $\hat{x}_i = (x_i - \bar{x}) / \sqrt{\sigma^2(x)}$. -/
noncomputable def standardizeSensor {N : ℕ} (x : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ (x i - sensorMean x) / Real.sqrt (sensorVar x)
/-- Definitional formula for `standardizeSensor`. -/
theorem standardizeSensor_def {N : ℕ} (x : Fin N → ℝ) :
    standardizeSensor x = fun i ↦ (x i - sensorMean x) / Real.sqrt (sensorVar x)  := by rfl
@[simp, grind =]
theorem standardizeSensor_apply {N : ℕ} (x : Fin N → ℝ) (i : Fin N) :
    standardizeSensor x i = (x i - sensorMean x) / Real.sqrt (sensorVar x)  := by rfl

/-- **Zero-mean normalization**: for `0 < N`, `standardizeSensor x` has zero empirical mean. -/
theorem sensorMean_standardizeSensor {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) :
    sensorMean (standardizeSensor x) = 0 := by
  have hsum : ∑ i : Fin N, (x i - sensorMean x) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      sensorMean_def, mul_div_cancel₀ _ (Nat.cast_pos.mpr hN).ne', sub_self]
  rw [sensorMean_def]
  simp_rw [standardizeSensor_apply, ← Finset.sum_div, hsum, zero_div]
/-- **Unit-variance normalization**: for `0 < N` and `0 < sensorVar x`, `standardizeSensor x` has
unit empirical variance. -/
theorem sensorVar_standardizeSensor {N : ℕ} (hN : 0 < N) {x : Fin N → ℝ}
    (hvar : 0 < sensorVar x) : sensorVar (standardizeSensor x) = 1 := by
  rw [sensorVar_def, sensorM2_def, sensorMean_standardizeSensor hN x]
  simp_rw [sub_zero, standardizeSensor_apply, div_pow, Real.sq_sqrt hvar.le, ← Finset.sum_div]
  change (∑ i : Fin N, (x i - NeuralNetwork.coordMean x) ^ 2) / NeuralNetwork.coordVar x /
      (N : ℝ) = 1
  rw [NeuralNetwork.sum_sq_sub_coordMean_eq, mul_div_assoc, div_self hvar.ne', mul_one,
    div_self (Nat.cast_pos.mpr hN).ne']

/-! #### Welford's (1962) Single-Pass and Batch-Incremental Variance Algorithm -/

/-- Accumulator state `(count, mean, m2)` imported from `ProbabilityTheory.WelfordState`. -/
abbrev WelfordState := ProbabilityTheory.WelfordState
/-- Initial empty accumulator `(0, 0, 0)` for Welford's algorithm. -/
abbrev WelfordState.empty : WelfordState := ProbabilityTheory.WelfordState.empty
/-- Single-pass Welford (1962) online update incorporating one new observation `v : ℝ`. -/
noncomputable abbrev WelfordState.push (st : WelfordState) (v : ℝ) : WelfordState :=
  ProbabilityTheory.WelfordState.push st v
/-- Chan–Golub–LeVeque exact batch merge combining two `WelfordState` accumulators. -/
noncomputable abbrev WelfordState.merge (s₁ s₂ : WelfordState) : WelfordState :=
  ProbabilityTheory.WelfordState.merge s₁ s₂
/-- Single-pass Welford fold over a list `xs : List ℝ`. -/
noncomputable abbrev welfordList (xs : List ℝ) : WelfordState := ProbabilityTheory.welfordList xs
/-- Single-pass Welford accumulator over a sensor vector `x : Fin N → ℝ`. -/
noncomputable abbrev welfordFin {N : ℕ} (x : Fin N → ℝ) : WelfordState :=
  ProbabilityTheory.welfordFin x

/-- On any nonempty list `xs ≠ []`, `welfordList` computes the exact arithmetic mean. -/
theorem welfordList_mean {xs : List ℝ} (hxs : xs ≠ []) :
    (welfordList xs).mean = xs.sum / (xs.length : ℝ) :=
  ProbabilityTheory.welfordList_mean hxs
/-- **Exact single-pass $M_2$ correctness**: `(welfordList xs).m2` equals the exact centered sum
of squares for every `xs : List ℝ`. -/
theorem welfordList_m2 (xs : List ℝ) :
    (welfordList xs).m2 = (xs.map fun v ↦ (v - (welfordList xs).mean) ^ 2).sum :=
  ProbabilityTheory.welfordList_m2 xs
/-- **Batch-merge homomorphism theorem**: `welfordList (xs ++ ys)` equals the Chan–Golub–LeVeque
`WelfordState.merge` of `welfordList xs` and `welfordList ys` for all `xs ys : List ℝ`. -/
theorem welfordList_append_eq_merge (xs ys : List ℝ) :
    welfordList (xs ++ ys) = (welfordList xs).merge (welfordList ys) :=
  ProbabilityTheory.welfordList_append_eq_merge xs ys
/-- For `0 < N`, `welfordFin x` computes the exact empirical sensor mean `sensorMean x`. -/
theorem welfordFin_mean {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) :
    (welfordFin x).mean = sensorMean x := by
  rw [sensorMean_eq_sampleMean]
  exact ProbabilityTheory.welfordFin_mean_eq_sampleMean hN x
/-- For `0 < N`, `welfordFin x` computes the exact centered sum of squares `sensorM2 x`. -/
theorem welfordFin_m2 {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) :
    (welfordFin x).m2 = sensorM2 x := by
  rw [sensorM2_def]
  simp_rw [sensorMean_eq_sampleMean]
  exact ProbabilityTheory.welfordFin_m2_eq_sum_sq hN x
/-- For `0 < N`, `(welfordFin x).m2 / N` recovers `sensorVar x`. -/
theorem welfordFin_m2_div {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) :
    (welfordFin x).m2 / (N : ℝ) = sensorVar x := by
  rw [sensorVar_eq_sampleVariance]
  exact ProbabilityTheory.welfordFin_m2_div_eq_sampleVariance hN x

end InputScaling

/-! ### 3. Penalty Framework, Supervised MSE/RMSE, and Empirical Operator $L^2$ Error -/

section PenaltyAndErrors

variable {X : Type*} {p : ℕ} {M Mb : Fin p → ℕ}

/-- Mini-batch interior PDE residual collocation loss $J_{\mathrm{PDE}}$ built from
`NeuralNetwork.physicsLoss`. Note that `main_arxiv.tex` (line 274) prints unbound $f_i(\vec{x})$
inside the sum over $y \in \vec{Y}_i$; following $\mathcal{L}(u) = f$, `f i` is evaluated at
`Y i m`. -/
noncomputable def batchPDELoss (L : (X → ℝ) → X → ℝ) (f : Fin p → X → ℝ)
    (Y : ∀ i, Fin (M i) → X) (u : Fin p → X → ℝ) : ℝ :=
  (∑ i : Fin p, NeuralNetwork.physicsLoss L (f i) (Y i) (u i)) / (p : ℝ)
/-- Definitional formula for `batchPDELoss`. -/
theorem batchPDELoss_def (L : (X → ℝ) → X → ℝ) (f : Fin p → X → ℝ)
    (Y : ∀ i, Fin (M i) → X) (u : Fin p → X → ℝ) :
    batchPDELoss L f Y u =
      (∑ i : Fin p, NeuralNetwork.physicsLoss L (f i) (Y i) (u i)) / (p : ℝ)  := by rfl

/-- Explicit double-sum formula for `batchPDELoss` matching Section 3.3. -/
theorem batchPDELoss_eq_sum (L : (X → ℝ) → X → ℝ) (f : Fin p → X → ℝ)
    (Y : ∀ i, Fin (M i) → X) (u : Fin p → X → ℝ) :
    batchPDELoss L f Y u =
      (∑ i : Fin p, (∑ m : Fin (M i), (L (u i) (Y i m) - f i (Y i m)) ^ 2) / (M i : ℝ)) /
        (p : ℝ) := by
  rw [batchPDELoss_def]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [NeuralNetwork.physicsLoss_def, Fintype.card_fin]
  simp only [NeuralNetwork.physicsResidual_apply, Real.norm_eq_abs, sq_abs]

/-- Mini-batch homogeneous Dirichlet boundary penalty loss $J_{\mathrm{B}}$ built from
`NeuralNetwork.dirichletBoundaryLoss`. -/
noncomputable def batchBoundaryLoss (Y_bdry : ∀ i, Fin (Mb i) → X) (u : Fin p → X → ℝ) : ℝ :=
  (∑ i : Fin p, NeuralNetwork.dirichletBoundaryLoss 0 (Y_bdry i) (u i)) / (p : ℝ)
/-- Definitional formula for `batchBoundaryLoss`. -/
theorem batchBoundaryLoss_def (Y_bdry : ∀ i, Fin (Mb i) → X) (u : Fin p → X → ℝ) :
    batchBoundaryLoss Y_bdry u =
      (∑ i : Fin p, NeuralNetwork.dirichletBoundaryLoss 0 (Y_bdry i) (u i)) / (p : ℝ)  := by rfl

/-- Explicit double-sum formula for `batchBoundaryLoss` matching Section 3.3. -/
theorem batchBoundaryLoss_eq_sum (Y_bdry : ∀ i, Fin (Mb i) → X) (u : Fin p → X → ℝ) :
    batchBoundaryLoss Y_bdry u =
      (∑ i : Fin p, (∑ m : Fin (Mb i), u i (Y_bdry i m) ^ 2) / (Mb i : ℝ)) / (p : ℝ) := by
  rw [batchBoundaryLoss_def]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [NeuralNetwork.dirichletBoundaryLoss_eq, Fintype.card_fin]
  simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs, sq_abs]

/-- Total physics-informed penalty objective $J_{\mathrm{PI}} = J_{\mathrm{PDE}} +
\lambda J_{\mathrm{B}}$. -/
noncomputable def batchPILoss (lam : ℝ) (L : (X → ℝ) → X → ℝ) (f : Fin p → X → ℝ)
    (Y : ∀ i, Fin (M i) → X) (Y_bdry : ∀ i, Fin (Mb i) → X) (u : Fin p → X → ℝ) : ℝ :=
  batchPDELoss L f Y u + lam * batchBoundaryLoss Y_bdry u
/-- Definitional formula for `batchPILoss`. -/
theorem batchPILoss_def (lam : ℝ) (L : (X → ℝ) → X → ℝ) (f : Fin p → X → ℝ)
    (Y : ∀ i, Fin (M i) → X) (Y_bdry : ∀ i, Fin (Mb i) → X) (u : Fin p → X → ℝ) :
    batchPILoss lam L f Y Y_bdry u = batchPDELoss L f Y u + lam * batchBoundaryLoss Y_bdry u  := by
  rfl

/-- Bridge expressing `batchPILoss` as the mini-batch average of `NeuralNetwork.pinnLoss 1 lam`. -/
theorem batchPILoss_eq_mean_pinnLoss (lam : ℝ) (L : (X → ℝ) → X → ℝ) (f : Fin p → X → ℝ)
    (Y : ∀ i, Fin (M i) → X) (Y_bdry : ∀ i, Fin (Mb i) → X) (u : Fin p → X → ℝ) :
    batchPILoss lam L f Y Y_bdry u =
      (∑ i : Fin p,
        NeuralNetwork.pinnLoss 1 lam L (f i) id 0 (Y i) (Y_bdry i) (u i)) / (p : ℝ) := by
  rw [batchPILoss_def, batchPDELoss_def, batchBoundaryLoss_def, ← mul_div_assoc,
    Finset.mul_sum, ← add_div, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [NeuralNetwork.pinnLoss_def, one_mul, NeuralNetwork.dirichletBoundaryLoss_def]
/-- `batchPDELoss` is always nonnegative. -/
theorem batchPDELoss_nonneg (L : (X → ℝ) → X → ℝ) (f : Fin p → X → ℝ)
    (Y : ∀ i, Fin (M i) → X) (u : Fin p → X → ℝ) : 0 ≤ batchPDELoss L f Y u :=
  div_nonneg (Finset.sum_nonneg fun i _ ↦ NeuralNetwork.physicsLoss_nonneg L (f i) (Y i) (u i))
    (Nat.cast_nonneg p)
/-- `batchBoundaryLoss` is always nonnegative. -/
theorem batchBoundaryLoss_nonneg (Y_bdry : ∀ i, Fin (Mb i) → X) (u : Fin p → X → ℝ) :
    0 ≤ batchBoundaryLoss Y_bdry u :=
  div_nonneg (Finset.sum_nonneg fun i _ ↦
    NeuralNetwork.dirichletBoundaryLoss_nonneg 0 (Y_bdry i) (u i)) (Nat.cast_nonneg p)
/-- `batchPILoss` is nonnegative whenever `0 ≤ lam`. -/
theorem batchPILoss_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (L : (X → ℝ) → X → ℝ)
    (f : Fin p → X → ℝ) (Y : ∀ i, Fin (M i) → X) (Y_bdry : ∀ i, Fin (Mb i) → X)
    (u : Fin p → X → ℝ) : 0 ≤ batchPILoss lam L f Y Y_bdry u :=
  add_nonneg (batchPDELoss_nonneg L f Y u) (mul_nonneg hlam (batchBoundaryLoss_nonneg Y_bdry u))

/-- Exact-zero characterization of `batchPDELoss` on nonempty batches and collocation clouds. -/
theorem batchPDELoss_eq_zero_iff (hp : 0 < p) (hM : ∀ i, 0 < M i)
    (L : (X → ℝ) → X → ℝ) (f : Fin p → X → ℝ) (Y : ∀ i, Fin (M i) → X) (u : Fin p → X → ℝ) :
    batchPDELoss L f Y u = 0 ↔ ∀ i m, L (u i) (Y i m) = f i (Y i m) := by
  rw [batchPDELoss_def, div_eq_zero_iff, or_iff_left (Nat.cast_pos.mpr hp).ne',
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      NeuralNetwork.physicsLoss_nonneg L (f i) (Y i) (u i)]
  refine ⟨fun h i m ↦ ?_, fun h i _ ↦ ?_⟩ <;>
    have hne : Nonempty (Fin (M i)) := Fin.pos_iff_nonempty.mp (hM i)
  · exact (NeuralNetwork.physicsLoss_eq_zero_iff L (f i) (Y i) (u i)).mp
      (h i (Finset.mem_univ i)) m
  · exact (NeuralNetwork.physicsLoss_eq_zero_iff L (f i) (Y i) (u i)).mpr (h i)

/-- Exact-zero characterization of `batchBoundaryLoss` on nonempty batches and boundary clouds. -/
theorem batchBoundaryLoss_eq_zero_iff (hp : 0 < p) (hMb : ∀ i, 0 < Mb i)
    (Y_bdry : ∀ i, Fin (Mb i) → X) (u : Fin p → X → ℝ) :
    batchBoundaryLoss Y_bdry u = 0 ↔ ∀ i m, u i (Y_bdry i m) = 0 := by
  rw [batchBoundaryLoss_def, div_eq_zero_iff, or_iff_left (Nat.cast_pos.mpr hp).ne',
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      NeuralNetwork.dirichletBoundaryLoss_nonneg 0 (Y_bdry i) (u i)]
  refine ⟨fun h i m ↦ ?_, fun h i _ ↦ ?_⟩ <;>
    have hne : Nonempty (Fin (Mb i)) := Fin.pos_iff_nonempty.mp (hMb i)
  · exact (NeuralNetwork.dirichletBoundaryLoss_eq_zero_iff 0 (Y_bdry i) (u i)).mp
      (h i (Finset.mem_univ i)) m
  · exact (NeuralNetwork.dirichletBoundaryLoss_eq_zero_iff 0 (Y_bdry i) (u i)).mpr (h i)

/-- **Exact-zero characterization of `batchPILoss`**: for `0 < p`, `∀ i, 0 < M i`,
`∀ i, 0 < Mb i`, and `0 < lam`, `batchPILoss` vanishes iff both the PDE residual and homogeneous
Dirichlet trace vanish at all sampled collocation points. -/
theorem batchPILoss_eq_zero_iff (hp : 0 < p) (hM : ∀ i, 0 < M i) (hMb : ∀ i, 0 < Mb i)
    {lam : ℝ} (hlam : 0 < lam) (L : (X → ℝ) → X → ℝ) (f : Fin p → X → ℝ)
    (Y : ∀ i, Fin (M i) → X) (Y_bdry : ∀ i, Fin (Mb i) → X) (u : Fin p → X → ℝ) :
    batchPILoss lam L f Y Y_bdry u = 0 ↔
      (∀ i m, L (u i) (Y i m) = f i (Y i m)) ∧ (∀ i m, u i (Y_bdry i m) = 0) := by
  rw [batchPILoss_def, add_eq_zero_iff_of_nonneg (batchPDELoss_nonneg L f Y u)
    (mul_nonneg hlam.le (batchBoundaryLoss_nonneg Y_bdry u)), mul_eq_zero, or_iff_right hlam.ne',
    batchPDELoss_eq_zero_iff hp hM, batchBoundaryLoss_eq_zero_iff hp hMb]

/-- **Global optimality of exact Dirichlet solutions**: when `0 ≤ lam`, any batch `u` solving the
PDE on `Y` and vanishing on `Y_bdry` is a global minimizer (`IsMinOn ... Set.univ`) of
`batchPILoss`. -/
theorem isMinOn_batchPILoss_of_exact {lam : ℝ} (hlam : 0 ≤ lam) (L : (X → ℝ) → X → ℝ)
    (f : Fin p → X → ℝ) (Y : ∀ i, Fin (M i) → X) (Y_bdry : ∀ i, Fin (Mb i) → X)
    {u : Fin p → X → ℝ} (hpde : ∀ i m, L (u i) (Y i m) = f i (Y i m))
    (hbdry : ∀ i m, u i (Y_bdry i m) = 0) :
    IsMinOn (batchPILoss lam L f Y Y_bdry) Set.univ u := by
  intro v _
  have h0 : ∀ i : Fin p,
      NeuralNetwork.pinnLoss 1 lam L (f i) id 0 (Y i) (Y_bdry i) (u i) = 0 := fun i ↦ by
    rw [NeuralNetwork.pinnLoss_def,
      NeuralNetwork.physicsLoss_eq_zero_of_exact L (f i) (Y i) (hpde i),
      NeuralNetwork.boundaryLoss_eq_zero_of_exact id 0 (Y_bdry i) (hbdry i)]; ring
  have hu : batchPILoss lam L f Y Y_bdry u = 0 := by rw [batchPILoss_eq_mean_pinnLoss]; simp [h0]
  rw [hu]; exact batchPILoss_nonneg hlam L f Y Y_bdry v

/-- Default initial penalty weight $\lambda_0 = 0.1 = 1 / 10$ from Section 4.2. -/
noncomputable def defaultInitialPenalty : ℝ := 1 / 10
/-- Definitional formula for `defaultInitialPenalty`. -/
theorem defaultInitialPenalty_def : defaultInitialPenalty = 1 / 10  := by rfl
/-- Penalty-doubling schedule $\lambda_{\mathrm{step}} = 2^{\mathrm{step}} \lambda_0$
(`Section 4.2`, line 344). -/
noncomputable def penaltySchedule (lam₀ : ℝ) (step : ℕ) : ℝ := (2 : ℝ) ^ step * lam₀
/-- Definitional formula for `penaltySchedule`. -/
theorem penaltySchedule_def (lam₀ : ℝ) (step : ℕ) :
    penaltySchedule lam₀ step = (2 : ℝ) ^ step * lam₀  := by rfl
@[simp, grind =]
theorem penaltySchedule_zero (lam₀ : ℝ) : penaltySchedule lam₀ 0 = lam₀ := by
  simp [penaltySchedule_def]
@[simp, grind =]
theorem penaltySchedule_succ (lam₀ : ℝ) (step : ℕ) :
    penaltySchedule lam₀ (step + 1) = 2 * penaltySchedule lam₀ step := by
  rw [penaltySchedule_def, penaltySchedule_def, pow_succ', mul_assoc]
/-- Strict positivity of `penaltySchedule defaultInitialPenalty step` at every stage. -/
theorem penaltySchedule_defaultInitialPenalty_pos (step : ℕ) :
    0 < penaltySchedule defaultInitialPenalty step := by
  rw [penaltySchedule_def, defaultInitialPenalty_def]; positivity
/-- Monotonicity of `penaltySchedule lam₀` when `0 ≤ lam₀`. -/
theorem penaltySchedule_mono {lam₀ : ℝ} (hlam₀ : 0 ≤ lam₀) : Monotone (penaltySchedule lam₀) :=
  fun _ _ hab ↦ mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hab) hlam₀
/-- Monotonicity of `batchPILoss` in the penalty weight `lam`. -/
theorem batchPILoss_mono_penalty {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂)
    (L : (X → ℝ) → X → ℝ) (f : Fin p → X → ℝ) (Y : ∀ i, Fin (M i) → X)
    (Y_bdry : ∀ i, Fin (Mb i) → X) (u : Fin p → X → ℝ) :
    batchPILoss lam₁ L f Y Y_bdry u ≤ batchPILoss lam₂ L f Y Y_bdry u := by
  rw [batchPILoss_def, batchPILoss_def]
  linarith [mul_le_mul_of_nonneg_right hlam (batchBoundaryLoss_nonneg Y_bdry u)]
/-- Monotonicity of `batchPILoss` along `penaltySchedule lam₀` when `0 ≤ lam₀`. -/
theorem batchPILoss_mono_penaltySchedule {lam₀ : ℝ} (hlam₀ : 0 ≤ lam₀)
    {step₁ step₂ : ℕ} (hstep : step₁ ≤ step₂) (L : (X → ℝ) → X → ℝ) (f : Fin p → X → ℝ)
    (Y : ∀ i, Fin (M i) → X) (Y_bdry : ∀ i, Fin (Mb i) → X) (u : Fin p → X → ℝ) :
    batchPILoss (penaltySchedule lam₀ step₁) L f Y Y_bdry u ≤
      batchPILoss (penaltySchedule lam₀ step₂) L f Y Y_bdry u :=
  batchPILoss_mono_penalty (penaltySchedule_mono hlam₀ hstep) L f Y Y_bdry u

/-! #### Supervised Function-Fitting MSE and RMSE (`Section 4.1`) -/

/-- Supervised mini-batch function-fitting mean squared error $J_{\mathrm{MSE}}$
(`Section 4.1`, `main_arxiv.tex:297`). -/
noncomputable def batchFittingMSE {m_pts : ℕ} (Y : Fin m_pts → X) (u_pred f : Fin p → X → ℝ) : ℝ :=
  (∑ i : Fin p, (∑ m : Fin m_pts, (u_pred i (Y m) - f i (Y m)) ^ 2) / (m_pts : ℝ)) / (p : ℝ)
/-- Definitional formula for `batchFittingMSE`. -/
theorem batchFittingMSE_def {m_pts : ℕ} (Y : Fin m_pts → X) (u_pred f : Fin p → X → ℝ) :
    batchFittingMSE Y u_pred f =
      (∑ i : Fin p, (∑ m : Fin m_pts, (u_pred i (Y m) - f i (Y m)) ^ 2) / (m_pts : ℝ)) /
        (p : ℝ)  := by rfl
/-- Nonnegativity of `batchFittingMSE`. -/
theorem batchFittingMSE_nonneg {m_pts : ℕ} (Y : Fin m_pts → X) (u_pred f : Fin p → X → ℝ) :
    0 ≤ batchFittingMSE Y u_pred f :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg m_pts))
    (Nat.cast_nonneg p)
/-- Supervised mini-batch root mean squared error $\mathrm{RMSE} = \sqrt{J_{\mathrm{MSE}}}$
(`Section 4.1`, Table 1, line 330). -/
noncomputable def batchFittingRMSE {m_pts : ℕ} (Y : Fin m_pts → X)
    (u_pred f : Fin p → X → ℝ) : ℝ := Real.sqrt (batchFittingMSE Y u_pred f)
/-- Definitional formula for `batchFittingRMSE`. -/
theorem batchFittingRMSE_def {m_pts : ℕ} (Y : Fin m_pts → X) (u_pred f : Fin p → X → ℝ) :
    batchFittingRMSE Y u_pred f = Real.sqrt (batchFittingMSE Y u_pred f)  := by rfl
/-- Nonnegativity of `batchFittingRMSE`. -/
theorem batchFittingRMSE_nonneg {m_pts : ℕ} (Y : Fin m_pts → X) (u_pred f : Fin p → X → ℝ) :
    0 ≤ batchFittingRMSE Y u_pred f := Real.sqrt_nonneg _
@[simp, grind =]
theorem batchFittingRMSE_sq {m_pts : ℕ} (Y : Fin m_pts → X) (u_pred f : Fin p → X → ℝ) :
    batchFittingRMSE Y u_pred f ^ 2 = batchFittingMSE Y u_pred f :=
  Real.sq_sqrt (batchFittingMSE_nonneg Y u_pred f)
private lemma batchFittingRMSE_eq_overallRootMeanSquareError {m_pts : ℕ} (Y : Fin m_pts → X)
    (u_pred f : Fin p → X → ℝ) : batchFittingRMSE Y u_pred f =
      NeuralNetwork.overallRootMeanSquareError
        (fun i m ↦ u_pred i (Y m)) (fun i m ↦ f i (Y m)) := by
  rw [batchFittingRMSE_def, batchFittingMSE_def,
    NeuralNetwork.overallRootMeanSquareError_eq_sqrt_double_sum, Fintype.card_fin,
    Fintype.card_fin, ← Finset.sum_div, div_div, mul_comm (m_pts : ℝ) (p : ℝ)]
/-- Bridge to `NumericalAnalysis.rootMeanSquareError` for a single sample (`p = 1`). -/
theorem batchFittingRMSE_singleton_eq_rootMeanSquareError {m_pts : ℕ}
    (Y : Fin m_pts → X) (u_pred f : Fin 1 → X → ℝ) :
    batchFittingRMSE Y u_pred f =
      NumericalAnalysis.rootMeanSquareError (fun m ↦ u_pred 0 (Y m)) (fun m ↦ f 0 (Y m)) := by
  rw [batchFittingRMSE_def, batchFittingMSE_def, Fin.sum_univ_one, Nat.cast_one, div_one,
    NumericalAnalysis.rootMeanSquareError_def, Fintype.card_fin]
@[simp, grind =]
theorem batchFittingRMSE_self {m_pts : ℕ} (Y : Fin m_pts → X) (f : Fin p → X → ℝ) :
    batchFittingRMSE Y f f = 0 := by
  rw [batchFittingRMSE_eq_overallRootMeanSquareError, NeuralNetwork.overallRootMeanSquareError_self]
/-- Symmetry of `batchFittingRMSE`. -/
theorem batchFittingRMSE_comm {m_pts : ℕ} (Y : Fin m_pts → X) (u_pred f : Fin p → X → ℝ) :
    batchFittingRMSE Y u_pred f = batchFittingRMSE Y f u_pred := by
  rw [batchFittingRMSE_eq_overallRootMeanSquareError,
    batchFittingRMSE_eq_overallRootMeanSquareError, NeuralNetwork.overallRootMeanSquareError_comm]
/-- Triangle inequality for `batchFittingRMSE`. -/
theorem batchFittingRMSE_triangle {m_pts : ℕ} (Y : Fin m_pts → X) (u v w : Fin p → X → ℝ) :
    batchFittingRMSE Y u w ≤ batchFittingRMSE Y u v + batchFittingRMSE Y v w := by
  simp only [batchFittingRMSE_eq_overallRootMeanSquareError]
  exact NeuralNetwork.overallRootMeanSquareError_triangle _ _ _
/-- Exact-zero characterization of `batchFittingRMSE`. -/
theorem batchFittingRMSE_eq_zero_iff {m_pts : ℕ} (Y : Fin m_pts → X) (u_pred f : Fin p → X → ℝ) :
    batchFittingRMSE Y u_pred f = 0 ↔ ∀ i m, u_pred i (Y m) = f i (Y m) := by
  rw [batchFittingRMSE_eq_overallRootMeanSquareError,
    NeuralNetwork.overallRootMeanSquareError_eq_zero_iff]
  exact ⟨fun h i m ↦ congrFun (congrFun h i) m, fun h ↦ funext fun i ↦ funext (h i)⟩

/-! #### Empirical Operator $L^2(\mathcal{F}, \Omega; p)$ Error (`Section 4.2`) -/

/-- Empirical operator $L^2(\mathcal{F}, \Omega; p)$ prediction error (`Section 4.2`, line 364). -/
noncomputable def empiricalOperatorL2Error {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u_pred u_true : Fin p → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (∑ i : Fin p, (MeasureTheory.eLpNorm (fun x ↦ u_pred i x - u_true i x) 2
    (MeasureTheory.volume.restrict Ω)).toReal) / (p : ℝ)
/-- Definitional formula for `empiricalOperatorL2Error`. -/
theorem empiricalOperatorL2Error_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u_pred u_true : Fin p → EuclideanSpace ℝ (Fin d) → ℝ) :
    empiricalOperatorL2Error Ω u_pred u_true =
      (∑ i : Fin p, (MeasureTheory.eLpNorm (fun x ↦ u_pred i x - u_true i x) 2
        (MeasureTheory.volume.restrict Ω)).toReal) / (p : ℝ)  := by rfl
/-- Nonnegativity of `empiricalOperatorL2Error`. -/
theorem empiricalOperatorL2Error_nonneg {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u_pred u_true : Fin p → EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ empiricalOperatorL2Error Ω u_pred u_true :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) (Nat.cast_nonneg p)
@[simp, grind =]
theorem empiricalOperatorL2Error_self {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : Fin p → EuclideanSpace ℝ (Fin d) → ℝ) : empiricalOperatorL2Error Ω u u = 0 := by
  simp [empiricalOperatorL2Error_def]
/-- Symmetry of `empiricalOperatorL2Error`. -/
theorem empiricalOperatorL2Error_comm {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u_pred u_true : Fin p → EuclideanSpace ℝ (Fin d) → ℝ) :
    empiricalOperatorL2Error Ω u_pred u_true = empiricalOperatorL2Error Ω u_true u_pred := by
  rw [empiricalOperatorL2Error_def, empiricalOperatorL2Error_def]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hneg : (fun x ↦ u_pred i x - u_true i x) = -(fun x ↦ u_true i x - u_pred i x) := by
    ext x; simp
  rw [hneg, MeasureTheory.eLpNorm_neg]

/-- **Triangle inequality for `empiricalOperatorL2Error`** on $L^2(\Omega)$ batches. -/
theorem empiricalOperatorL2Error_triangle {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {u v w : Fin p → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ∀ i, MeasureTheory.MemLp (u i) 2 (MeasureTheory.volume.restrict Ω))
    (hv : ∀ i, MeasureTheory.MemLp (v i) 2 (MeasureTheory.volume.restrict Ω))
    (hw : ∀ i, MeasureTheory.MemLp (w i) 2 (MeasureTheory.volume.restrict Ω)) :
    empiricalOperatorL2Error Ω u w ≤
      empiricalOperatorL2Error Ω u v + empiricalOperatorL2Error Ω v w := by
  rw [empiricalOperatorL2Error_def, empiricalOperatorL2Error_def, empiricalOperatorL2Error_def,
    ← add_div, ← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_) (Nat.cast_nonneg p)
  let μ := MeasureTheory.volume.restrict Ω
  have huv := (hu i).sub (hv i)
  have hvw := (hv i).sub (hw i)
  have hsplit : (fun x ↦ u i x - w i x) = (fun x ↦ u i x - v i x) + (fun x ↦ v i x - w i x) := by
    ext x; simp [sub_add_sub_cancel]
  have htri : MeasureTheory.eLpNorm (fun x ↦ u i x - w i x) 2 μ ≤
      MeasureTheory.eLpNorm (fun x ↦ u i x - v i x) 2 μ +
        MeasureTheory.eLpNorm (fun x ↦ v i x - w i x) 2 μ := by
    rw [hsplit]; exact MeasureTheory.eLpNorm_add_le (by norm_num : (1 : ENNReal) ≤ 2)
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨huv.eLpNorm_ne_top, hvw.eLpNorm_ne_top⟩)
    htri).trans_eq (ENNReal.toReal_add huv.eLpNorm_ne_top hvw.eLpNorm_ne_top)

/-- Almost-everywhere zero characterization of `empiricalOperatorL2Error` on $L^2(\Omega)$ batches
when `0 < p`. -/
theorem empiricalOperatorL2Error_eq_zero_iff {d : ℕ} (hp : 0 < p)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {u_pred u_true : Fin p → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ∀ i, MeasureTheory.MemLp (u_pred i) 2 (MeasureTheory.volume.restrict Ω))
    (hv : ∀ i, MeasureTheory.MemLp (u_true i) 2 (MeasureTheory.volume.restrict Ω)) :
    empiricalOperatorL2Error Ω u_pred u_true = 0 ↔
      ∀ i : Fin p, u_pred i =ᵐ[MeasureTheory.volume.restrict Ω] u_true i := by
  let μ := MeasureTheory.volume.restrict Ω
  rw [empiricalOperatorL2Error_def, div_eq_zero_iff, or_iff_left (Nat.cast_pos.mpr hp).ne',
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
  · have hsub := (hu i).sub (hv i)
    have heLp : MeasureTheory.eLpNorm (fun x ↦ u_pred i x - u_true i x) 2 μ = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp (h i (Finset.mem_univ i)) |>.resolve_right
        hsub.eLpNorm_ne_top
    filter_upwards [(MeasureTheory.eLpNorm_eq_zero_iff (by norm_num : (2 : ENNReal) ≠ 0)).mp heLp]
      with x hx using sub_eq_zero.mp hx
  · have hae : (fun x ↦ u_pred i x - u_true i x) =ᵐ[μ] 0 := by
      filter_upwards [h i] with x hx; simp [hx]
    rw [MeasureTheory.eLpNorm_congr_ae hae, MeasureTheory.eLpNorm_zero, ENNReal.toReal_zero]

end PenaltyAndErrors

end Papers.arxiv_2509_07687
