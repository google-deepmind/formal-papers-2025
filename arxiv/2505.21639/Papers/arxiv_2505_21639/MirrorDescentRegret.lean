module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauricio Junca, Esteban Leiva,
   "Apprenticeship learning with prior beliefs using inverse optimization", arXiv:2505.21639
   (v2), https://arxiv.org/abs/2505.21639, DOI: https://doi.org/10.1007/s10994-026-07019-9.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_21639.Defs
public import PaperLib.Optimization.Minimax.SaddleOperator
import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.Optimization.GameTheory.RegularizedMatrixGame
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Continuous
import TauCeti.Analysis.Calculus.Gradient

/-!
# Domain Geometry, Duality Gap, and Deterministic Mirror-Descent Regret Bounds

Formalizes the deterministic geometry and regret bounds for $\ell_\infty$-$\ell_1$ convex-concave
min-max problems (`main.tex` lines 466–471, 829–890), including Lemma 4 (`lemma:Gap`), Euclidean
and Kullback–Leibler Bregman divergences, mirror updates, sharp `3/5` and `3/4`
exponential-quadratic bounds, and deterministic primal/dual regret bounds. All results are proved
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2505.21639».minmaxDomain`: feasible set $\mathbb{B}_b^\iota \times \Delta^\kappa$.
* `Papers.«arxiv-2505.21639».minmaxPointwiseGap_le_inner_minmaxSaddleOp`,
  `Papers.«arxiv-2505.21639».minmaxGap_ergodicAvg_le`,
  `Papers.«arxiv-2505.21639».continuous_minmaxGap`: Lemma 4 (`lemma:Gap`) and continuity of
  `minmaxGap`.
* `Papers.«arxiv-2505.21639».euclidBregmanDiv`, `Papers.«arxiv-2505.21639».simplexKLDiv`,
  `Papers.«arxiv-2505.21639».boxProj`, `Papers.«arxiv-2505.21639».boxMirrorStep`,
  `Papers.«arxiv-2505.21639».simplexMirrorStep`: divergences, projections, and mirror updates.
* `Papers.«arxiv-2505.21639».exp_neg_sub_one_add_le_three_fifths_sq`,
  `Papers.«arxiv-2505.21639».exp_neg_sub_one_add_le_three_fourths_sq`,
  `Papers.«arxiv-2505.21639».sum_boxMirrorStep_inner_le`,
  `Papers.«arxiv-2505.21639».sum_simplexMirrorStep_inner_le_half`,
  `Papers.«arxiv-2505.21639».sum_simplexMirrorStep_inner_le_one`: sharp exponential-quadratic and
  deterministic regret bounds.

## Source correspondence

* `main.tex` lines 838–857: `lemma:Gap` (`minmaxGap_ergodicAvg_le`).
* `main.tex` lines 466–471, 859–890: divergences, mirror updates, and deterministic regret bounds.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_21639

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators InnerProductSpace Pointwise

/-! ### 1. Domain Geometry and Lemma 4 (`lemma:Gap`) -/

section DomainAndGap

/-- Joint feasible domain $\mathcal{Z} = \mathbb{B}_b^\iota \times \Delta^\kappa$ inside
`WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)`. -/
def minmaxDomain (ι κ : Type*) [Fintype κ] (b : ℝ) :
    Set (WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)) :=
  {z | z.fst ∈ linfBox ι b ∧ z.snd ∈ euclidSimplex κ}

theorem minmaxDomain_def (ι κ : Type*) [Fintype κ] (b : ℝ) :
    minmaxDomain ι κ b = {z : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) |
      z.fst ∈ linfBox ι b ∧ z.snd ∈ euclidSimplex κ} := by rfl

@[simp]
theorem mem_minmaxDomain_iff {ι κ : Type*} [Fintype κ] {b : ℝ}
    {z : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)} :
    z ∈ minmaxDomain ι κ b ↔ z.fst ∈ linfBox ι b ∧ z.snd ∈ euclidSimplex κ := by rfl

/-- Zero vector belongs to `linfBox ι b` when `0 ≤ b`. -/
theorem zero_mem_linfBox {ι : Type*} {b : ℝ} (hb : 0 ≤ b) :
    (0 : EuclideanSpace ℝ ι) ∈ linfBox ι b := by
  rw [mem_linfBox_iff]
  intro i; simpa using hb

/-- Nonemptiness of `linfBox ι b` when `0 ≤ b`. -/
theorem nonempty_linfBox {ι : Type*} {b : ℝ} (hb : 0 ≤ b) : (linfBox ι b).Nonempty :=
  ⟨0, zero_mem_linfBox hb⟩

/-- Convexity of `linfBox ι b`. -/
theorem convex_linfBox (ι : Type*) (b : ℝ) : Convex ℝ (linfBox ι b) := by
  intro x hx y hy a c ha hc hac
  rw [mem_linfBox_iff] at hx hy ⊢
  intro i
  have h1 : |a * x i + c * y i| ≤ |a * x i| + |c * y i| := abs_add_le _ _
  have h2 : |a * x i| = a * |x i| := by rw [abs_mul, abs_of_nonneg ha]
  have h3 : |c * y i| = c * |y i| := by rw [abs_mul, abs_of_nonneg hc]
  have h4 := mul_le_mul_of_nonneg_left (hx i) ha
  have h5 := mul_le_mul_of_nonneg_left (hy i) hc
  have h6 : a * b + c * b = b := by linear_combination b * hac
  have happ : (a • x + c • y) i = a * x i + c * y i := by
    simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [happ]; linarith

/-- Closedness of `linfBox ι b`. -/
theorem isClosed_linfBox (ι : Type*) (b : ℝ) : IsClosed (linfBox ι b) := by
  have heq : linfBox ι b = ⋂ i : ι, (fun x : EuclideanSpace ℝ ι ↦ x i) ⁻¹' Icc (-b) b := by
    ext x; simp [mem_linfBox_iff, abs_le]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)

/-- Compactness of `linfBox ι b`. -/
theorem isCompact_linfBox (ι : Type*) (b : ℝ) : IsCompact (linfBox ι b) := by
  have heq : linfBox ι b = WithLp.toLp 2 '' (Set.univ.pi fun _ : ι ↦ Icc (-b) b) := by
    ext x
    simp only [mem_linfBox_iff, mem_image, mem_univ_pi, mem_Icc]
    refine ⟨fun h ↦ ⟨WithLp.ofLp x, fun i ↦ abs_le.mp (h i), rfl⟩, ?_⟩
    rintro ⟨v, hv, rfl⟩ i; exact abs_le.mpr (hv i)
  rw [heq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _)

/-- Uniform distribution belongs to `euclidSimplex κ`. -/
theorem uniformEuclidSimplex_mem {κ : Type*} [Fintype κ] [Nonempty κ] :
    uniformEuclidSimplex κ ∈ euclidSimplex κ := by
  rw [mem_euclidSimplex_iff]
  have heq : WithLp.ofLp (uniformEuclidSimplex κ) = fun _ : κ ↦ (Fintype.card κ : ℝ)⁻¹ :=
    funext uniformEuclidSimplex_apply
  rw [heq]; exact GameTheory.isProbDist_uniform

/-- Strict positivity of `uniformEuclidSimplex κ`. -/
theorem uniformEuclidSimplex_pos {κ : Type*} [Fintype κ] [Nonempty κ] (j : κ) :
    0 < uniformEuclidSimplex κ j := by
  rw [uniformEuclidSimplex_apply]
  exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)

/-- Nonemptiness of `euclidSimplex κ` when `[Nonempty κ]`. -/
theorem nonempty_euclidSimplex {κ : Type*} [Fintype κ] [Nonempty κ] :
    (euclidSimplex κ).Nonempty :=
  ⟨uniformEuclidSimplex κ, uniformEuclidSimplex_mem⟩

/-- Convexity of `euclidSimplex κ`. -/
theorem convex_euclidSimplex (κ : Type*) [Fintype κ] : Convex ℝ (euclidSimplex κ) := by
  have hpre : euclidSimplex κ =
      (WithLp.linearEquiv 2 ℝ (κ → ℝ)) ⁻¹' {p : κ → ℝ | IsProbDist p} := by
    ext y; simp [mem_euclidSimplex_iff]
  rw [hpre]
  exact GameTheory.convex_isProbDist.linear_preimage _

/-- Compactness of `euclidSimplex κ`. -/
theorem isCompact_euclidSimplex (κ : Type*) [Fintype κ] : IsCompact (euclidSimplex κ) := by
  have himg : euclidSimplex κ = WithLp.toLp 2 '' {p : κ → ℝ | IsProbDist p} := by
    ext y
    simp only [mem_euclidSimplex_iff, mem_image, Set.mem_ofPred_eq]
    exact ⟨fun hy ↦ ⟨WithLp.ofLp y, hy, rfl⟩, by rintro ⟨p, hp, rfl⟩; exact hp⟩
  rw [himg]
  exact GameTheory.isCompact_isProbDist.image (PiLp.continuous_toLp 2 _)

/-- Closedness of `euclidSimplex κ`. -/
theorem isClosed_euclidSimplex (κ : Type*) [Fintype κ] : IsClosed (euclidSimplex κ) :=
  (isCompact_euclidSimplex κ).isClosed

/-- Nonemptiness of `minmaxDomain ι κ b` when `0 ≤ b` and `[Nonempty κ]`. -/
theorem nonempty_minmaxDomain {ι κ : Type*} [Fintype κ] [Nonempty κ] {b : ℝ} (hb : 0 ≤ b) :
    (minmaxDomain ι κ b).Nonempty :=
  Optimization.nonempty_prodSetLp (nonempty_linfBox hb) nonempty_euclidSimplex

/-- Convexity of `minmaxDomain ι κ b`. -/
theorem convex_minmaxDomain (ι κ : Type*) [Fintype κ] (b : ℝ) :
    Convex ℝ (minmaxDomain ι κ b) :=
  Optimization.convex_prodSetLp (convex_linfBox ι b) (convex_euclidSimplex κ)

/-- Closedness of `minmaxDomain ι κ b`. -/
theorem isClosed_minmaxDomain (ι κ : Type*) [Fintype κ] (b : ℝ) :
    IsClosed (minmaxDomain ι κ b) :=
  Optimization.isClosed_prodSetLp (isClosed_linfBox ι b) (isClosed_euclidSimplex κ)

/-- Compactness of `minmaxDomain ι κ b`. -/
theorem isCompact_minmaxDomain (ι κ : Type*) [Fintype κ] (b : ℝ) :
    IsCompact (minmaxDomain ι κ b) := by
  have himg : minmaxDomain ι κ b = WithLp.toLp 2 '' ((linfBox ι b) ×ˢ (euclidSimplex κ)) := by
    ext z
    simp only [mem_minmaxDomain_iff, mem_image, mem_prod]
    exact ⟨fun ⟨hx, hy⟩ ↦ ⟨(z.fst, z.snd), ⟨hx, hy⟩, rfl⟩,
      by rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩; exact ⟨hx, hy⟩⟩
  rw [himg]
  exact ((isCompact_linfBox ι b).prod (isCompact_euclidSimplex κ)).image
    (WithLp.prod_continuous_toLp 2 _ _)

private lemma hasGradientAt_fst_of_problem {ι κ : Type*} [Fintype ι] [Finite κ] {b : ℝ}
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ}
    (hf : IsLinfL1ConvexConcaveProblem b f) (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    HasGradientAt (fun x' ↦ f x' y) (gradient (fun x' ↦ f x' y) x) x := by
  let _ : Fintype κ := Fintype.ofFinite κ
  rw [isLinfL1ConvexConcaveProblem_iff] at hf
  let emb : EuclideanSpace ℝ ι → WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) :=
    fun x' ↦ (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ ι)
      (EuclideanSpace ℝ κ)).symm (x', y)
  have hemb : DifferentiableAt ℝ emb x :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ ι)
      (EuclideanSpace ℝ κ)).symm.differentiableAt.comp x
      (differentiableAt_id.prodMk (differentiableAt_const y))
  exact ((hf.2.1 (emb x)).comp x hemb).hasGradientAt

private lemma hasGradientAt_snd_of_problem {ι κ : Type*} [Finite ι] [Fintype κ] {b : ℝ}
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ}
    (hf : IsLinfL1ConvexConcaveProblem b f) (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    HasGradientAt (fun y' ↦ f x y') (gradient (fun y' ↦ f x y') y) y := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [isLinfL1ConvexConcaveProblem_iff] at hf
  let emb : EuclideanSpace ℝ κ → WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) :=
    fun y' ↦ (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ ι)
      (EuclideanSpace ℝ κ)).symm (x, y')
  have hemb : DifferentiableAt ℝ emb y :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ ι)
      (EuclideanSpace ℝ κ)).symm.differentiableAt.comp y
      ((differentiableAt_const x).prodMk differentiableAt_id)
  exact ((hf.2.1 (emb y)).comp y hemb).hasGradientAt

/-- Pointwise saddle-gap bound `minmaxPointwiseGap f z u ≤ ⟪minmaxSaddleOp f z, z - u⟫_ℝ`. -/
theorem minmaxPointwiseGap_le_inner_minmaxSaddleOp {ι κ : Type*} [Fintype ι] [Fintype κ]
    {b : ℝ} {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ}
    (hf : IsLinfL1ConvexConcaveProblem b f)
    (z u : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)) :
    minmaxPointwiseGap f z u ≤ ⟪minmaxSaddleOp f z, z - u⟫_ℝ := by
  have hprob := isLinfL1ConvexConcaveProblem_iff.mp hf
  have hdx := Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp
    (hasGradientAt_fst_of_problem hf z.fst z.snd)
  have hdy := Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp
    (hasGradientAt_snd_of_problem hf z.fst z.snd)
  have hsad := Optimization.saddle_gap_le_inner_saddleGradOp (X := Set.univ) (Y := Set.univ)
    (gx := fun x y ↦ gradient (fun x' ↦ f x' y) x)
    (gy := fun x y ↦ gradient (fun y' ↦ f x y') y) (z := z) (w := u)
    ⟨Set.mem_univ _, Set.mem_univ _⟩ ⟨Set.mem_univ _, Set.mem_univ _⟩
    (hprob.2.2.1 z.snd) (hprob.2.2.2 z.fst) hdx hdy
  have hop : minmaxSaddleOp f z =
      Optimization.saddleGradOp (fun x y ↦ gradient (fun x' ↦ f x' y) x)
        (fun x y ↦ gradient (fun y' ↦ f x y') y) z := by
    rw [minmaxSaddleOp_def, Optimization.saddleGradOp_def]
  rw [minmaxPointwiseGap_apply, hop, real_inner_comm]
  exact hsad

/-- **Lemma 4 (`lemma:Gap`)**: the duality gap at the ergodic average is bounded by the supremum
of the averaged linearized regret over `minmaxDomain ι κ b`. -/
theorem minmaxGap_ergodicAvg_le {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
    {b : ℝ} {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ}
    (hf : IsLinfL1ConvexConcaveProblem b f)
    {K : ℕ} (hK : 1 ≤ K) (z : ℕ → WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ))
    (hz : ∀ k < K, z k ∈ minmaxDomain ι κ b) :
    minmaxGap b f (Optimization.ergodicAvg z K) ≤
      sSup ((fun u ↦ (K : ℝ)⁻¹ *
        ∑ k ∈ Finset.range K, ⟪minmaxSaddleOp f (z k), z k - u⟫_ℝ) '' minmaxDomain ι κ b) := by
  have hprob := isLinfL1ConvexConcaveProblem_iff.mp hf
  have hf_cont : Continuous
      (fun w : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) ↦ f w.fst w.snd) :=
    hprob.2.1.continuous
  let zBar := Optimization.ergodicAvg z K
  have hcont_y : Continuous (fun y' ↦ f zBar.fst y') :=
    hf_cont.comp ((WithLp.prod_continuous_toLp 2 _ _).comp
      (continuous_const.prodMk continuous_id))
  have hcont_x : Continuous (fun x' ↦ f x' zBar.snd) :=
    hf_cont.comp ((WithLp.prod_continuous_toLp 2 _ _).comp
      (continuous_id.prodMk continuous_const))
  obtain ⟨yStar, hyStar_mem, hyStar_max⟩ :=
    (isCompact_euclidSimplex κ).exists_isMaxOn nonempty_euclidSimplex hcont_y.continuousOn
  obtain ⟨xStar, hxStar_mem, hxStar_min⟩ :=
    (isCompact_linfBox ι b).exists_isMinOn (nonempty_linfBox hprob.1) hcont_x.continuousOn
  have hsSup_eq : sSup ((fun y' ↦ f zBar.fst y') '' euclidSimplex κ) = f zBar.fst yStar := by
    refine le_antisymm (csSup_le (nonempty_euclidSimplex.image _) ?_)
      (le_csSup ((isCompact_euclidSimplex κ).bddAbove_image hcont_y.continuousOn)
        (mem_image_of_mem _ hyStar_mem))
    rintro _ ⟨y', hy', rfl⟩; exact hyStar_max hy'
  have hsInf_eq : sInf ((fun x' ↦ f x' zBar.snd) '' linfBox ι b) = f xStar zBar.snd := by
    refine le_antisymm (csInf_le ((isCompact_linfBox ι b).bddBelow_image hcont_x.continuousOn)
      (mem_image_of_mem _ hxStar_mem)) (le_csInf ((nonempty_linfBox hprob.1).image _) ?_)
    rintro _ ⟨x', hx', rfl⟩; exact hxStar_min hx'
  let uStar : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) := WithLp.toLp 2 (xStar, yStar)
  have huStar_mem : uStar ∈ minmaxDomain ι κ b := ⟨hxStar_mem, hyStar_mem⟩
  have hgap_pt : minmaxGap b f zBar ≤
      (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, ⟪minmaxSaddleOp f (z k), z k - uStar⟫_ℝ := by
    rw [minmaxGap_def, hsSup_eq, hsInf_eq]
    have hsad := Optimization.saddle_gap_ergodicAvg_le
      (X := linfBox ι b) (Y := euclidSimplex κ)
      (gx := fun x y ↦ gradient (fun x' ↦ f x' y) x)
      (gy := fun x y ↦ gradient (fun y' ↦ f x y') y)
      (seq := z) (T := K) (w := uStar)
      (fun y _ ↦ (hprob.2.2.1 y).subset (Set.subset_univ _) (convex_linfBox ι b))
      (fun x _ ↦ (hprob.2.2.2 x).subset (Set.subset_univ _) (convex_euclidSimplex κ))
      (fun x _ y _ ↦ Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp
        (hasGradientAt_fst_of_problem hf x y))
      (fun x _ y _ ↦ Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp
        (hasGradientAt_snd_of_problem hf x y))
      hK hz huStar_mem
    have hsum_eq : ∑ k ∈ Finset.range K,
        ⟪z k - uStar, Optimization.saddleGradOp
          (fun x y ↦ gradient (fun x' ↦ f x' y) x)
          (fun x y ↦ gradient (fun y' ↦ f x y') y) (z k)⟫_ℝ =
        ∑ k ∈ Finset.range K, ⟪minmaxSaddleOp f (z k), z k - uStar⟫_ℝ := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [real_inner_comm]; congr 1
      rw [minmaxSaddleOp_def, Optimization.saddleGradOp_def]
    simpa [zBar, uStar, hsum_eq] using hsad
  have hcont_obj : Continuous (fun u : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) ↦
      (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, ⟪minmaxSaddleOp f (z k), z k - u⟫_ℝ) := by
    refine continuous_const.mul (continuous_finsetSum _ fun k _ ↦ ?_)
    exact continuous_const.inner (continuous_const.sub continuous_id)
  exact hgap_pt.trans
    (le_csSup ((isCompact_minmaxDomain ι κ b).bddAbove_image hcont_obj.continuousOn)
      (mem_image_of_mem _ huStar_mem))

/-- Continuity of `minmaxGap b f` when `IsLinfL1ConvexConcaveProblem b f`. -/
theorem continuous_minmaxGap {ι κ : Type*} [Finite ι] [Fintype κ] [Nonempty κ]
    {b : ℝ} {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ}
    (hf : IsLinfL1ConvexConcaveProblem b f) : Continuous (minmaxGap b f) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hprob := isLinfL1ConvexConcaveProblem_iff.mp hf
  have hf_cont : Continuous
      (fun z : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) ↦ f z.fst z.snd) :=
    hprob.2.1.continuous
  let φ₁ : EuclideanSpace ℝ ι → ℝ := fun x ↦ sSup ((fun y' ↦ f x y') '' euclidSimplex κ)
  let φ₂ : EuclideanSpace ℝ κ → ℝ := fun y ↦ sSup ((fun x' ↦ -f x' y) '' linfBox ι b)
  have hφ₁_conv : ConvexOn ℝ Set.univ φ₁ := by
    refine ⟨convex_univ, fun x₁ _ x₂ _ a c ha hc hac ↦ ?_⟩
    have hcont_m : Continuous (fun y' ↦ f (a • x₁ + c • x₂) y') :=
      hf_cont.comp ((WithLp.prod_continuous_toLp 2 _ _).comp
        (continuous_const.prodMk continuous_id))
    obtain ⟨yStar, hyStar_mem, hyStar_max⟩ :=
      (isCompact_euclidSimplex κ).exists_isMaxOn nonempty_euclidSimplex hcont_m.continuousOn
    have hs_eq : φ₁ (a • x₁ + c • x₂) = f (a • x₁ + c • x₂) yStar := by
      refine le_antisymm (csSup_le (nonempty_euclidSimplex.image _) ?_)
        (le_csSup ((isCompact_euclidSimplex κ).bddAbove_image hcont_m.continuousOn)
          (mem_image_of_mem _ hyStar_mem))
      rintro _ ⟨y', hy', rfl⟩; exact hyStar_max hy'
    have h1 : f x₁ yStar ≤ φ₁ x₁ := by
      have hc1 : Continuous (fun y' ↦ f x₁ y') := hf_cont.comp
        ((WithLp.prod_continuous_toLp 2 _ _).comp (continuous_const.prodMk continuous_id))
      exact le_csSup ((isCompact_euclidSimplex κ).bddAbove_image hc1.continuousOn)
        (mem_image_of_mem _ hyStar_mem)
    have h2 : f x₂ yStar ≤ φ₁ x₂ := by
      have hc2 : Continuous (fun y' ↦ f x₂ y') := hf_cont.comp
        ((WithLp.prod_continuous_toLp 2 _ _).comp (continuous_const.prodMk continuous_id))
      exact le_csSup ((isCompact_euclidSimplex κ).bddAbove_image hc2.continuousOn)
        (mem_image_of_mem _ hyStar_mem)
    have hcv := (hprob.2.2.1 yStar).2 (Set.mem_univ x₁) (Set.mem_univ x₂) ha hc hac
    dsimp only [smul_eq_mul] at hcv ⊢; rw [hs_eq]; exact hcv.trans (by nlinarith)
  have hφ₂_conv : ConvexOn ℝ Set.univ φ₂ := by
    refine ⟨convex_univ, fun y₁ _ y₂ _ a c ha hc hac ↦ ?_⟩
    have hcont_m : Continuous (fun x' ↦ -f x' (a • y₁ + c • y₂)) :=
      (hf_cont.comp ((WithLp.prod_continuous_toLp 2 _ _).comp
        (continuous_id.prodMk continuous_const))).neg
    obtain ⟨xStar, hxStar_mem, hxStar_max⟩ :=
      (isCompact_linfBox ι b).exists_isMaxOn (nonempty_linfBox hprob.1) hcont_m.continuousOn
    have hs_eq : φ₂ (a • y₁ + c • y₂) = -f xStar (a • y₁ + c • y₂) := by
      refine le_antisymm (csSup_le ((nonempty_linfBox hprob.1).image _) ?_)
        (le_csSup ((isCompact_linfBox ι b).bddAbove_image hcont_m.continuousOn)
          (mem_image_of_mem _ hxStar_mem))
      rintro _ ⟨x', hx', rfl⟩; exact hxStar_max hx'
    have h1 : -f xStar y₁ ≤ φ₂ y₁ := by
      have hc1 : Continuous (fun x' ↦ -f x' y₁) :=
        (hf_cont.comp ((WithLp.prod_continuous_toLp 2 _ _).comp
          (continuous_id.prodMk continuous_const))).neg
      exact le_csSup ((isCompact_linfBox ι b).bddAbove_image hc1.continuousOn)
        (mem_image_of_mem _ hxStar_mem)
    have h2 : -f xStar y₂ ≤ φ₂ y₂ := by
      have hc2 : Continuous (fun x' ↦ -f x' y₂) :=
        (hf_cont.comp ((WithLp.prod_continuous_toLp 2 _ _).comp
          (continuous_id.prodMk continuous_const))).neg
      exact le_csSup ((isCompact_linfBox ι b).bddAbove_image hc2.continuousOn)
        (mem_image_of_mem _ hxStar_mem)
    have hcc := (hprob.2.2.2 xStar).2 (Set.mem_univ y₁) (Set.mem_univ y₂) ha hc hac
    dsimp only [smul_eq_mul] at hcc ⊢; rw [hs_eq]; nlinarith
  have hφ₁_cont : Continuous φ₁ := continuousOn_univ.mp (hφ₁_conv.continuousOn isOpen_univ)
  have hφ₂_cont : Continuous φ₂ := continuousOn_univ.mp (hφ₂_conv.continuousOn isOpen_univ)
  have heq : minmaxGap b f = fun z ↦ φ₁ z.fst + φ₂ z.snd := by
    ext z; rw [minmaxGap_def]
    have himg : (fun x' ↦ -f x' z.snd) '' linfBox ι b =
        -(fun x' ↦ f x' z.snd) '' linfBox ι b := by
      ext r; simp only [Set.mem_image, Set.mem_neg]
      exact ⟨fun ⟨x', hx', hrx⟩ ↦ ⟨x', hx', by linarith⟩,
        fun ⟨x', hx', hrx⟩ ↦ ⟨x', hx', by linarith⟩⟩
    have hneg_inf : -sInf ((fun x' ↦ f x' z.snd) '' linfBox ι b) = φ₂ z.snd := by
      dsimp only [φ₂]; rw [himg, Real.sSup_neg]
    linarith [hneg_inf]
  rw [heq]
  have hfst : Continuous (fun z : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) ↦ z.fst) :=
    continuous_fst.comp (WithLp.prod_continuous_ofLp 2 _ _)
  have hsnd : Continuous (fun z : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) ↦ z.snd) :=
    continuous_snd.comp (WithLp.prod_continuous_ofLp 2 _ _)
  exact (hφ₁_cont.comp hfst).add (hφ₂_cont.comp hsnd)

end DomainAndGap

/-! ### 2. Divergences, Projections, and Mirror Steps -/

section DivergencesAndMirrorSteps

/-- Euclidean Bregman divergence $V_x(x') = \frac{1}{2}\Vert x - x'\Vert_2^2$. -/
def euclidBregmanDiv {ι : Type*} [Fintype ι] (x x' : EuclideanSpace ℝ ι) : ℝ :=
  (1 / 2 : ℝ) * ‖x - x'‖ ^ 2

theorem euclidBregmanDiv_def {ι : Type*} [Fintype ι] (x x' : EuclideanSpace ℝ ι) :
    euclidBregmanDiv x x' = (1 / 2 : ℝ) * ‖x - x'‖ ^ 2 := by rfl

/-- Nonnegativity of `euclidBregmanDiv`. -/
theorem euclidBregmanDiv_nonneg {ι : Type*} [Fintype ι] (x x' : EuclideanSpace ℝ ι) :
    0 ≤ euclidBregmanDiv x x' := by rw [euclidBregmanDiv_def]; positivity

/-- Origin-centered bound `euclidBregmanDiv 0 x ≤ (1 / 2) * |ι| * b ^ 2` on `linfBox ι b`. -/
theorem euclidBregmanDiv_zero_left_le {ι : Type*} [Fintype ι] {b : ℝ}
    {x : EuclideanSpace ℝ ι} (hx : x ∈ linfBox ι b) :
    euclidBregmanDiv 0 x ≤ (1 / 2 : ℝ) * (Fintype.card ι : ℝ) * b ^ 2 := by
  rw [euclidBregmanDiv_def, zero_sub, norm_neg, EuclideanSpace.real_norm_sq_eq]
  have hsum : ∑ i : ι, (x i) ^ 2 ≤ (Fintype.card ι : ℝ) * b ^ 2 := by
    calc ∑ i : ι, (x i) ^ 2 ≤ ∑ _i : ι, b ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [← sq_abs (x i)]
          exact sq_le_sq' (by linarith [abs_nonneg (x i), mem_linfBox_iff.mp hx i])
            (mem_linfBox_iff.mp hx i)
      _ = (Fintype.card ι : ℝ) * b ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  nlinarith

/-- Diameter bound `euclidBregmanDiv x₀ x ≤ 2 * |ι| * b ^ 2` on `linfBox ι b`. -/
theorem euclidBregmanDiv_le_two_mul_card_sq {ι : Type*} [Fintype ι] {b : ℝ}
    {x₀ x : EuclideanSpace ℝ ι} (hx₀ : x₀ ∈ linfBox ι b) (hx : x ∈ linfBox ι b) :
    euclidBregmanDiv x₀ x ≤ 2 * (Fintype.card ι : ℝ) * b ^ 2 := by
  rw [euclidBregmanDiv_def, EuclideanSpace.real_norm_sq_eq]
  have hsum : ∑ i : ι, ((x₀ - x) i) ^ 2 ≤ 4 * (Fintype.card ι : ℝ) * b ^ 2 := by
    calc ∑ i : ι, ((x₀ - x) i) ^ 2 ≤ ∑ _i : ι, 4 * b ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [PiLp.sub_apply]
          have h1 := abs_le.mp (mem_linfBox_iff.mp hx₀ i)
          have h2 := abs_le.mp (mem_linfBox_iff.mp hx i)
          have habs : |x₀ i - x i| ≤ 2 * b := abs_le.mpr ⟨by linarith, by linarith⟩
          rw [← sq_abs (x₀ i - x i)]
          have hsq : |x₀ i - x i| ^ 2 ≤ (2 * b) ^ 2 :=
            sq_le_sq' (by linarith [abs_nonneg (x₀ i - x i)]) habs
          linarith
      _ = 4 * (Fintype.card ι : ℝ) * b ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  nlinarith

/-- Kullback–Leibler divergence $D_{\mathrm{KL}}(y \Vert y_0) = \sum_j y_j \log(y_j / (y_0)_j)$. -/
def simplexKLDiv {κ : Type*} [Fintype κ] (y₀ y : EuclideanSpace ℝ κ) : ℝ :=
  ∑ j : κ, y j * Real.log (y j / y₀ j)

theorem simplexKLDiv_def {κ : Type*} [Fintype κ] (y₀ y : EuclideanSpace ℝ κ) :
    simplexKLDiv y₀ y = ∑ j : κ, y j * Real.log (y j / y₀ j) := by rfl

private lemma mul_log_div_ge_sub {a p : ℝ} (ha : 0 ≤ a) (hp : 0 < p) :
    a - p ≤ a * Real.log (a / p) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp; linarith
  · have hlog : Real.log (p / a) ≤ p / a - 1 := Real.log_le_sub_one_of_pos (div_pos hp ha_pos)
    rw [show Real.log (a / p) = -Real.log (p / a) by rw [← Real.log_inv, inv_div]]
    have hmul := mul_le_mul_of_nonneg_left hlog ha
    have ha_ne : a ≠ 0 := ha_pos.ne'
    linarith [show a * (p / a - 1) = p - a by field_simp]

/-- Nonnegativity of `simplexKLDiv y₀ y` on `euclidSimplex κ` when `∀ j, 0 < y₀ j`. -/
theorem simplexKLDiv_nonneg {κ : Type*} [Fintype κ] {y₀ y : EuclideanSpace ℝ κ}
    (hy₀ : y₀ ∈ euclidSimplex κ) (hy : y ∈ euclidSimplex κ) (hy₀_pos : ∀ j, 0 < y₀ j) :
    0 ≤ simplexKLDiv y₀ y := by
  rw [simplexKLDiv_def]
  have hy_p : IsProbDist (WithLp.ofLp y) := mem_euclidSimplex_iff.mp hy
  have hy₀_p : IsProbDist (WithLp.ofLp y₀) := mem_euclidSimplex_iff.mp hy₀
  calc (0 : ℝ) = ∑ j : κ, y j - ∑ j : κ, y₀ j := by
        rw [hy_p.sum_eq_one, hy₀_p.sum_eq_one, sub_self]
    _ = ∑ j : κ, (y j - y₀ j) := (Finset.sum_sub_distrib _ _).symm
    _ ≤ ∑ j : κ, y j * Real.log (y j / y₀ j) :=
        Finset.sum_le_sum fun j _ ↦ mul_log_div_ge_sub (hy_p.nonneg j) (hy₀_pos j)

/-- Entropy bound `simplexKLDiv (uniformEuclidSimplex κ) y ≤ log |κ|` on `euclidSimplex κ`. -/
theorem simplexKLDiv_uniform_le_log_card {κ : Type*} [Fintype κ] [Nonempty κ]
    {y : EuclideanSpace ℝ κ} (hy : y ∈ euclidSimplex κ) :
    simplexKLDiv (uniformEuclidSimplex κ) y ≤ Real.log (Fintype.card κ) := by
  rw [simplexKLDiv_def]
  have hy_p : IsProbDist (WithLp.ofLp y) := mem_euclidSimplex_iff.mp hy
  have hcard_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  have heq : ∑ j : κ, y j * Real.log (y j / uniformEuclidSimplex κ j) =
      GameTheory.shiftedNegEntropy (WithLp.ofLp y) := by
    rw [GameTheory.shiftedNegEntropy_apply]
    have hterm : ∀ j : κ, y j * Real.log (y j / uniformEuclidSimplex κ j) =
        y j * Real.log (y j) + y j * Real.log (Fintype.card κ) := fun j ↦ by
      rw [uniformEuclidSimplex_apply, div_inv_eq_mul]
      rcases eq_or_lt_of_le (hy_p.nonneg j) with hj0 | hjpos
      · simp [← hj0]
      · rw [Real.log_mul hjpos.ne' hcard_pos.ne']; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hy_p.sum_eq_one, one_mul]
  rw [heq]; exact GameTheory.shiftedNegEntropy_le_log_card hy_p

/-- Coordinatewise Euclidean projection onto $\mathbb{B}_b^\iota$. -/
def boxProj {ι : Type*} (b : ℝ) (v : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ max (-b) (min b (v i))

theorem boxProj_def {ι : Type*} (b : ℝ) (v : EuclideanSpace ℝ ι) :
    boxProj b v = WithLp.toLp 2 fun i ↦ max (-b) (min b (v i)) := by rfl

@[simp]
theorem boxProj_apply {ι : Type*} (b : ℝ) (v : EuclideanSpace ℝ ι) (i : ι) :
    boxProj b v i = max (-b) (min b (v i)) := by rfl

/-- `boxProj b v` lies in `linfBox ι b` when `0 ≤ b`. -/
theorem boxProj_mem_linfBox {ι : Type*} {b : ℝ} (hb : 0 ≤ b) (v : EuclideanSpace ℝ ι) :
    boxProj b v ∈ linfBox ι b := by
  rw [mem_linfBox_iff]; intro i; rw [boxProj_apply, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- Variational inequality for `boxProj b v` onto `linfBox ι b`. -/
theorem inner_boxProj_le_zero {ι : Type*} [Fintype ι] {b : ℝ} (hb : 0 ≤ b)
    (v : EuclideanSpace ℝ ι) {x : EuclideanSpace ℝ ι} (hx : x ∈ linfBox ι b) :
    ⟪v - boxProj b v, x - boxProj b v⟫_ℝ ≤ 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  have hxi := abs_le.mp (mem_linfBox_iff.mp hx i)
  rw [Real.inner_apply, PiLp.sub_apply, PiLp.sub_apply, boxProj_apply]
  rcases le_or_gt (v i) (-b) with hv1 | hv1
  · have hmax : max (-b) (min b (v i)) = -b := by
      rw [min_eq_right (by linarith)]; exact max_eq_left hv1
    rw [hmax]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  · rcases le_or_gt (v i) b with hv2 | hv2
    · have hmax : max (-b) (min b (v i)) = v i := by
        rw [min_eq_right hv2]; exact max_eq_right hv1.le
      rw [hmax, sub_self, zero_mul]
    · have hmax : max (-b) (min b (v i)) = b := by
        rw [min_eq_left hv2.le]; exact max_eq_right (by linarith)
      rw [hmax]; exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)

/-- `boxProj b v` minimizes squared Euclidean distance to `v` over `linfBox ι b`. -/
theorem isMinOn_boxProj {ι : Type*} [Fintype ι] {b : ℝ} (hb : 0 ≤ b) (v : EuclideanSpace ℝ ι) :
    IsMinOn (fun x ↦ ‖x - v‖ ^ 2) (linfBox ι b) (boxProj b v) := by
  intro x hx
  change ‖boxProj b v - v‖ ^ 2 ≤ ‖x - v‖ ^ 2
  have hvi := inner_boxProj_le_zero hb v hx
  have hsplit : x - v = (x - boxProj b v) - (v - boxProj b v) := by abel
  have hsq : ‖x - v‖ ^ 2 =
      ‖x - boxProj b v‖ ^ 2 - 2 * ⟪x - boxProj b v, v - boxProj b v⟫_ℝ +
        ‖v - boxProj b v‖ ^ 2 := by rw [hsplit, norm_sub_sq_real]
  rw [real_inner_comm] at hsq
  have hproj : ‖boxProj b v - v‖ ^ 2 = ‖v - boxProj b v‖ ^ 2 := by rw [norm_sub_rev]
  nlinarith [sq_nonneg ‖x - boxProj b v‖]

/-- Continuity of `boxProj b`. -/
theorem continuous_boxProj {ι : Type*} (b : ℝ) : Continuous (boxProj (ι := ι) b) := by
  rw [funext (boxProj_def (ι := ι) b)]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  exact continuous_const.max (continuous_const.min (PiLp.continuous_apply 2 _ i))

/-- Primal Euclidean mirror descent update on $\mathbb{B}_b^\iota$. -/
def boxMirrorStep {ι : Type*} (b ηX : ℝ) (x gX : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  boxProj b (x - ηX • gX)

theorem boxMirrorStep_def {ι : Type*} (b ηX : ℝ) (x gX : EuclideanSpace ℝ ι) :
    boxMirrorStep b ηX x gX = boxProj b (x - ηX • gX) := by rfl

/-- `boxMirrorStep b ηX x gX` lies in `linfBox ι b` when `0 ≤ b`. -/
theorem boxMirrorStep_mem_linfBox {ι : Type*} {b : ℝ} (hb : 0 ≤ b) (ηX : ℝ)
    (x gX : EuclideanSpace ℝ ι) : boxMirrorStep b ηX x gX ∈ linfBox ι b :=
  boxProj_mem_linfBox hb _

/-- Proximal variational optimality of `boxMirrorStep`. -/
theorem isMinOn_boxMirrorStep {ι : Type*} [Fintype ι] {b : ℝ} (hb : 0 ≤ b) (ηX : ℝ)
    (x gX : EuclideanSpace ℝ ι) :
    IsMinOn (fun x' ↦ ⟪ηX • gX, x'⟫_ℝ + euclidBregmanDiv x x') (linfBox ι b)
      (boxMirrorStep b ηX x gX) := by
  intro x' hx'
  change ⟪ηX • gX, boxMirrorStep b ηX x gX⟫_ℝ + euclidBregmanDiv x (boxMirrorStep b ηX x gX) ≤
    ⟪ηX • gX, x'⟫_ℝ + euclidBregmanDiv x x'
  have hmin : ‖boxMirrorStep b ηX x gX - (x - ηX • gX)‖ ^ 2 ≤ ‖x' - (x - ηX • gX)‖ ^ 2 :=
    isMinOn_boxProj hb (x - ηX • gX) hx'
  have hid : ∀ w : EuclideanSpace ℝ ι,
      (1 / 2 : ℝ) * ‖w - (x - ηX • gX)‖ ^ 2 =
        ⟪ηX • gX, w⟫_ℝ + euclidBregmanDiv x w -
          (⟪ηX • gX, x⟫_ℝ - (1 / 2 : ℝ) * ‖ηX • gX‖ ^ 2) := fun w ↦ by
    have hsp : w - (x - ηX • gX) = (w - x) + ηX • gX := by abel
    have hinner : ⟪w - x, ηX • gX⟫_ℝ = ⟪ηX • gX, w⟫_ℝ - ⟪ηX • gX, x⟫_ℝ := by
      rw [real_inner_comm, inner_sub_right]
    rw [hsp, norm_add_sq_real, hinner, euclidBregmanDiv_def, norm_sub_rev x w]; ring
  have hhalf := mul_le_mul_of_nonneg_left hmin (by norm_num : (0 : ℝ) ≤ 1 / 2)
  linarith [hid (boxMirrorStep b ηX x gX), hid x']

/-- Dual multiplicative-weights / KL mirror descent update on $\Delta^\kappa$. -/
def simplexMirrorStep {κ : Type*} [Fintype κ] (ηY : ℝ) (y : EuclideanSpace ℝ κ)
    (gY : κ → ℝ) : EuclideanSpace ℝ κ :=
  WithLp.toLp 2 fun j ↦ (y j * Real.exp (-ηY * gY j)) / ∑ j' : κ, y j' * Real.exp (-ηY * gY j')

theorem simplexMirrorStep_def {κ : Type*} [Fintype κ] (ηY : ℝ) (y : EuclideanSpace ℝ κ)
    (gY : κ → ℝ) :
    simplexMirrorStep ηY y gY =
      WithLp.toLp 2 fun j ↦
        (y j * Real.exp (-ηY * gY j)) / ∑ j' : κ, y j' * Real.exp (-ηY * gY j') := by rfl

@[simp]
theorem simplexMirrorStep_apply {κ : Type*} [Fintype κ] (ηY : ℝ) (y : EuclideanSpace ℝ κ)
    (gY : κ → ℝ) (j : κ) :
    simplexMirrorStep ηY y gY j =
      (y j * Real.exp (-ηY * gY j)) / ∑ j' : κ, y j' * Real.exp (-ηY * gY j') := by rfl

private lemma simplexMirrorStep_denom_pos {κ : Type*} [Fintype κ]
    (ηY : ℝ) {y : EuclideanSpace ℝ κ} (hy : y ∈ euclidSimplex κ) (gY : κ → ℝ) :
    0 < ∑ j' : κ, y j' * Real.exp (-ηY * gY j') := by
  have hyp := mem_euclidSimplex_iff.mp hy
  obtain ⟨j₀, hj₀⟩ := hyp.exists_pos
  exact lt_of_lt_of_le (mul_pos hj₀ (Real.exp_pos _))
    (Finset.single_le_sum (fun j' _ ↦ mul_nonneg (hyp.nonneg j') (Real.exp_pos _).le)
      (Finset.mem_univ j₀))

/-- `simplexMirrorStep ηY y gY` belongs to `euclidSimplex κ`. -/
theorem simplexMirrorStep_mem_euclidSimplex {κ : Type*} [Fintype κ]
    (ηY : ℝ) {y : EuclideanSpace ℝ κ} (hy : y ∈ euclidSimplex κ) (gY : κ → ℝ) :
    simplexMirrorStep ηY y gY ∈ euclidSimplex κ := by
  rw [mem_euclidSimplex_iff, isProbDist_iff]
  have hyp := mem_euclidSimplex_iff.mp hy
  have hZ := simplexMirrorStep_denom_pos ηY hy gY
  refine ⟨fun j ↦ div_nonneg (mul_nonneg (hyp.nonneg j) (Real.exp_pos _).le) hZ.le, ?_⟩
  simp only [simplexMirrorStep_apply, ← Finset.sum_div]
  exact div_self hZ.ne'

/-- `simplexMirrorStep` preserves strict positivity on `euclidSimplex κ`. -/
theorem simplexMirrorStep_pos {κ : Type*} [Fintype κ]
    (ηY : ℝ) {y : EuclideanSpace ℝ κ} (hy : y ∈ euclidSimplex κ) (hy_pos : ∀ j, 0 < y j)
    (gY : κ → ℝ) (j : κ) : 0 < simplexMirrorStep ηY y gY j := by
  rw [simplexMirrorStep_apply]
  exact div_pos (mul_pos (hy_pos j) (Real.exp_pos _)) (simplexMirrorStep_denom_pos ηY hy gY)

/-- Proximal KL variational optimality of `simplexMirrorStep` on `euclidSimplex κ`. -/
theorem isMinOn_simplexMirrorStep {κ : Type*} [Fintype κ]
    (ηY : ℝ) {y : EuclideanSpace ℝ κ} (hy : y ∈ euclidSimplex κ) (hy_pos : ∀ j, 0 < y j)
    (gY : κ → ℝ) :
    IsMinOn (fun y' ↦ (∑ j, (ηY * gY j) * y' j) + simplexKLDiv y y')
      (euclidSimplex κ) (simplexMirrorStep ηY y gY) := by
  intro y' hy'
  let yPlus := simplexMirrorStep ηY y gY
  change (∑ j, (ηY * gY j) * yPlus j) + simplexKLDiv y yPlus ≤
    (∑ j, (ηY * gY j) * y' j) + simplexKLDiv y y'
  let Z : ℝ := ∑ j' : κ, y j' * Real.exp (-ηY * gY j')
  have hZ : 0 < Z := simplexMirrorStep_denom_pos ηY hy gY
  have hyPlus_mem := simplexMirrorStep_mem_euclidSimplex ηY hy gY
  have hyPlus_pos := simplexMirrorStep_pos ηY hy hy_pos gY
  have hkl_nn := simplexKLDiv_nonneg hyPlus_mem hy' hyPlus_pos
  have hid : ∀ w ∈ euclidSimplex κ,
      (∑ j, (ηY * gY j) * w j) + simplexKLDiv y w = simplexKLDiv yPlus w - Real.log Z :=
    fun w hw ↦ by
      have hwp := mem_euclidSimplex_iff.mp hw
      rw [simplexKLDiv_def, simplexKLDiv_def]
      have hterm : ∀ j : κ,
          (ηY * gY j) * w j + w j * Real.log (w j / y j) =
            w j * Real.log (w j / yPlus j) - w j * Real.log Z := fun j ↦ by
        rcases eq_or_lt_of_le (hwp.nonneg j) with hwj0 | hwj_pos
        · simp [← hwj0]
        · have hyj_ne : y j ≠ 0 := (hy_pos j).ne'
          have hyPj_eq : yPlus j = (y j * Real.exp (-ηY * gY j)) / Z :=
            simplexMirrorStep_apply ηY y gY j
          have hlog : Real.log (w j / yPlus j) =
              Real.log (w j / y j) + ηY * gY j + Real.log Z := by
            rw [hyPj_eq, Real.log_div hwj_pos.ne'
              (div_pos (mul_pos (hy_pos j) (Real.exp_pos _)) hZ).ne',
              Real.log_div (mul_pos (hy_pos j) (Real.exp_pos _)).ne' hZ.ne',
              Real.log_mul hyj_ne (Real.exp_pos _).ne', Real.log_exp,
              Real.log_div hwj_pos.ne' hyj_ne]; ring
          rw [hlog]; ring
      simp_rw [← Finset.sum_add_distrib, hterm, Finset.sum_sub_distrib, ← Finset.sum_mul,
        hwp.sum_eq_one, one_mul]
  have hkl_zero : simplexKLDiv yPlus yPlus = 0 := by
    rw [simplexKLDiv_def]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [div_self (hyPlus_pos j).ne', Real.log_one, mul_zero]
  rw [hid yPlus hyPlus_mem, hkl_zero, hid y' hy']
  linarith

end DivergencesAndMirrorSteps

/-! ### 3. Exponential-Quadratic Bounds and Deterministic Regret Bounds -/

section RegretBounds

/-- Deterministic regret bound for `boxMirrorStep` on `linfBox ι b`. -/
theorem sum_boxMirrorStep_inner_le {ι : Type*} [Fintype ι] {b : ℝ} (hb : 0 ≤ b)
    (ηX : ℝ) (xseq gX : ℕ → EuclideanSpace ℝ ι) (T : ℕ)
    (hstep : ∀ t < T, xseq (t + 1) = boxMirrorStep b ηX (xseq t) (gX t))
    {x : EuclideanSpace ℝ ι} (hx : x ∈ linfBox ι b) :
    ∑ t ∈ Finset.range T, ⟪ηX • gX t, xseq t - x⟫_ℝ ≤
      euclidBregmanDiv (xseq 0) x + (ηX ^ 2 / 2) * ∑ t ∈ Finset.range T, ‖gX t‖ ^ 2 := by
  have hterm : ∀ t < T, ⟪ηX • gX t, xseq t - x⟫_ℝ ≤
      euclidBregmanDiv (xseq t) x - euclidBregmanDiv (xseq (t + 1)) x +
        (ηX ^ 2 / 2) * ‖gX t‖ ^ 2 := fun t ht ↦ by
    have hvi := inner_boxProj_le_zero hb (xseq t - ηX • gX t) hx
    rw [← boxMirrorStep_def, ← hstep t ht] at hvi
    have hsplit : xseq t - ηX • gX t - xseq (t + 1) =
        (xseq t - xseq (t + 1)) - ηX • gX t := by abel
    rw [hsplit, inner_sub_left] at hvi
    have h3pt : ⟪xseq t - xseq (t + 1), x - xseq (t + 1)⟫_ℝ =
        euclidBregmanDiv (xseq (t + 1)) x - euclidBregmanDiv (xseq t) x +
          euclidBregmanDiv (xseq t) (xseq (t + 1)) := by
      rw [euclidBregmanDiv_def, euclidBregmanDiv_def, euclidBregmanDiv_def]
      have hid : ‖xseq t - x‖ ^ 2 =
          ‖(xseq t - xseq (t + 1)) - (x - xseq (t + 1))‖ ^ 2 := by
        exact congrArg (fun v ↦ ‖v‖ ^ 2) (by abel)
      have hsub_sq := norm_sub_sq_real (xseq t - xseq (t + 1)) (x - xseq (t + 1))
      rw [norm_sub_rev x (xseq (t + 1))] at hsub_sq
      linarith
    have hyoung : ⟪ηX • gX t, xseq t - xseq (t + 1)⟫_ℝ ≤
        euclidBregmanDiv (xseq t) (xseq (t + 1)) + (ηX ^ 2 / 2) * ‖gX t‖ ^ 2 := by
      have hcs := real_inner_le_norm (ηX • gX t) (xseq t - xseq (t + 1))
      rw [norm_smul, Real.norm_eq_abs] at hcs
      rw [euclidBregmanDiv_def]
      nlinarith [sq_nonneg (|ηX| * ‖gX t‖ - ‖xseq t - xseq (t + 1)‖), sq_abs ηX]
    have hdecomp : ⟪ηX • gX t, xseq t - x⟫_ℝ =
        ⟪ηX • gX t, xseq t - xseq (t + 1)⟫_ℝ - ⟪ηX • gX t, x - xseq (t + 1)⟫_ℝ := by
      rw [← inner_sub_right]; exact congrArg (inner ℝ (ηX • gX t)) (by abel)
    linarith
  calc ∑ t ∈ Finset.range T, ⟪ηX • gX t, xseq t - x⟫_ℝ
      ≤ ∑ t ∈ Finset.range T, (euclidBregmanDiv (xseq t) x - euclidBregmanDiv (xseq (t + 1)) x +
          (ηX ^ 2 / 2) * ‖gX t‖ ^ 2) :=
        Finset.sum_le_sum fun t ht ↦ hterm t (Finset.mem_range.mp ht)
    _ = (∑ t ∈ Finset.range T, (euclidBregmanDiv (xseq t) x - euclidBregmanDiv (xseq (t + 1)) x)) +
          ∑ t ∈ Finset.range T, (ηX ^ 2 / 2) * ‖gX t‖ ^ 2 := Finset.sum_add_distrib
    _ = (euclidBregmanDiv (xseq 0) x - euclidBregmanDiv (xseq T) x) +
          (ηX ^ 2 / 2) * ∑ t ∈ Finset.range T, ‖gX t‖ ^ 2 := by
        rw [Finset.sum_range_sub' (fun t ↦ euclidBregmanDiv (xseq t) x) T, ← Finset.mul_sum]
    _ ≤ euclidBregmanDiv (xseq 0) x + (ηX ^ 2 / 2) * ∑ t ∈ Finset.range T, ‖gX t‖ ^ 2 := by
        linarith [euclidBregmanDiv_nonneg (xseq T) x]

private lemma exp_neg_sub_one_add_le_half_sq {s : ℝ} (hs : 0 ≤ s) :
    Real.exp (-s) - 1 + s ≤ (1 / 2 : ℝ) * s ^ 2 := by
  let f : ℝ → ℝ := fun u ↦ Real.exp (-u) - 1 + u - (1 / 2 : ℝ) * u ^ 2
  let f' : ℝ → ℝ := fun u ↦ -Real.exp (-u) + 1 - u
  have hf_deriv : ∀ u : ℝ, HasDerivAt f (f' u) u := fun u ↦ by
    have h1 : HasDerivAt (fun x ↦ Real.exp (-x)) (-Real.exp (-u)) u := by
      have hc := (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_id u).neg
      simpa only [Function.comp_def, mul_neg, mul_one] using hc
    have h2 : HasDerivAt (fun x ↦ (1 / 2 : ℝ) * x ^ 2) u u := by
      simpa only [show (1 / 2 : ℝ) * (↑(2 : ℕ) * u ^ (2 - 1)) = u by norm_num; ring] using
        (hasDerivAt_pow 2 u).const_mul (1 / 2 : ℝ)
    exact ((h1.sub_const 1).add (hasDerivAt_id u)).sub h2
  have hf'_nonpos : ∀ u ≥ 0, f' u ≤ 0 := fun u _ ↦ by
    dsimp only [f']; linarith [Real.add_one_le_exp (-u)]
  have hle : f s ≤ f 0 :=
    image_le_of_deriv_right_le_deriv_boundary (a := 0) (b := s)
      (f := f) (f' := f') (B := fun _ ↦ f 0) (B' := fun _ ↦ 0)
      (fun u _ ↦ (hf_deriv u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hf_deriv u).hasDerivWithinAt)
      le_rfl continuousOn_const (fun u _ ↦ hasDerivWithinAt_const u (Ici u) (f 0))
      (fun u hu ↦ hf'_nonpos u hu.1) ⟨hs, le_rfl⟩
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at hle; dsimp only [f] at hle; linarith

private lemma exp_sub_one_sub_le_quad_of_endpoint {a c : ℝ} (hc : 1 / 2 < c)
    (hend : Real.exp a - 1 - a ≤ c * a ^ 2) {u : ℝ} (hu0 : 0 ≤ u) (hua : u ≤ a) :
    Real.exp u - 1 - u ≤ c * u ^ 2 := by
  let ψ : ℝ → ℝ := fun x ↦ Real.exp x - 1 - x - c * x ^ 2
  let ψ' : ℝ → ℝ := fun x ↦ Real.exp x - 1 - 2 * c * x
  let ψ'' : ℝ → ℝ := fun x ↦ Real.exp x - 2 * c
  have hψ_d : ∀ x : ℝ, HasDerivAt ψ (ψ' x) x := fun x ↦ by
    have h2 : HasDerivAt (fun t ↦ c * t ^ 2) (2 * c * x) x := by
      simpa only [show c * (↑(2 : ℕ) * x ^ (2 - 1)) = 2 * c * x by norm_num; ring] using
        (hasDerivAt_pow 2 x).const_mul c
    exact (((Real.hasDerivAt_exp x).sub_const 1).sub (hasDerivAt_id x)).sub h2
  have hψ'_d : ∀ x : ℝ, HasDerivAt ψ' (ψ'' x) x := fun x ↦ by
    have h2 : HasDerivAt (fun t ↦ 2 * c * t) (2 * c) x := by
      simpa only [mul_one] using (hasDerivAt_id' x).const_mul (2 * c)
    exact ((Real.hasDerivAt_exp x).sub_const 1).sub h2
  have hψ_conv : ConvexOn ℝ (Ici (Real.log (2 * c))) ψ := by
    have hc_pos : 0 < 2 * c := by linarith
    refine strongConvexOn_zero.mp
      (PaperLib.Optimization.FirstOrder.strongConvexOn_of_deriv2_ge (convex_Ici _)
        (fun x _ ↦ hψ_d x) (fun x _ ↦ hψ'_d x) fun x hx ↦ ?_)
    have hexp_ge : 2 * c ≤ Real.exp x := by
      rw [← Real.exp_log hc_pos]; exact Real.exp_le_exp.mpr hx
    dsimp only [ψ'']; linarith
  have hneg_before : ∀ x, 0 ≤ x → x ≤ Real.log (2 * c) → ψ x ≤ 0 := fun x hx0 hxl ↦ by
    have hψ''_np : ∀ t ∈ Ico 0 x, ψ'' t ≤ 0 := fun t ht ↦ by
      have hc_pos : 0 < 2 * c := by linarith
      have hexp_le : Real.exp t ≤ 2 * c := by
        rw [← Real.exp_log hc_pos]; exact Real.exp_le_exp.mpr (ht.2.le.trans hxl)
      dsimp only [ψ'']; linarith
    have hψ'_np : ∀ t ∈ Icc 0 x, ψ' t ≤ 0 := fun t ht ↦ by
      have h := image_le_of_deriv_right_le_deriv_boundary (a := 0) (b := x)
        (f := ψ') (f' := ψ'') (B := fun _ ↦ ψ' 0) (B' := fun _ ↦ 0)
        (fun s _ ↦ (hψ'_d s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hψ'_d s).hasDerivWithinAt)
        le_rfl continuousOn_const (fun s _ ↦ hasDerivWithinAt_const s (Ici s) (ψ' 0))
        hψ''_np ht
      have hψ'0 : ψ' 0 = 0 := by simp [ψ']
      linarith
    have hψ_np := image_le_of_deriv_right_le_deriv_boundary (a := 0) (b := x)
      (f := ψ) (f' := ψ') (B := fun _ ↦ ψ 0) (B' := fun _ ↦ 0)
      (fun s _ ↦ (hψ_d s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hψ_d s).hasDerivWithinAt)
      le_rfl continuousOn_const (fun s _ ↦ hasDerivWithinAt_const s (Ici s) (ψ 0))
      (fun s hs ↦ hψ'_np s (Ico_subset_Icc_self hs)) ⟨hx0, le_rfl⟩
    have hψ0 : ψ 0 = 0 := by simp [ψ]
    linarith
  suffices hψu : ψ u ≤ 0 by dsimp only [ψ] at hψu; linarith
  rcases le_or_gt u (Real.log (2 * c)) with hul | hul
  · exact hneg_before u hu0 hul
  · have hl_pos : 0 < Real.log (2 * c) := Real.log_pos (by linarith)
    have hla : Real.log (2 * c) < a := hul.trans_le hua
    have hψl : ψ (Real.log (2 * c)) ≤ 0 := hneg_before _ hl_pos.le le_rfl
    have hψa : ψ a ≤ 0 := by dsimp only [ψ]; linarith
    let t : ℝ := (u - Real.log (2 * c)) / (a - Real.log (2 * c))
    have hden_pos : 0 < a - Real.log (2 * c) := sub_pos.mpr hla
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hul.le) hden_pos.le
    have ht1 : t ≤ 1 := (div_le_one hden_pos).mpr (sub_le_sub_right hua _)
    have hu_comb : (1 - t) • Real.log (2 * c) + t • a = u := by
      simp only [t, smul_eq_mul]; field_simp [hden_pos.ne']; ring
    have hcv := hψ_conv.2 (show Real.log (2 * c) ∈ Ici (Real.log (2 * c)) from le_rfl)
      (show a ∈ Ici (Real.log (2 * c)) from hla.le) (sub_nonneg.mpr ht1) ht0 (by ring)
    rw [hu_comb] at hcv; dsimp only [smul_eq_mul] at hcv; nlinarith

/-- Sharp exponential-quadratic bound for `|s| ≤ 1 / 2` with constant `3 / 5`. -/
theorem exp_neg_sub_one_add_le_three_fifths_sq {s : ℝ} (hs : |s| ≤ 1 / 2) :
    Real.exp (-s) - 1 + s ≤ (3 / 5 : ℝ) * s ^ 2 := by
  rcases le_or_gt 0 s with hs0 | hs_neg
  · nlinarith [exp_neg_sub_one_add_le_half_sq hs0, sq_nonneg s]
  · have hu0 : 0 ≤ -s := by linarith
    have hua : -s ≤ 1 / 2 := by linarith [(abs_le.mp hs).1]
    have hend : Real.exp (1 / 2 : ℝ) - 1 - (1 / 2 : ℝ) ≤ (3 / 5 : ℝ) * (1 / 2 : ℝ) ^ 2 := by
      have hexp_sq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
        rw [sq, ← Real.exp_add]; norm_num
      have hexp1 : Real.exp 1 ≤ (33 / 20 : ℝ) ^ 2 := Real.exp_one_lt_d9.le.trans (by norm_num)
      have hle : Real.exp (1 / 2 : ℝ) ≤ 33 / 20 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      linarith
    have hquad := exp_sub_one_sub_le_quad_of_endpoint (by norm_num) hend hu0 hua
    linarith [show (-s) ^ 2 = s ^ 2 by ring]

/-- Sharp exponential-quadratic bound for `|s| ≤ 1` with constant `3 / 4`. -/
theorem exp_neg_sub_one_add_le_three_fourths_sq {s : ℝ} (hs : |s| ≤ 1) :
    Real.exp (-s) - 1 + s ≤ (3 / 4 : ℝ) * s ^ 2 := by
  rcases le_or_gt 0 s with hs0 | hs_neg
  · nlinarith [exp_neg_sub_one_add_le_half_sq hs0, sq_nonneg s]
  · have hu0 : 0 ≤ -s := by linarith
    have hua : -s ≤ 1 := by linarith [(abs_le.mp hs).1]
    have hend : Real.exp 1 - 1 - 1 ≤ (3 / 4 : ℝ) * 1 ^ 2 := by linarith [Real.exp_one_lt_d9]
    have hquad := exp_sub_one_sub_le_quad_of_endpoint (by norm_num) hend hu0 hua
    linarith [show (-s) ^ 2 = s ^ 2 by ring]

private lemma simplexMirrorStep_one_step_le {κ : Type*} [Fintype κ]
    {a c ηY : ℝ} (hquad : ∀ s : ℝ, |s| ≤ a → Real.exp (-s) - 1 + s ≤ c * s ^ 2)
    {y yNext u : EuclideanSpace ℝ κ} {gY : κ → ℝ}
    (hy : y ∈ euclidSimplex κ) (hy_pos : ∀ j, 0 < y j) (hu : u ∈ euclidSimplex κ)
    (hstep : yNext = simplexMirrorStep ηY y gY) (hnorm : ‖ηY • gY‖ ≤ a) :
    ∑ j : κ, (ηY * gY j) * (y j - u j) ≤
      simplexKLDiv y u - simplexKLDiv yNext u +
        c * ηY ^ 2 * simplexLocalNormSq (WithLp.ofLp y) gY := by
  let Z : ℝ := ∑ j' : κ, y j' * Real.exp (-ηY * gY j')
  have hZ : 0 < Z := simplexMirrorStep_denom_pos ηY hy gY
  have hyp := mem_euclidSimplex_iff.mp hy
  have hup := mem_euclidSimplex_iff.mp hu
  have hkl_diff : simplexKLDiv y u - simplexKLDiv yNext u =
      -(∑ j : κ, (ηY * gY j) * u j) - Real.log Z := by
    rw [simplexKLDiv_def, simplexKLDiv_def]
    have hterm : ∀ j : κ,
        u j * Real.log (u j / y j) - u j * Real.log (u j / yNext j) =
          -(ηY * gY j) * u j - u j * Real.log Z := fun j ↦ by
      rcases eq_or_lt_of_le (hup.nonneg j) with huj0 | huj_pos
      · simp [← huj0]
      · have hyj_ne : y j ≠ 0 := (hy_pos j).ne'
        have hyNj_eq : yNext j = (y j * Real.exp (-ηY * gY j)) / Z := by
          rw [hstep, simplexMirrorStep_apply]
        have hlog : Real.log (u j / yNext j) =
            Real.log (u j / y j) + ηY * gY j + Real.log Z := by
          rw [hyNj_eq, Real.log_div huj_pos.ne'
            (div_pos (mul_pos (hy_pos j) (Real.exp_pos _)) hZ).ne',
            Real.log_div (mul_pos (hy_pos j) (Real.exp_pos _)).ne' hZ.ne',
            Real.log_mul hyj_ne (Real.exp_pos _).ne', Real.log_exp,
            Real.log_div huj_pos.ne' hyj_ne]; ring
        rw [hlog]; ring
    simp_rw [← Finset.sum_sub_distrib, hterm, Finset.sum_sub_distrib, ← Finset.sum_mul,
      hup.sum_eq_one, one_mul, neg_mul, Finset.sum_neg_distrib]
  have hlogZ : Real.log Z ≤
      -(∑ j : κ, (ηY * gY j) * y j) + c * ηY ^ 2 * simplexLocalNormSq (WithLp.ofLp y) gY := by
    have hlog_le : Real.log Z ≤ Z - 1 := Real.log_le_sub_one_of_pos hZ
    have hZ_sub : Z - 1 = ∑ j : κ, y j * (Real.exp (-ηY * gY j) - 1) := by
      dsimp only [Z]; simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hyp.sum_eq_one]
    have hsum_le : ∑ j : κ, y j * (Real.exp (-ηY * gY j) - 1) ≤
        ∑ j : κ, y j * (-(ηY * gY j) + c * (ηY * gY j) ^ 2) := by
      refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hyp.nonneg j)
      have hj_norm : |ηY * gY j| ≤ a := by
        simpa [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs] using
          (norm_le_pi_norm (ηY • gY) j).trans hnorm
      have hqj := hquad (ηY * gY j) hj_norm
      rw [show -(ηY * gY j) = -ηY * gY j by ring] at hqj
      linarith
    have hrhs : ∑ j : κ, y j * (-(ηY * gY j) + c * (ηY * gY j) ^ 2) =
        -(∑ j : κ, (ηY * gY j) * y j) + c * ηY ^ 2 * simplexLocalNormSq (WithLp.ofLp y) gY := by
      rw [simplexLocalNormSq_apply]
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      · exact Finset.sum_congr rfl fun j _ ↦ by ring
    linarith
  have hsplit : ∑ j : κ, (ηY * gY j) * (y j - u j) =
      (∑ j : κ, (ηY * gY j) * y j) - ∑ j : κ, (ηY * gY j) * u j := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  linarith

private lemma sum_simplexMirrorStep_inner_le_of_quad {κ : Type*} [Fintype κ]
    {a c ηY : ℝ} (hquad : ∀ s : ℝ, |s| ≤ a → Real.exp (-s) - 1 + s ≤ c * s ^ 2)
    (yseq : ℕ → EuclideanSpace ℝ κ) (gY : ℕ → κ → ℝ) (T : ℕ)
    (hy0 : yseq 0 ∈ euclidSimplex κ) (hy0_pos : ∀ j, 0 < yseq 0 j)
    (hstep : ∀ t < T, yseq (t + 1) = simplexMirrorStep ηY (yseq t) (gY t))
    (hnorm : ∀ t < T, ‖ηY • gY t‖ ≤ a) {y : EuclideanSpace ℝ κ} (hy : y ∈ euclidSimplex κ) :
    ∑ t ∈ Finset.range T, ∑ j : κ, (ηY * gY t j) * (yseq t j - y j) ≤
      simplexKLDiv (yseq 0) y +
        c * ηY ^ 2 * ∑ t ∈ Finset.range T, simplexLocalNormSq (WithLp.ofLp (yseq t)) (gY t) := by
  have hy_inv : ∀ t ≤ T, yseq t ∈ euclidSimplex κ ∧ ∀ j, 0 < yseq t j := by
    intro t ht
    induction t with
    | zero => exact ⟨hy0, hy0_pos⟩
    | succ t ih =>
      have ht_lt : t < T := Nat.lt_of_succ_le ht
      obtain ⟨hmem, hpos⟩ := ih ht_lt.le
      rw [hstep t ht_lt]
      exact ⟨simplexMirrorStep_mem_euclidSimplex ηY hmem (gY t),
        simplexMirrorStep_pos ηY hmem hpos (gY t)⟩
  have hterm : ∀ t < T, ∑ j : κ, (ηY * gY t j) * (yseq t j - y j) ≤
      simplexKLDiv (yseq t) y - simplexKLDiv (yseq (t + 1)) y +
        c * ηY ^ 2 * simplexLocalNormSq (WithLp.ofLp (yseq t)) (gY t) := fun t ht ↦
    simplexMirrorStep_one_step_le hquad (hy_inv t ht.le).1 (hy_inv t ht.le).2 hy
      (hstep t ht) (hnorm t ht)
  calc ∑ t ∈ Finset.range T, ∑ j : κ, (ηY * gY t j) * (yseq t j - y j)
      ≤ ∑ t ∈ Finset.range T, (simplexKLDiv (yseq t) y - simplexKLDiv (yseq (t + 1)) y +
          c * ηY ^ 2 * simplexLocalNormSq (WithLp.ofLp (yseq t)) (gY t)) :=
        Finset.sum_le_sum fun t ht ↦ hterm t (Finset.mem_range.mp ht)
    _ = (∑ t ∈ Finset.range T, (simplexKLDiv (yseq t) y - simplexKLDiv (yseq (t + 1)) y)) +
          ∑ t ∈ Finset.range T, c * ηY ^ 2 * simplexLocalNormSq (WithLp.ofLp (yseq t)) (gY t) :=
        Finset.sum_add_distrib
    _ = (simplexKLDiv (yseq 0) y - simplexKLDiv (yseq T) y) +
          c * ηY ^ 2 * ∑ t ∈ Finset.range T, simplexLocalNormSq (WithLp.ofLp (yseq t)) (gY t) := by
        rw [Finset.sum_range_sub' (fun t ↦ simplexKLDiv (yseq t) y) T, ← Finset.mul_sum]
    _ ≤ simplexKLDiv (yseq 0) y +
          c * ηY ^ 2 * ∑ t ∈ Finset.range T, simplexLocalNormSq (WithLp.ofLp (yseq t)) (gY t) := by
        linarith [simplexKLDiv_nonneg (hy_inv T le_rfl).1 hy (hy_inv T le_rfl).2]

/-- Deterministic KL mirror-descent regret bound when `‖ηY • gY t‖ ≤ 1 / 2` (factor `3 / 5`). -/
theorem sum_simplexMirrorStep_inner_le_half {κ : Type*} [Fintype κ]
    (ηY : ℝ) (yseq : ℕ → EuclideanSpace ℝ κ) (gY : ℕ → κ → ℝ) (T : ℕ)
    (hy0 : yseq 0 ∈ euclidSimplex κ) (hy0_pos : ∀ j, 0 < yseq 0 j)
    (hstep : ∀ t < T, yseq (t + 1) = simplexMirrorStep ηY (yseq t) (gY t))
    (hnorm : ∀ t < T, ‖ηY • gY t‖ ≤ 1 / 2) {y : EuclideanSpace ℝ κ} (hy : y ∈ euclidSimplex κ) :
    ∑ t ∈ Finset.range T, ∑ j : κ, (ηY * gY t j) * (yseq t j - y j) ≤
      simplexKLDiv (yseq 0) y +
        (3 / 5 : ℝ) * ηY ^ 2 *
          ∑ t ∈ Finset.range T, simplexLocalNormSq (WithLp.ofLp (yseq t)) (gY t) :=
  sum_simplexMirrorStep_inner_le_of_quad (fun _ hs ↦ exp_neg_sub_one_add_le_three_fifths_sq hs)
    yseq gY T hy0 hy0_pos hstep hnorm hy

/-- Deterministic KL mirror-descent regret bound when `‖ηY • gY t‖ ≤ 1` (factor `3 / 4`). -/
theorem sum_simplexMirrorStep_inner_le_one {κ : Type*} [Fintype κ]
    (ηY : ℝ) (yseq : ℕ → EuclideanSpace ℝ κ) (gY : ℕ → κ → ℝ) (T : ℕ)
    (hy0 : yseq 0 ∈ euclidSimplex κ) (hy0_pos : ∀ j, 0 < yseq 0 j)
    (hstep : ∀ t < T, yseq (t + 1) = simplexMirrorStep ηY (yseq t) (gY t))
    (hnorm : ∀ t < T, ‖ηY • gY t‖ ≤ 1) {y : EuclideanSpace ℝ κ} (hy : y ∈ euclidSimplex κ) :
    ∑ t ∈ Finset.range T, ∑ j : κ, (ηY * gY t j) * (yseq t j - y j) ≤
      simplexKLDiv (yseq 0) y +
        (3 / 4 : ℝ) * ηY ^ 2 *
          ∑ t ∈ Finset.range T, simplexLocalNormSq (WithLp.ofLp (yseq t)) (gY t) :=
  sum_simplexMirrorStep_inner_le_of_quad (fun _ hs ↦ exp_neg_sub_one_add_le_three_fourths_sq hs)
    yseq gY T hy0 hy0_pos hstep hnorm hy

end RegretBounds

end Papers.arxiv_2505_21639

end
