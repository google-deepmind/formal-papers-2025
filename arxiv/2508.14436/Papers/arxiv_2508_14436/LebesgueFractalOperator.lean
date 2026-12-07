module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Asheesh Kumar Yadav, Himanshu Kumar,
Saurabh Verma, and Bilel Selmi, "Barnsley-Navascués fractal operators on Banach spaces on the
Sierpiński gasket", arXiv:2508.14436 (v2), https://arxiv.org/abs/2508.14436.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2508_14436.FractalInterpolation
public import Papers.arxiv_2508_14436.Perturbation
public import Papers.arxiv_2508_14436.SelfSimilarMeasure

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Lebesgue $\alpha$-Fractal Functions and Fractal Operators on $\mathcal{L}_q(SG, \nu_p)$

This module formalizes the Read–Bajraktarević operator on $L^q(SG, \nu_p)$ ($1 \le q < \infty$),
existence and uniqueness of Lebesgue $\alpha$-fractal functions $f^\alpha_{N,b}$, and the
bounded linear fractal operator $\mathcal{F}^\alpha_{N,T} : L^q(SG, \nu_p) \to L^q(SG, \nu_p)$
together with its perturbation error bound, operator norm estimate, lower bound and injectivity,
Casazza–Christensen topological automorphism and inverse norm bounds, fixed-point correspondence,
unit lower norm bound when $1 \in \sigma_p(T)$, non-compactness, and Fredholmness with index zero
from Section 3.4 of Asheesh Kumar Yadav, Himanshu Kumar, Saurabh Verma, and Bilel Selmi,
*Barnsley-Navascués fractal operators on Banach spaces on the Sierpiński gasket*
(`arXiv:2508.14436v2`).

## Main declarations

- **Scaling $\mathcal{L}_\infty$ norm and $q$-contraction constants**:
  `Papers.arxiv_2508_14436.sgLInfNorm`, `Papers.arxiv_2508_14436.eLpNorm_toReal_le_sgLInfNorm`,
  `Papers.arxiv_2508_14436.sgLInfNorm_nonneg`, `Papers.arxiv_2508_14436.sgLInfNorm_lt_iff`,
  `Papers.arxiv_2508_14436.sgLInfNorm_zero`, `Papers.arxiv_2508_14436.sgLpContractionSum`,
  `Papers.arxiv_2508_14436.sgLpContractionSum_le_sgLInfNorm_rpow`,
  `Papers.arxiv_2508_14436.sgLpContractionFactor`.
- **Read–Bajraktarević contraction and $\alpha$-fractal functions on $L^q(SG, \nu_p)$**:
  `Papers.arxiv_2508_14436.sgLpRBApply`, `Papers.arxiv_2508_14436.sgLpRBOp`,
  `Papers.arxiv_2508_14436.contractingWith_sgLpRBOp`,
  `Papers.arxiv_2508_14436.existsUnique_lpAlphaFractalLp`,
  `Papers.arxiv_2508_14436.lpAlphaFractalLp`, `Papers.arxiv_2508_14436.lpAlphaFractal`,
  `Papers.arxiv_2508_14436.lpAlphaFractal_sgVertexSet`,
  `Papers.arxiv_2508_14436.lpAlphaFractal_eq_on_sgCell_sdiff_sgVertexSet`,
  `Papers.arxiv_2508_14436.lpAlphaFractal_eq_on_sgCell_ae`.
- **Fractal operator $\mathcal{F}^\alpha_{N,T}$ and operator-theoretic properties**:
  `Papers.arxiv_2508_14436.lpFractalOp`,
  `Papers.arxiv_2508_14436.lpFractalOp_sub_norm_le`,
  `Papers.arxiv_2508_14436.lpFractalOp_eq_id_of_sgLInfNorm_eq_zero`,
  `Papers.arxiv_2508_14436.lpFractalOp_eq_id_of_eq_id`,
  `Papers.arxiv_2508_14436.opNorm_lpFractalOp_le`,
  `Papers.arxiv_2508_14436.antilipschitz_and_injective_lpFractalOp`,
  `Papers.arxiv_2508_14436.lpFractalOpEquiv`,
  `Papers.arxiv_2508_14436.le_opNorm_lpFractalOpEquiv_symm`,
  `Papers.arxiv_2508_14436.opNorm_lpFractalOpEquiv_symm_le`,
  `Papers.arxiv_2508_14436.lpFractalOp_fixedPoint_of_fixedPoint`,
  `Papers.arxiv_2508_14436.fixedPoint_of_lpFractalOp_fixedPoint`,
  `Papers.arxiv_2508_14436.one_le_opNorm_lpFractalOp_of_fixedPoint`,
  `Papers.arxiv_2508_14436.not_isCompactOperator_lpFractalOp`,
  `Papers.arxiv_2508_14436.isFredholm_and_index_eq_zero_lpFractalOp`,
  `Papers.arxiv_2508_14436.lpFractalOp_properties`.

## Source correspondence

- Existence and uniqueness of Lebesgue $\alpha$-fractal functions $f^\alpha_{N,b} \in
  \mathcal{L}_q(SG, \nu_p)$ (`main2.tex`, Section 3.4,
  lines 728–770, `arXiv:2508.14436v2`): `sgLpContractionSum`, `sgLpContractionFactor`,
  `sgLpRBApply`, `sgLpRBOp`, `contractingWith_sgLpRBOp`, `existsUnique_lpAlphaFractalLp`,
  `lpAlphaFractalLp`, `lpAlphaFractal`, `lpAlphaFractal_sgVertexSet`,
  `lpAlphaFractal_eq_on_sgCell_sdiff_sgVertexSet`, `lpAlphaFractal_eq_on_sgCell_ae`.
- Fractal operator $\mathcal{F}^\alpha_{N,T} : \mathcal{L}_q(SG, \nu_p) \to
  \mathcal{L}_q(SG, \nu_p)$ and its eight properties (`main2.tex`,
  Section 3.4, lines 772–835, `arXiv:2508.14436v2`): `sgLInfNorm`, `lpFractalOp`,
  `lpFractalOp_sub_norm_le`, `opNorm_lpFractalOp_le`, `antilipschitz_and_injective_lpFractalOp`,
  `lpFractalOpEquiv`, `le_opNorm_lpFractalOpEquiv_symm`, `opNorm_lpFractalOpEquiv_symm_le`,
  `lpFractalOp_fixedPoint_of_fixedPoint`, `fixedPoint_of_lpFractalOp_fixedPoint`,
  `one_le_opNorm_lpFractalOp_of_fixedPoint`, `not_isCompactOperator_lpFractalOp`,
  `isFredholm_and_index_eq_zero_lpFractalOp`, `lpFractalOp_properties`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_14436

open ContinuousLinearMap Dynamics MeasureTheory Set
open scoped ENNReal NNReal

/-- Borel measurable space on $\mathbb{R}^2$. -/
local instance instMeasurableSpaceEuclideanTwoLp : MeasurableSpace (EuclideanSpace ℝ (Fin 2)) :=
  borel (EuclideanSpace ℝ (Fin 2))

local instance instBorelSpaceEuclideanTwoLp : BorelSpace (EuclideanSpace ℝ (Fin 2)) := ⟨rfl⟩

section ScalingNorms

/-- Essential supremum scaling norm
$\|\alpha\|_{\mathcal{L}_\infty(SG)} := \max_{w \in (\mathrm{Fin}\,3)^N}
\|\alpha_w\|_{\mathcal{L}_\infty(SG, \nu_p)}$ of a family of measurable scaling functions on
$SG$. -/
noncomputable def sgLInfNorm (p : SGProbVec) {N : ℕ}
    (α : (Fin N → Fin 3) → (sierpinskiGasket → ℝ)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun w ↦ (eLpNorm (α w) ⊤ (sgSelfSimilarMeasure p)).toReal)

lemma sgLInfNorm_def (p : SGProbVec) {N : ℕ}
    (α : (Fin N → Fin 3) → (sierpinskiGasket → ℝ)) :
    sgLInfNorm p α = Finset.univ.sup' Finset.univ_nonempty
      (fun w ↦ (eLpNorm (α w) ⊤ (sgSelfSimilarMeasure p)).toReal) :=
  rfl

/-- Each component essential supremum norm $\|\alpha_w\|_{\mathcal{L}_\infty(SG, \nu_p)}$ is
bounded above by `sgLInfNorm p α`. -/
theorem eLpNorm_toReal_le_sgLInfNorm (p : SGProbVec) {N : ℕ}
    (α : (Fin N → Fin 3) → (sierpinskiGasket → ℝ)) (w : Fin N → Fin 3) :
    (eLpNorm (α w) ⊤ (sgSelfSimilarMeasure p)).toReal ≤ sgLInfNorm p α :=
  Finset.le_sup' (fun u ↦ (eLpNorm (α u) ⊤ (sgSelfSimilarMeasure p)).toReal) (Finset.mem_univ w)

/-- Nonnegativity $0 \le \|\alpha\|_{\mathcal{L}_\infty(SG)}$ of `sgLInfNorm`. -/
theorem sgLInfNorm_nonneg (p : SGProbVec) {N : ℕ}
    (α : (Fin N → Fin 3) → (sierpinskiGasket → ℝ)) : 0 ≤ sgLInfNorm p α :=
  ENNReal.toReal_nonneg.trans (eLpNorm_toReal_le_sgLInfNorm p α (fun _ ↦ 0))

/-- Upper-bound characterization of `sgLInfNorm`:
$\|\alpha\|_{\mathcal{L}_\infty(SG)} < C \iff \forall w,\,
\|\alpha_w\|_{\mathcal{L}_\infty(SG, \nu_p)} < C$. -/
@[simp, grind =] theorem sgLInfNorm_lt_iff {p : SGProbVec} {N : ℕ}
    {α : (Fin N → Fin 3) → (sierpinskiGasket → ℝ)} {C : ℝ} :
    sgLInfNorm p α < C ↔
      ∀ w : Fin N → Fin 3, (eLpNorm (α w) ⊤ (sgSelfSimilarMeasure p)).toReal < C := by
  rw [sgLInfNorm_def, Finset.sup'_lt_iff]; simp

@[simp, grind =] lemma sgLInfNorm_zero (p : SGProbVec) (N : ℕ) :
    sgLInfNorm p (0 : (Fin N → Fin 3) → (sierpinskiGasket → ℝ)) = 0 := by
  rw [sgLInfNorm_def]
  exact le_antisymm ((Finset.sup'_le_iff _ _).mpr fun _ _ ↦ by simp)
    ((by simp : (0 : ℝ) ≤
        (eLpNorm ((0 : (Fin N → Fin 3) → (sierpinskiGasket → ℝ)) (fun _ ↦ 0)) ⊤
          (sgSelfSimilarMeasure p)).toReal).trans
      (Finset.le_sup'
        (fun w : Fin N → Fin 3 ↦
          (eLpNorm ((0 : (Fin N → Fin 3) → (sierpinskiGasket → ℝ)) w) ⊤
            (sgSelfSimilarMeasure p)).toReal)
        (Finset.mem_univ (fun _ ↦ 0))))

/-- Weighted $q$-contraction sum $\sum_{w \in (\mathrm{Fin}\,3)^N} p_w
\|\alpha_w\|_{\mathcal{L}_\infty(SG, \nu_p)}^q$. -/
noncomputable def sgLpContractionSum (p : SGProbVec) (q : ℝ≥0∞) {N : ℕ}
    (α : (Fin N → Fin 3) → (sierpinskiGasket → ℝ)) : ℝ :=
  ∑ w : Fin N → Fin 3,
    sgWordWeight p w * (eLpNorm (α w) ⊤ (sgSelfSimilarMeasure p)).toReal ^ q.toReal

lemma sgLpContractionSum_def (p : SGProbVec) (q : ℝ≥0∞) {N : ℕ}
    (α : (Fin N → Fin 3) → (sierpinskiGasket → ℝ)) :
    sgLpContractionSum p q α = ∑ w : Fin N → Fin 3,
      sgWordWeight p w * (eLpNorm (α w) ⊤ (sgSelfSimilarMeasure p)).toReal ^ q.toReal :=
  rfl

/-- Nonnegativity of `sgLpContractionSum`. -/
theorem sgLpContractionSum_nonneg (p : SGProbVec) (q : ℝ≥0∞) {N : ℕ}
    (α : (Fin N → Fin 3) → (sierpinskiGasket → ℝ)) : 0 ≤ sgLpContractionSum p q α :=
  Finset.sum_nonneg fun w _ ↦
    mul_nonneg (sgWordWeight_nonneg p w) (Real.rpow_nonneg ENNReal.toReal_nonneg _)

/-- Comparison $\sum_w p_w \|\alpha_w\|_\infty^q \le \|\alpha\|_\infty^q$ for $1 \le q < \infty$. -/
theorem sgLpContractionSum_le_sgLInfNorm_rpow (p : SGProbVec) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (hq : q ≠ ⊤) {N : ℕ} (α : (Fin N → Fin 3) → (sierpinskiGasket → ℝ)) :
    sgLpContractionSum p q α ≤ (sgLInfNorm p α) ^ q.toReal := by
  have hq_pos : 0 < q.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne' hq
  calc sgLpContractionSum p q α
      ≤ ∑ w : Fin N → Fin 3, sgWordWeight p w * (sgLInfNorm p α) ^ q.toReal := by
        refine Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left ?_ (sgWordWeight_nonneg p w)
        exact Real.rpow_le_rpow ENNReal.toReal_nonneg
          (eLpNorm_toReal_le_sgLInfNorm p α w) hq_pos.le
    _ = (∑ w : Fin N → Fin 3, sgWordWeight p w) * (sgLInfNorm p α) ^ q.toReal :=
        (Finset.sum_mul _ _ _).symm
    _ = (sgLInfNorm p α) ^ q.toReal := by rw [sum_sgWordWeight, one_mul]

/-- If $\|\alpha\|_{\mathcal{L}_\infty(SG)} < 1$ and $1 \le q < \infty$, then
$\sum_{w \in (\mathrm{Fin}\,3)^N} p_w \|\alpha_w\|_{\mathcal{L}_\infty(SG, \nu_p)}^q < 1$. -/
theorem sgLpContractionSum_lt_one_of_sgLInfNorm_lt_one (p : SGProbVec) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (hq : q ≠ ⊤) {N : ℕ} {α : (Fin N → Fin 3) → (sierpinskiGasket → ℝ)}
    (hα : sgLInfNorm p α < 1) : sgLpContractionSum p q α < 1 := by
  have hq_pos : 0 < q.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne' hq
  exact (sgLpContractionSum_le_sgLInfNorm_rpow p q hq α).trans_lt
    (Real.rpow_lt_one (sgLInfNorm_nonneg p α) hα hq_pos)

/-- Contraction factor
$\left(\sum_{w \in (\mathrm{Fin}\,3)^N} p_w \|\alpha_w\|_{\mathcal{L}_\infty(SG, \nu_p)}^q
\right)^{1/q}$ of the Read–Bajraktarević operator on $L^q(SG, \nu_p)$. -/
noncomputable def sgLpContractionFactor (p : SGProbVec) (q : ℝ≥0∞) {N : ℕ}
    (α : (Fin N → Fin 3) → (sierpinskiGasket → ℝ)) : ℝ :=
  (sgLpContractionSum p q α) ^ (1 / q.toReal)

theorem sgLpContractionFactor_nonneg (p : SGProbVec) (q : ℝ≥0∞) {N : ℕ}
    (α : (Fin N → Fin 3) → (sierpinskiGasket → ℝ)) : 0 ≤ sgLpContractionFactor p q α :=
  Real.rpow_nonneg (sgLpContractionSum_nonneg p q α) _

theorem sgLpContractionFactor_lt_one (p : SGProbVec) (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ⊤)
    {N : ℕ} {α : (Fin N → Fin 3) → (sierpinskiGasket → ℝ)}
    (hsum : sgLpContractionSum p q α < 1) : sgLpContractionFactor p q α < 1 := by
  have hq_pos : 0 < q.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne' hq
  exact Real.rpow_lt_one (sgLpContractionSum_nonneg p q α) hsum (one_div_pos.mpr hq_pos)

end ScalingNorms

section CellIntegralsAndRBOp

/-- Local cell inverse map $L_w^{-1} : L_w(SG) \to SG$ on a level-$N$ cell. -/
noncomputable def sgCellInv {N : ℕ} (w : Fin N → Fin 3) {x : sierpinskiGasket}
    (hx : x.1 ∈ sgCell w) : sierpinskiGasket :=
  ⟨sgTupleInvMap w x.1, sgTupleInvMap_mem_sierpinskiGasket hx⟩

@[simp] private lemma sgCellInv_sgSubMap {N : ℕ} (w : Fin N → Fin 3) (y : sierpinskiGasket) :
    sgCellInv w (⟨y.1, y.2, rfl⟩ : (sgSubMap w y).1 ∈ sgCell w) = y := by
  ext1; simp [sgCellInv]

private lemma sgSubMap_sgCellInv {N : ℕ} (w : Fin N → Fin 3) {x : sierpinskiGasket}
    (hx : x.1 ∈ sgCell w) : sgSubMap w (sgCellInv w hx) = x := by
  ext1; exact sgTupleMap_sgTupleInvMap w x.1

private lemma measurableSet_sgCellSet {N : ℕ} (w : Fin N → Fin 3) :
    MeasurableSet {x : sierpinskiGasket | x.1 ∈ sgCell w} :=
  ((isCompact_sgCell w).isClosed.preimage continuous_subtype_val).measurableSet

private lemma measurableSet_sgVertexSetSet (N : ℕ) :
    MeasurableSet {x : sierpinskiGasket | x.1 ∈ sgVertexSet N} :=
  ((finite_sgVertexSet N).isClosed.preimage continuous_subtype_val).measurableSet

private def sgCellInterior (N : ℕ) (w : Fin N → Fin 3) : Set sierpinskiGasket :=
  {x : sierpinskiGasket | x.1 ∈ sgCell w} \ {x : sierpinskiGasket | x.1 ∈ sgVertexSet N}

private lemma measurableSet_sgCellInterior (N : ℕ) (w : Fin N → Fin 3) :
    MeasurableSet (sgCellInterior N w) :=
  (measurableSet_sgCellSet w).diff (measurableSet_sgVertexSetSet N)

private lemma pairwise_disjoint_sgCellInterior (N : ℕ) :
    Pairwise fun w₁ w₂ : Fin N → Fin 3 ↦ Disjoint (sgCellInterior N w₁) (sgCellInterior N w₂) := by
  intro w₁ w₂ hne
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  apply hx₁.2
  rw [Set.mem_ofPred_eq, sgVertexSet_eq_iUnion_sgTupleMap]
  have hinter : x.1 ∈ sgCell w₁ ∩ sgCell w₂ := ⟨hx₁.1, hx₂.1⟩
  rw [sgCell_inter_sgCell_eq_of_ne hne] at hinter
  exact Set.mem_iUnion.mpr ⟨w₁, hinter.1⟩

/-- Pullback branch supported on $L_w(SG)$ sending $x \in L_w(SG)$ to
$a(L_w^{-1}(x)) g(L_w^{-1}(x))$ and $0$ outside $L_w(SG)$. -/
noncomputable def sgCellPullback {N : ℕ} (w : Fin N → Fin 3)
    (a g : sierpinskiGasket → ℝ) (x : sierpinskiGasket) : ℝ := by
  classical
  exact if hx : x.1 ∈ sgCell w then a (sgCellInv w hx) * g (sgCellInv w hx) else 0

private lemma sgCellPullback_of_mem {N : ℕ} (w : Fin N → Fin 3) (a g : sierpinskiGasket → ℝ)
    {x : sierpinskiGasket} (hx : x.1 ∈ sgCell w) :
    sgCellPullback w a g x = a (sgCellInv w hx) * g (sgCellInv w hx) := by
  classical simp [sgCellPullback, hx]

private lemma sgCellPullback_of_notMem {N : ℕ} (w : Fin N → Fin 3) (a g : sierpinskiGasket → ℝ)
    {x : sierpinskiGasket} (hx : x.1 ∉ sgCell w) : sgCellPullback w a g x = 0 := by
  classical simp [sgCellPullback, hx]

private lemma sgCellPullback_sgSubMap {N : ℕ} (w : Fin N → Fin 3) (a g : sierpinskiGasket → ℝ)
    (y : sierpinskiGasket) : sgCellPullback w a g (sgSubMap w y) = a y * g y := by
  have hy : (sgSubMap w y).1 ∈ sgCell w := ⟨y.1, y.2, rfl⟩
  rw [sgCellPullback_of_mem w a g hy, sgCellInv_sgSubMap]

private lemma measurable_sgCellInv {N : ℕ} (w : Fin N → Fin 3) :
    Measurable (fun z : {x : sierpinskiGasket | x.1 ∈ sgCell w} ↦ sgCellInv w z.2) :=
  (((continuous_sgTupleInvMap w).comp
    (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).measurable

private lemma measurable_sgCellPullback {N : ℕ} (w : Fin N → Fin 3) {a g : sierpinskiGasket → ℝ}
    (ha : Measurable a) (hg : Measurable g) : Measurable (sgCellPullback w a g) := by
  classical
  let C : Set sierpinskiGasket := {x : sierpinskiGasket | x.1 ∈ sgCell w}
  have hC : MeasurableSet C := measurableSet_sgCellSet w
  have heq : sgCellPullback w a g =
      Function.extend (Subtype.val : C → sierpinskiGasket)
        (fun z : C ↦ a (sgCellInv w z.2) * g (sgCellInv w z.2)) (fun _ ↦ 0) := by
    ext x
    by_cases hx : x.1 ∈ sgCell w
    · rw [sgCellPullback_of_mem w a g hx]
      exact (Subtype.val_injective.extend_apply
        (fun z : C ↦ a (sgCellInv w z.2) * g (sgCellInv w z.2))
        (fun _ ↦ 0) (⟨x, hx⟩ : C)).symm
    · have hnmem : x ∉ Set.range (Subtype.val : C → sierpinskiGasket) := by
        rintro ⟨z, rfl⟩; exact hx z.2
      rw [sgCellPullback_of_notMem w a g hx, Function.extend_apply' _ _ _ hnmem]
  rw [heq]
  exact (MeasurableEmbedding.subtype_coe hC).measurable_extend
    ((ha.comp (measurable_sgCellInv w)).mul (hg.comp (measurable_sgCellInv w))) measurable_const

private lemma sgCellPullback_ae_eq (p : SGProbVec) {N : ℕ} (w : Fin N → Fin 3)
    {a₁ a₂ g₁ g₂ : sierpinskiGasket → ℝ}
    (ha : a₁ =ᵐ[sgSelfSimilarMeasure p] a₂) (hg : g₁ =ᵐ[sgSelfSimilarMeasure p] g₂) :
    sgCellPullback w a₁ g₁ =ᵐ[sgSelfSimilarMeasure p] sgCellPullback w a₂ g₂ := by
  let μ := sgSelfSimilarMeasure p
  let C : Set sierpinskiGasket := {x : sierpinskiGasket | x.1 ∈ sgCell w}
  have hC : MeasurableSet C := measurableSet_sgCellSet w
  let B : Set sierpinskiGasket := {y | a₁ y ≠ a₂ y} ∪ {y | g₁ y ≠ g₂ y}
  have hB_null : μ B = 0 := measure_union_null (ae_iff.mp ha) (ae_iff.mp hg)
  let B₀ : Set sierpinskiGasket := toMeasurable μ B
  have hB₀_meas : MeasurableSet B₀ := measurableSet_toMeasurable μ B
  have hB₀_null : μ B₀ = 0 := (measure_toMeasurable B).trans hB_null
  let E : Set sierpinskiGasket := Subtype.val '' ((fun z : C ↦ sgCellInv w z.2) ⁻¹' B₀)
  have hE_meas : MeasurableSet E :=
    (MeasurableEmbedding.subtype_coe hC).measurableSet_image.mpr
      ((measurable_sgCellInv w) hB₀_meas)
  have hE_sub : E ⊆ C := Subtype.coe_image_subset C _
  have hsub : {x : sierpinskiGasket | sgCellPullback w a₁ g₁ x ≠ sgCellPullback w a₂ g₂ x} ⊆ E := by
    intro x hx
    by_cases hxw : x.1 ∈ sgCell w
    · rw [Set.mem_ofPred_eq, sgCellPullback_of_mem w a₁ g₁ hxw,
        sgCellPullback_of_mem w a₂ g₂ hxw] at hx
      refine ⟨⟨x, hxw⟩, ?_, rfl⟩
      rw [Set.mem_preimage]
      apply subset_toMeasurable μ B
      by_contra hnotB
      simp only [B, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnotB
      exact hx (by rw [hnotB.1, hnotB.2])
    · exfalso
      rw [Set.mem_ofPred_eq, sgCellPullback_of_notMem w a₁ g₁ hxw,
        sgCellPullback_of_notMem w a₂ g₂ hxw] at hx
      exact hx rfl
  have hpre : sgSubMap w ⁻¹' E = B₀ := by
    ext y
    simp only [Set.mem_preimage, E, Set.mem_image, Subtype.exists]
    constructor
    · rintro ⟨x, hx_sg, hyC, hyB, hxeq⟩
      have hinv_eq : sgCellInv w hyC = y := by
        apply Subtype.ext
        apply sgTupleMap_injective w
        exact congr_arg Subtype.val ((sgSubMap_sgCellInv w hyC).trans hxeq)
      rwa [hinv_eq] at hyB
    · intro hyB
      refine ⟨(sgSubMap w y).1, (sgSubMap w y).2, ⟨y.1, y.2, rfl⟩, ?_, rfl⟩
      rwa [sgCellInv_sgSubMap]
  have hE_null : μ E = 0 := by
    have hrest : μ E = (μ.restrict C) E := by
      rw [Measure.restrict_apply hE_meas, Set.inter_eq_left.mpr hE_sub]
    rw [hrest, restrict_sgCellSet_sgSelfSimilarMeasure p w, smul_apply, smul_eq_mul,
      Measure.map_apply (sgSubMap w).continuous.measurable hE_meas, hpre, hB₀_null, mul_zero]
  exact measure_mono_null hsub hE_null

private lemma aestronglyMeasurable_sgCellPullback (p : SGProbVec) {N : ℕ} (w : Fin N → Fin 3)
    {a g : sierpinskiGasket → ℝ}
    (ha : AEStronglyMeasurable a (sgSelfSimilarMeasure p))
    (hg : AEStronglyMeasurable g (sgSelfSimilarMeasure p)) :
    AEStronglyMeasurable (sgCellPullback w a g) (sgSelfSimilarMeasure p) := by
  have hm : Measurable (sgCellPullback w (ha.mk a) (hg.mk g)) :=
    measurable_sgCellPullback w ha.measurable_mk hg.measurable_mk
  exact hm.aestronglyMeasurable.congr
    (sgCellPullback_ae_eq p w ha.ae_eq_mk.symm hg.ae_eq_mk.symm)

private lemma lintegral_rpow_sgCellPullback_le (p : SGProbVec) {N : ℕ} (w : Fin N → Fin 3)
    {a g : sierpinskiGasket → ℝ}
    (ha : AEStronglyMeasurable a (sgSelfSimilarMeasure p))
    (hg : AEStronglyMeasurable g (sgSelfSimilarMeasure p))
    {M r : ℝ} (hM : 0 ≤ M) (hr : 0 < r)
    (haM : ∀ᵐ y ∂sgSelfSimilarMeasure p, |a y| ≤ M) :
    ∫⁻ x, ‖sgCellPullback w a g x‖ₑ ^ r ∂sgSelfSimilarMeasure p ≤
      ENNReal.ofReal (sgWordWeight p w * M ^ r) *
        ∫⁻ y, ‖g y‖ₑ ^ r ∂sgSelfSimilarMeasure p := by
  let μ := sgSelfSimilarMeasure p
  let C : Set sierpinskiGasket := {x : sierpinskiGasket | x.1 ∈ sgCell w}
  have hC : MeasurableSet C := measurableSet_sgCellSet w
  let pb₀ : sierpinskiGasket → ℝ := sgCellPullback w (ha.mk a) (hg.mk g)
  have hpb₀_meas : Measurable pb₀ :=
    measurable_sgCellPullback w ha.measurable_mk hg.measurable_mk
  have hpb_ae : sgCellPullback w a g =ᵐ[μ] pb₀ :=
    sgCellPullback_ae_eq p w ha.ae_eq_mk hg.ae_eq_mk
  have hsupp : C.indicator (fun x ↦ ‖pb₀ x‖ₑ ^ r) = fun x ↦ ‖pb₀ x‖ₑ ^ r := by
    ext x
    by_cases hx : x ∈ C
    · simp [hx]
    · simp [hx, pb₀, sgCellPullback_of_notMem w _ _ hx, ENNReal.zero_rpow_of_pos hr]
  calc ∫⁻ x, ‖sgCellPullback w a g x‖ₑ ^ r ∂μ
      = ∫⁻ x, ‖pb₀ x‖ₑ ^ r ∂μ :=
        lintegral_congr_ae (hpb_ae.mono fun x hx ↦ by simp [hx])
    _ = ∫⁻ x, C.indicator (fun x ↦ ‖pb₀ x‖ₑ ^ r) x ∂μ := by rw [hsupp]
    _ = ∫⁻ x in C, ‖pb₀ x‖ₑ ^ r ∂μ := lintegral_indicator hC _
    _ = ENNReal.ofReal (sgWordWeight p w) *
          ∫⁻ x, ‖pb₀ x‖ₑ ^ r ∂(μ.map (sgSubMap w)) := by
        rw [restrict_sgCellSet_sgSelfSimilarMeasure p w, lintegral_smul_measure, smul_eq_mul]
    _ = ENNReal.ofReal (sgWordWeight p w) *
          ∫⁻ y, ‖pb₀ (sgSubMap w y)‖ₑ ^ r ∂μ := by
        rw [lintegral_map (hpb₀_meas.eNorm.pow_const r) (sgSubMap w).continuous.measurable]
    _ = ENNReal.ofReal (sgWordWeight p w) * ∫⁻ y, ‖ha.mk a y * hg.mk g y‖ₑ ^ r ∂μ := by
        simp only [pb₀, sgCellPullback_sgSubMap]
    _ = ENNReal.ofReal (sgWordWeight p w) * ∫⁻ y, ‖a y * g y‖ₑ ^ r ∂μ := by
        congr 1
        refine lintegral_congr_ae ?_
        filter_upwards [ha.ae_eq_mk, hg.ae_eq_mk] with y hya hyg
        rw [← hya, ← hyg]
    _ ≤ ENNReal.ofReal (sgWordWeight p w) *
          ∫⁻ y, ENNReal.ofReal (M ^ r) * ‖g y‖ₑ ^ r ∂μ := by
        refine mul_le_mul_of_nonneg_left (lintegral_mono_ae ?_) (by positivity)
        filter_upwards [haM] with y hy
        have h1 : ‖a y * g y‖ₑ ≤ ENNReal.ofReal M * ‖g y‖ₑ := by
          rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
            ← ENNReal.ofReal_mul hM, abs_mul]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hy (abs_nonneg (g y)))
        calc ‖a y * g y‖ₑ ^ r ≤ (ENNReal.ofReal M * ‖g y‖ₑ) ^ r :=
              ENNReal.rpow_le_rpow h1 hr.le
          _ = ENNReal.ofReal M ^ r * ‖g y‖ₑ ^ r := ENNReal.mul_rpow_of_nonneg _ _ hr.le
          _ = ENNReal.ofReal (M ^ r) * ‖g y‖ₑ ^ r := by
              rw [ENNReal.ofReal_rpow_of_nonneg hM hr.le]
    _ = ENNReal.ofReal (sgWordWeight p w * M ^ r) * ∫⁻ y, ‖g y‖ₑ ^ r ∂μ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
          ← ENNReal.ofReal_mul (sgWordWeight_nonneg p w)]

private lemma aestronglyMeasurable_sum_sgCellPullback (p : SGProbVec) {N : ℕ}
    {α : (Fin N → Fin 3) → (sierpinskiGasket → ℝ)}
    (hα : ∀ w, AEStronglyMeasurable (α w) (sgSelfSimilarMeasure p))
    {g : sierpinskiGasket → ℝ} (hg : AEStronglyMeasurable g (sgSelfSimilarMeasure p)) :
    AEStronglyMeasurable (fun x ↦ ∑ w : Fin N → Fin 3, sgCellPullback w (α w) g x)
      (sgSelfSimilarMeasure p) := by
  let S : Finset (Fin N → Fin 3) := Finset.univ
  change AEStronglyMeasurable (fun x ↦ ∑ w ∈ S, sgCellPullback w (α w) g x)
    (sgSelfSimilarMeasure p)
  induction S using Finset.induction_on with
  | empty => exact aestronglyMeasurable_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (aestronglyMeasurable_sgCellPullback p a (hα a) hg).add ih

private lemma eLpNorm_sum_sgCellPullback_le (p : SGProbVec) (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ⊤)
    {N : ℕ} {α : (Fin N → Fin 3) → (sierpinskiGasket → ℝ)}
    (hα : ∀ w, MemLp (α w) ⊤ (sgSelfSimilarMeasure p))
    {g : sierpinskiGasket → ℝ} (hg : MemLp g q (sgSelfSimilarMeasure p))
    {M : (Fin N → Fin 3) → ℝ} (hM₀ : ∀ w, 0 ≤ M w)
    (hM_ge : ∀ w, (eLpNorm (α w) ⊤ (sgSelfSimilarMeasure p)).toReal ≤ M w) :
    eLpNorm (fun x ↦ ∑ w : Fin N → Fin 3, sgCellPullback w (α w) g x) q (sgSelfSimilarMeasure p) ≤
      ENNReal.ofReal ((∑ w : Fin N → Fin 3, sgWordWeight p w * M w ^ q.toReal) ^ (1 / q.toReal)) *
        eLpNorm g q (sgSelfSimilarMeasure p) := by
  let μ := sgSelfSimilarMeasure p
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne'
  have hr : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
  have hae_int : ∀ w : Fin N → Fin 3,
      sgCellPullback w (α w) g =ᵐ[μ] (sgCellInterior N w).indicator (sgCellPullback w (α w) g) := by
    intro w
    have hsub_null : {x : sierpinskiGasket |
        sgCellPullback w (α w) g x ≠ (sgCellInterior N w).indicator (sgCellPullback w (α w) g) x} ⊆
        {x : sierpinskiGasket | x.1 ∈ sgVertexSet N} := by
      intro x hx
      by_cases hxw : x.1 ∈ sgCell w
      · by_contra hxv
        have hmem : x ∈ sgCellInterior N w := ⟨hxw, hxv⟩
        simp [Set.indicator_of_mem hmem] at hx
      · have hnot : x ∉ sgCellInterior N w := fun h ↦ hxw h.1
        simp [Set.indicator_of_notMem hnot, sgCellPullback_of_notMem w (α w) g hxw] at hx
    exact measure_mono_null hsub_null (sgSelfSimilarMeasure_sgVertexSet p N)
  have hsum_ae : (fun x ↦ ∑ w : Fin N → Fin 3, sgCellPullback w (α w) g x) =ᵐ[μ]
      (fun x ↦ ∑ w : Fin N → Fin 3,
        (sgCellInterior N w).indicator (sgCellPullback w (α w) g) x) := by
    filter_upwards [ae_all_iff.mpr hae_int] with x hx
    exact Finset.sum_congr rfl fun w _ ↦ hx w
  have hpt_rpow : ∀ x : sierpinskiGasket,
      ‖∑ w : Fin N → Fin 3,
          (sgCellInterior N w).indicator (sgCellPullback w (α w) g) x‖ₑ ^ q.toReal =
        ∑ w : Fin N → Fin 3,
          ‖(sgCellInterior N w).indicator (sgCellPullback w (α w) g) x‖ₑ ^ q.toReal := by
    intro x
    by_cases hex : ∃ w₀ : Fin N → Fin 3, x ∈ sgCellInterior N w₀
    · rcases hex with ⟨w₀, hw₀⟩
      have hother : ∀ w ∈ (Finset.univ : Finset (Fin N → Fin 3)), w ≠ w₀ →
          (sgCellInterior N w).indicator (sgCellPullback w (α w) g) x = 0 := by
        intro w _ hne
        exact Set.indicator_of_notMem
          (Set.disjoint_left.mp (pairwise_disjoint_sgCellInterior N hne.symm) hw₀) _
      rw [Finset.sum_eq_single w₀ hother (fun h ↦ (h (Finset.mem_univ w₀)).elim),
        Finset.sum_eq_single w₀
          (fun w _ hne ↦ by simp [hother w (Finset.mem_univ w) hne, ENNReal.zero_rpow_of_pos hr])
          (fun h ↦ (h (Finset.mem_univ w₀)).elim)]
    · push Not at hex
      have hall0 : ∀ w : Fin N → Fin 3,
          (sgCellInterior N w).indicator (sgCellPullback w (α w) g) x = 0 :=
        fun w ↦ Set.indicator_of_notMem (hex w) _
      simp [hall0, ENNReal.zero_rpow_of_pos hr]
  have hmeas_ind : ∀ w : Fin N → Fin 3,
      AEStronglyMeasurable ((sgCellInterior N w).indicator (sgCellPullback w (α w) g)) μ :=
    fun w ↦ (aestronglyMeasurable_sgCellPullback p w (hα w).aestronglyMeasurable
      hg.aestronglyMeasurable).indicator (measurableSet_sgCellInterior N w)
  have hsum_meas : AEStronglyMeasurable
      (fun x ↦ ∑ w : Fin N → Fin 3, sgCellPullback w (α w) g x) μ :=
    aestronglyMeasurable_sum_sgCellPullback p (fun w ↦ (hα w).aestronglyMeasurable)
      hg.aestronglyMeasurable
  have haM : ∀ w : Fin N → Fin 3, ∀ᵐ y ∂μ, |α w y| ≤ M w := by
    intro w
    filter_upwards [ae_le_eLpNormEssSup (f := α w) (μ := μ)] with y hy
    have hy' : ‖α w y‖ₑ ≤ eLpNorm (α w) ⊤ μ :=
      (eLpNorm_exponent_top (hα w).aestronglyMeasurable) ▸ hy
    have hfin : eLpNorm (α w) ⊤ μ ≠ ⊤ := (hα w).eLpNorm_ne_top
    have hy_real : |α w y| ≤ (eLpNorm (α w) ⊤ μ).toReal := by
      rw [Real.eNorm_eq_ofReal_abs] at hy'
      exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp hy'
    exact hy_real.trans (hM_ge w)
  let S_const : ℝ := ∑ w : Fin N → Fin 3, sgWordWeight p w * M w ^ q.toReal
  have hS_nonneg : 0 ≤ S_const :=
    Finset.sum_nonneg fun w _ ↦ mul_nonneg (sgWordWeight_nonneg p w) (Real.rpow_nonneg (hM₀ w) _)
  have hlint_sum : ∫⁻ x, ∑ w : Fin N → Fin 3,
      ‖(sgCellInterior N w).indicator (sgCellPullback w (α w) g) x‖ₑ ^ q.toReal ∂μ =
      ∑ w : Fin N → Fin 3,
        ∫⁻ x, ‖(sgCellInterior N w).indicator (sgCellPullback w (α w) g) x‖ₑ ^ q.toReal ∂μ := by
    let S : Finset (Fin N → Fin 3) := Finset.univ
    change ∫⁻ x, ∑ w ∈ S,
        ‖(sgCellInterior N w).indicator (sgCellPullback w (α w) g) x‖ₑ ^ q.toReal ∂μ =
      ∑ w ∈ S,
        ∫⁻ x, ‖(sgCellInterior N w).indicator (sgCellPullback w (α w) g) x‖ₑ ^ q.toReal ∂μ
    induction S using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [lintegral_add_left' ((hmeas_ind a).eNorm.pow_const q.toReal), ih]
  have hlint_le : ∫⁻ x, ‖∑ w : Fin N → Fin 3, sgCellPullback w (α w) g x‖ₑ ^ q.toReal ∂μ ≤
      ENNReal.ofReal S_const * ∫⁻ y, ‖g y‖ₑ ^ q.toReal ∂μ := by
    calc ∫⁻ x, ‖∑ w : Fin N → Fin 3, sgCellPullback w (α w) g x‖ₑ ^ q.toReal ∂μ
        = ∫⁻ x, ‖∑ w : Fin N → Fin 3,
            (sgCellInterior N w).indicator (sgCellPullback w (α w) g) x‖ₑ ^ q.toReal ∂μ :=
          lintegral_congr_ae (hsum_ae.mono fun x hx ↦ by simp [hx])
      _ = ∫⁻ x, ∑ w : Fin N → Fin 3,
            ‖(sgCellInterior N w).indicator (sgCellPullback w (α w) g) x‖ₑ ^ q.toReal ∂μ :=
          lintegral_congr hpt_rpow
      _ = ∑ w : Fin N → Fin 3,
            ∫⁻ x, ‖(sgCellInterior N w).indicator (sgCellPullback w (α w) g) x‖ₑ ^ q.toReal ∂μ :=
          hlint_sum
      _ = ∑ w : Fin N → Fin 3, ∫⁻ x, ‖sgCellPullback w (α w) g x‖ₑ ^ q.toReal ∂μ :=
          Finset.sum_congr rfl fun w _ ↦
            lintegral_congr_ae ((hae_int w).symm.mono fun x hx ↦ by simp [hx])
      _ ≤ ∑ w : Fin N → Fin 3,
            ENNReal.ofReal (sgWordWeight p w * M w ^ q.toReal) * ∫⁻ y, ‖g y‖ₑ ^ q.toReal ∂μ :=
          Finset.sum_le_sum fun w _ ↦
            lintegral_rpow_sgCellPullback_le p w (hα w).aestronglyMeasurable
              hg.aestronglyMeasurable (hM₀ w) hr (haM w)
      _ = (∑ w : Fin N → Fin 3, ENNReal.ofReal (sgWordWeight p w * M w ^ q.toReal)) *
            ∫⁻ y, ‖g y‖ₑ ^ q.toReal ∂μ := (Finset.sum_mul _ _ _).symm
      _ = ENNReal.ofReal S_const * ∫⁻ y, ‖g y‖ₑ ^ q.toReal ∂μ := by
          rw [← ENNReal.ofReal_sum_of_nonneg fun w _ ↦
            mul_nonneg (sgWordWeight_nonneg p w) (Real.rpow_nonneg (hM₀ w) _)]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq hsum_meas,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq hg.aestronglyMeasurable]
  calc (∫⁻ x, ‖∑ w : Fin N → Fin 3, sgCellPullback w (α w) g x‖ₑ ^ q.toReal ∂μ) ^ (1 / q.toReal)
      ≤ (ENNReal.ofReal S_const * ∫⁻ y, ‖g y‖ₑ ^ q.toReal ∂μ) ^ (1 / q.toReal) :=
        ENNReal.rpow_le_rpow hlint_le (one_div_nonneg.mpr hr.le)
    _ = ENNReal.ofReal S_const ^ (1 / q.toReal) *
          (∫⁻ y, ‖g y‖ₑ ^ q.toReal ∂μ) ^ (1 / q.toReal) :=
        ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr.le)
    _ = ENNReal.ofReal (S_const ^ (1 / q.toReal)) *
          (∫⁻ y, ‖g y‖ₑ ^ q.toReal ∂μ) ^ (1 / q.toReal) := by
        rw [ENNReal.ofReal_rpow_of_nonneg hS_nonneg (one_div_nonneg.mpr hr.le)]

/-- Pointwise Read–Bajraktarević operator on functions `u : sierpinskiGasket → ℝ` with base
function `f`, auxiliary function `b`, and scaling family `α`:
on cell interiors $L_w(SG) \setminus V_N$,
$(\mathcal{T} u)(x) = f(x) + \alpha_w(L_w^{-1}(x))(u(L_w^{-1}(x)) - b(L_w^{-1}(x)))$, while on
the finite vertex set $V_N$, $(\mathcal{T} u)(v) = f(v)$. -/
noncomputable def sgLpRBApply {N : ℕ} (α : (Fin N → Fin 3) → (sierpinskiGasket → ℝ))
    (f b u : sierpinskiGasket → ℝ) (x : sierpinskiGasket) : ℝ := by
  classical
  exact if hv : x.1 ∈ sgVertexSet N then f x
    else f x + ∑ w : Fin N → Fin 3, sgCellPullback w (α w) (u - b) x

/-- Interpolation on $V_N$: `sgLpRBApply α f b u v = f v` for every vertex $v \in V_N$. -/
theorem sgLpRBApply_sgVertexSet {N : ℕ} (α : (Fin N → Fin 3) → (sierpinskiGasket → ℝ))
    (f b u : sierpinskiGasket → ℝ) (v : sgVertexSet N) :
    sgLpRBApply α f b u ⟨v.1, sgVertexSet_subset_sierpinskiGasket N v.2⟩ =
      f ⟨v.1, sgVertexSet_subset_sierpinskiGasket N v.2⟩ := by
  classical simp [sgLpRBApply, v.2]

/-- Self-referential equation on cell interiors $L_w(SG) \setminus V_N$. -/
theorem sgLpRBApply_eq_on_sgCell_sdiff_sgVertexSet {N : ℕ}
    (α : (Fin N → Fin 3) → (sierpinskiGasket → ℝ)) (f b u : sierpinskiGasket → ℝ)
    (w : Fin N → Fin 3) {x : sierpinskiGasket} (hx : x.1 ∈ sgCell w)
    (hxv : x.1 ∉ sgVertexSet N) :
    sgLpRBApply α f b u x =
      f x + α w ⟨sgTupleInvMap w x.1, sgTupleInvMap_mem_sierpinskiGasket hx⟩ *
        (u ⟨sgTupleInvMap w x.1, sgTupleInvMap_mem_sierpinskiGasket hx⟩ -
          b ⟨sgTupleInvMap w x.1, sgTupleInvMap_mem_sierpinskiGasket hx⟩) := by
  classical
  have hmem : x ∈ sgCellInterior N w := ⟨hx, hxv⟩
  simp only [sgLpRBApply, hxv, ↓reduceDIte]
  congr 1
  rw [Finset.sum_eq_single w]
  · exact sgCellPullback_of_mem w (α w) (u - b) hx
  · intro σ _ hσw
    have hnot : x ∉ sgCellInterior N σ :=
      Set.disjoint_left.mp (pairwise_disjoint_sgCellInterior N hσw.symm) hmem
    have hnot_cell : x.1 ∉ sgCell σ := fun hc ↦ hnot ⟨hc, hxv⟩
    exact sgCellPullback_of_notMem σ (α σ) (u - b) hnot_cell
  · intro hw; exact (hw (Finset.mem_univ w)).elim

/-- Everywhere self-referential equation on $L_w(SG)$ (including vertices) whenever $b$ and $u$
agree with $f$ on the boundary vertices $V_0$. -/
theorem sgLpRBApply_eq_on_sgCell {N : ℕ}
    (α : (Fin N → Fin 3) → (sierpinskiGasket → ℝ)) (f b u : sierpinskiGasket → ℝ)
    (hb : ∀ i : Fin 3, b (sgVertexPt i) = f (sgVertexPt i))
    (hu : ∀ i : Fin 3, u (sgVertexPt i) = f (sgVertexPt i))
    (w : Fin N → Fin 3) {x : sierpinskiGasket} (hx : x.1 ∈ sgCell w) :
    sgLpRBApply α f b u x =
      f x + α w ⟨sgTupleInvMap w x.1, sgTupleInvMap_mem_sierpinskiGasket hx⟩ *
        (u ⟨sgTupleInvMap w x.1, sgTupleInvMap_mem_sierpinskiGasket hx⟩ -
          b ⟨sgTupleInvMap w x.1, sgTupleInvMap_mem_sierpinskiGasket hx⟩) := by
  by_cases hxv : x.1 ∈ sgVertexSet N
  · classical
    simp only [sgLpRBApply, hxv, ↓reduceDIte]
    obtain ⟨y, hy, hyx⟩ := hx
    rw [sgVertexSet_eq_iUnion_sgTupleMap] at hxv
    rcases Set.mem_iUnion.mp hxv with ⟨τ, ⟨_, ⟨i, rfl⟩, hτx⟩⟩
    have hbdry : y ∈ sgBoundarySet := by
      by_cases hτw : τ = w
      · subst hτw
        exact ⟨i, sgTupleMap_injective τ (hτx.trans hyx.symm)⟩
      · have hinter : x.1 ∈ sgCell τ ∩ sgCell w :=
          ⟨⟨sgVertex i, sgVertex_mem_sierpinskiGasket i, hτx⟩, ⟨y, hy, hyx⟩⟩
        rw [sgCell_inter_sgCell_eq_of_ne hτw] at hinter
        rcases hinter.2 with ⟨_, ⟨j, rfl⟩, hj_eq⟩
        exact ⟨j, sgTupleMap_injective w (hj_eq.trans hyx.symm)⟩
    rcases hbdry with ⟨j, hjy⟩
    have hinv_eq :
        (⟨sgTupleInvMap w x.1, sgTupleInvMap_mem_sierpinskiGasket ⟨y, hy, hyx⟩⟩ :
          sierpinskiGasket) = sgVertexPt j := by
      ext1; dsimp only [coe_sgVertexPt]; rw [← hyx, ← hjy]
      exact sgTupleInvMap_sgTupleMap w (sgVertex j)
    rw [hinv_eq, hu j, hb j]; ring
  · exact sgLpRBApply_eq_on_sgCell_sdiff_sgVertexSet α f b u w hx hxv

private lemma sgLpRBApply_ae_eq_add_sum (p : SGProbVec) {N : ℕ}
    (α : (Fin N → Fin 3) → (sierpinskiGasket → ℝ)) (f b u : sierpinskiGasket → ℝ) :
    sgLpRBApply α f b u =ᵐ[sgSelfSimilarMeasure p]
      fun x ↦ f x + ∑ w : Fin N → Fin 3, sgCellPullback w (α w) (u - b) x := by
  classical
  have hsub : {x : sierpinskiGasket |
      sgLpRBApply α f b u x ≠ f x + ∑ w : Fin N → Fin 3, sgCellPullback w (α w) (u - b) x} ⊆
      {x : sierpinskiGasket | x.1 ∈ sgVertexSet N} := by
    intro x hx
    by_contra hxv
    have hxv' : x.1 ∉ sgVertexSet N := hxv
    simp only [Set.mem_ofPred_eq, sgLpRBApply, hxv', ↓reduceDIte, ne_eq, not_true_eq_false] at hx
  exact measure_mono_null hsub (sgSelfSimilarMeasure_sgVertexSet p N)

private lemma sgLpRBApply_sub_ae_eq (p : SGProbVec) {N : ℕ}
    (α : (Fin N → Fin 3) → (sierpinskiGasket → ℝ)) (f b u₁ u₂ : sierpinskiGasket → ℝ) :
    (fun x ↦ sgLpRBApply α f b u₁ x - sgLpRBApply α f b u₂ x) =ᵐ[sgSelfSimilarMeasure p]
      fun x ↦ ∑ w : Fin N → Fin 3, sgCellPullback w (α w) (u₁ - u₂) x := by
  filter_upwards [sgLpRBApply_ae_eq_add_sum p α f b u₁,
    sgLpRBApply_ae_eq_add_sum p α f b u₂] with x hx1 hx2
  rw [hx1, hx2, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hxw : x.1 ∈ sgCell w
  · simp only [sgCellPullback_of_mem w (α w) _ hxw, Pi.sub_apply]; ring
  · simp [sgCellPullback_of_notMem w (α w) _ hxw]

private lemma eLpNorm_sgLpRBApply_sub_le (p : SGProbVec) (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ⊤)
    {N : ℕ} {α : (Fin N → Fin 3) → (sierpinskiGasket → ℝ)}
    (hα : ∀ w, MemLp (α w) ⊤ (sgSelfSimilarMeasure p))
    (f b : sierpinskiGasket → ℝ) {u₁ u₂ : sierpinskiGasket → ℝ}
    (hu₁ : MemLp u₁ q (sgSelfSimilarMeasure p)) (hu₂ : MemLp u₂ q (sgSelfSimilarMeasure p)) :
    eLpNorm (fun x ↦ sgLpRBApply α f b u₁ x - sgLpRBApply α f b u₂ x) q
        (sgSelfSimilarMeasure p) ≤
      ENNReal.ofReal (sgLpContractionFactor p q α) *
        eLpNorm (u₁ - u₂) q (sgSelfSimilarMeasure p) := by
  rw [eLpNorm_congr_ae (sgLpRBApply_sub_ae_eq p α f b u₁ u₂)]
  exact eLpNorm_sum_sgCellPullback_le p q hq hα (hu₁.sub hu₂)
    (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ le_rfl)

private lemma eLpNorm_sgLpRBApply_sub_le_sgLInfNorm (p : SGProbVec) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (hq : q ≠ ⊤) {N : ℕ} {α : (Fin N → Fin 3) → (sierpinskiGasket → ℝ)}
    (hα : ∀ w, MemLp (α w) ⊤ (sgSelfSimilarMeasure p))
    (f b : sierpinskiGasket → ℝ) {u₁ u₂ : sierpinskiGasket → ℝ}
    (hu₁ : MemLp u₁ q (sgSelfSimilarMeasure p)) (hu₂ : MemLp u₂ q (sgSelfSimilarMeasure p)) :
    eLpNorm (fun x ↦ sgLpRBApply α f b u₁ x - sgLpRBApply α f b u₂ x) q
        (sgSelfSimilarMeasure p) ≤
      ENNReal.ofReal (sgLInfNorm p α) * eLpNorm (u₁ - u₂) q (sgSelfSimilarMeasure p) := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne'
  have hr : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
  rw [eLpNorm_congr_ae (sgLpRBApply_sub_ae_eq p α f b u₁ u₂)]
  have h1 := eLpNorm_sum_sgCellPullback_le p q hq hα (hu₁.sub hu₂)
    (fun _ ↦ sgLInfNorm_nonneg p α) (fun w ↦ eLpNorm_toReal_le_sgLInfNorm p α w)
  have hsum : (∑ w : Fin N → Fin 3, sgWordWeight p w * (sgLInfNorm p α) ^ q.toReal) ^
      (1 / q.toReal) = sgLInfNorm p α := by
    rw [← Finset.sum_mul, sum_sgWordWeight, one_mul,
      ← Real.rpow_mul (sgLInfNorm_nonneg p α), mul_one_div_cancel hr.ne', Real.rpow_one]
  simpa only [hsum] using h1

/-- Preservation of `MemLp _ q (sgSelfSimilarMeasure p)` under `sgLpRBApply`. -/
theorem memLp_sgLpRBApply (p : SGProbVec) (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ⊤)
    {N : ℕ} {α : (Fin N → Fin 3) → (sierpinskiGasket → ℝ)}
    (hα : ∀ w, MemLp (α w) ⊤ (sgSelfSimilarMeasure p))
    {f b u : sierpinskiGasket → ℝ}
    (hf : MemLp f q (sgSelfSimilarMeasure p)) (hb : MemLp b q (sgSelfSimilarMeasure p))
    (hu : MemLp u q (sgSelfSimilarMeasure p)) :
    MemLp (sgLpRBApply α f b u) q (sgSelfSimilarMeasure p) := by
  let μ := sgSelfSimilarMeasure p
  have hsum_norm : eLpNorm (fun x ↦ ∑ w : Fin N → Fin 3, sgCellPullback w (α w) (u - b) x) q μ ≤
      ENNReal.ofReal (sgLpContractionFactor p q α) * eLpNorm (u - b) q μ :=
    eLpNorm_sum_sgCellPullback_le p q hq hα (hu.sub hb)
      (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ le_rfl)
  have hsum_mem : MemLp (fun x ↦ ∑ w : Fin N → Fin 3, sgCellPullback w (α w) (u - b) x) q μ :=
    hsum_norm.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hu.sub hb).eLpNorm_lt_top)
  exact (hf.add hsum_mem).ae_eq (sgLpRBApply_ae_eq_add_sum p α f b u).symm

/-- Read–Bajraktarević operator on the Banach space $L^q(SG, \nu_p)$ ($1 \le q < \infty$) induced
by base function $f \in L^q(SG, \nu_p)$, auxiliary function $b \in L^q(SG, \nu_p)$, and scaling
functions $\alpha_w \in \mathcal{L}_\infty(SG, \nu_p)$. -/
noncomputable def sgLpRBOp (p : SGProbVec) (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ⊤)
    {N : ℕ} (α : (Fin N → Fin 3) → (sierpinskiGasket → ℝ))
    (hα : ∀ w, MemLp (α w) ⊤ (sgSelfSimilarMeasure p))
    (f b : Lp ℝ q (sgSelfSimilarMeasure p)) :
    Lp ℝ q (sgSelfSimilarMeasure p) → Lp ℝ q (sgSelfSimilarMeasure p) :=
  fun u ↦ (memLp_sgLpRBApply p q hq hα (Lp.memLp f) (Lp.memLp b) (Lp.memLp u)).toLp
    (sgLpRBApply α f b u)

theorem sgLpRBOp_coeFn (p : SGProbVec) (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ⊤)
    {N : ℕ} (α : (Fin N → Fin 3) → (sierpinskiGasket → ℝ))
    (hα : ∀ w, MemLp (α w) ⊤ (sgSelfSimilarMeasure p))
    (f b u : Lp ℝ q (sgSelfSimilarMeasure p)) :
    (sgLpRBOp p q hq α hα f b u : sierpinskiGasket → ℝ) =ᵐ[sgSelfSimilarMeasure p]
      sgLpRBApply α f b u :=
  (memLp_sgLpRBApply p q hq hα (Lp.memLp f) (Lp.memLp b) (Lp.memLp u)).coeFn_toLp

/-- Contraction property of `sgLpRBOp` on $L^q(SG, \nu_p)$ with contraction factor
$K = \left(\sum_{w \in (\mathrm{Fin}\,3)^N} p_w \|\alpha_w\|_{\mathcal{L}_\infty}^q\right)^{1/q}
< 1$. -/
theorem contractingWith_sgLpRBOp (p : SGProbVec) (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ⊤)
    {N : ℕ} (α : (Fin N → Fin 3) → (sierpinskiGasket → ℝ))
    (hα : ∀ w, MemLp (α w) ⊤ (sgSelfSimilarMeasure p))
    (hsum : sgLpContractionSum p q α < 1)
    (f b : Lp ℝ q (sgSelfSimilarMeasure p)) :
    ContractingWith
      (⟨sgLpContractionFactor p q α, sgLpContractionFactor_nonneg p q α⟩ : ℝ≥0)
      (sgLpRBOp p q hq α hα f b) := by
  let K : ℝ≥0 := ⟨sgLpContractionFactor p q α, sgLpContractionFactor_nonneg p q α⟩
  refine ⟨Subtype.mk_lt_mk.mpr (sgLpContractionFactor_lt_one p q hq hsum),
    LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_⟩
  rw [Lp.dist_def, Lp.dist_def,
    eLpNorm_congr_ae ((sgLpRBOp_coeFn p q hq α hα f b u₁).sub
      (sgLpRBOp_coeFn p q hq α hα f b u₂))]
  have h1 := eLpNorm_sgLpRBApply_sub_le p q hq hα f b (Lp.memLp u₁) (Lp.memLp u₂)
  have hK : (K : ℝ≥0∞) = ENNReal.ofReal (sgLpContractionFactor p q α) :=
    (ENNReal.ofReal_coe_nnreal).symm
  rw [← hK] at h1
  have h2 := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.coe_ne_top ((Lp.memLp u₁).sub (Lp.memLp u₂)).eLpNorm_lt_top.ne) h1
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal] at h2
  exact h2

/-- Existence and uniqueness of the $\alpha$-fractal function $f^\alpha_{N,b} \in L^q(SG, \nu_p)$
as the unique fixed point of the Read–Bajraktarević contraction when
$\sum_{w \in (\mathrm{Fin}\,3)^N} p_w \|\alpha_w\|_{\mathcal{L}_\infty}^q < 1$. -/
theorem existsUnique_lpAlphaFractalLp (p : SGProbVec) (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ⊤)
    {N : ℕ} (α : (Fin N → Fin 3) → (sierpinskiGasket → ℝ))
    (hα : ∀ w, MemLp (α w) ⊤ (sgSelfSimilarMeasure p))
    (hsum : sgLpContractionSum p q α < 1)
    (f b : Lp ℝ q (sgSelfSimilarMeasure p)) :
    ∃! g : Lp ℝ q (sgSelfSimilarMeasure p), sgLpRBOp p q hq α hα f b g = g :=
  let hc := contractingWith_sgLpRBOp p q hq α hα hsum f b
  ⟨ContractingWith.fixedPoint (sgLpRBOp p q hq α hα f b) hc,
    ContractingWith.fixedPoint_isFixedPt hc,
    fun _ hg ↦ ContractingWith.fixedPoint_unique hc hg⟩

/-- The unique Lebesgue $\alpha$-fractal function $f^\alpha_{N,b} \in L^q(SG, \nu_p)$. -/
noncomputable def lpAlphaFractalLp (p : SGProbVec) (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ⊤)
    {N : ℕ} (α : (Fin N → Fin 3) → (sierpinskiGasket → ℝ))
    (hα : ∀ w, MemLp (α w) ⊤ (sgSelfSimilarMeasure p))
    (hsum : sgLpContractionSum p q α < 1)
    (f b : Lp ℝ q (sgSelfSimilarMeasure p)) : Lp ℝ q (sgSelfSimilarMeasure p) :=
  ContractingWith.fixedPoint (sgLpRBOp p q hq α hα f b)
    (contractingWith_sgLpRBOp p q hq α hα hsum f b)

theorem lpAlphaFractalLp_fixedPoint (p : SGProbVec) (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ⊤)
    {N : ℕ} (α : (Fin N → Fin 3) → (sierpinskiGasket → ℝ))
    (hα : ∀ w, MemLp (α w) ⊤ (sgSelfSimilarMeasure p))
    (hsum : sgLpContractionSum p q α < 1)
    (f b : Lp ℝ q (sgSelfSimilarMeasure p)) :
    sgLpRBOp p q hq α hα f b (lpAlphaFractalLp p q hq α hα hsum f b) =
      lpAlphaFractalLp p q hq α hα hsum f b :=
  ContractingWith.fixedPoint_isFixedPt (contractingWith_sgLpRBOp p q hq α hα hsum f b)

theorem eq_lpAlphaFractalLp_of_fixedPoint (p : SGProbVec) (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ⊤)
    {N : ℕ} (α : (Fin N → Fin 3) → (sierpinskiGasket → ℝ))
    (hα : ∀ w, MemLp (α w) ⊤ (sgSelfSimilarMeasure p))
    (hsum : sgLpContractionSum p q α < 1)
    {f b g : Lp ℝ q (sgSelfSimilarMeasure p)} (hg : sgLpRBOp p q hq α hα f b g = g) :
    g = lpAlphaFractalLp p q hq α hα hsum f b :=
  (existsUnique_lpAlphaFractalLp p q hq α hα hsum f b).unique hg
    (lpAlphaFractalLp_fixedPoint p q hq α hα hsum f b)

/-- Canonical pointwise representative $f^\alpha_{N,b} : SG \to \mathbb{R}$ obtained by one
application of `sgLpRBApply` to `lpAlphaFractalLp`, agreeing $\nu_p$-a.e. with
`lpAlphaFractalLp`, interpolating $f$ on $V_N$, and satisfying the self-referential equation on
$L_w(SG)$. -/
noncomputable def lpAlphaFractal (p : SGProbVec) (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ⊤)
    {N : ℕ} (α : (Fin N → Fin 3) → (sierpinskiGasket → ℝ))
    (hα : ∀ w, MemLp (α w) ⊤ (sgSelfSimilarMeasure p))
    (hsum : sgLpContractionSum p q α < 1)
    (f b : Lp ℝ q (sgSelfSimilarMeasure p)) (x : sierpinskiGasket) : ℝ :=
  sgLpRBApply α f b (lpAlphaFractalLp p q hq α hα hsum f b) x

theorem lpAlphaFractal_ae_eq_lpAlphaFractalLp (p : SGProbVec) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (hq : q ≠ ⊤) {N : ℕ} (α : (Fin N → Fin 3) → (sierpinskiGasket → ℝ))
    (hα : ∀ w, MemLp (α w) ⊤ (sgSelfSimilarMeasure p))
    (hsum : sgLpContractionSum p q α < 1)
    (f b : Lp ℝ q (sgSelfSimilarMeasure p)) :
    lpAlphaFractal p q hq α hα hsum f b =ᵐ[sgSelfSimilarMeasure p]
      (lpAlphaFractalLp p q hq α hα hsum f b : sierpinskiGasket → ℝ) := by
  have h1 := sgLpRBOp_coeFn p q hq α hα f b (lpAlphaFractalLp p q hq α hα hsum f b)
  rw [lpAlphaFractalLp_fixedPoint] at h1
  exact h1.symm

/-- Vertex interpolation $f^\alpha_{N,b}|_{V_N} = f|_{V_N}$ of the canonical representative. -/
theorem lpAlphaFractal_sgVertexSet (p : SGProbVec) (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ⊤)
    {N : ℕ} (α : (Fin N → Fin 3) → (sierpinskiGasket → ℝ))
    (hα : ∀ w, MemLp (α w) ⊤ (sgSelfSimilarMeasure p))
    (hsum : sgLpContractionSum p q α < 1)
    (f b : Lp ℝ q (sgSelfSimilarMeasure p)) (v : sgVertexSet N) :
    lpAlphaFractal p q hq α hα hsum f b ⟨v.1, sgVertexSet_subset_sierpinskiGasket N v.2⟩ =
      (f : sierpinskiGasket → ℝ) ⟨v.1, sgVertexSet_subset_sierpinskiGasket N v.2⟩ :=
  sgLpRBApply_sgVertexSet α f b _ v

/-- Self-referential equation on cell interiors $L_w(SG) \setminus V_N$ for `lpAlphaFractal`. -/
theorem lpAlphaFractal_eq_on_sgCell_sdiff_sgVertexSet (p : SGProbVec) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (hq : q ≠ ⊤) {N : ℕ} (α : (Fin N → Fin 3) → (sierpinskiGasket → ℝ))
    (hα : ∀ w, MemLp (α w) ⊤ (sgSelfSimilarMeasure p))
    (hsum : sgLpContractionSum p q α < 1)
    (f b : Lp ℝ q (sgSelfSimilarMeasure p)) (w : Fin N → Fin 3)
    {x : sierpinskiGasket} (hx : x.1 ∈ sgCell w) (hxv : x.1 ∉ sgVertexSet N) :
    lpAlphaFractal p q hq α hα hsum f b x =
      (f : sierpinskiGasket → ℝ) x +
        α w ⟨sgTupleInvMap w x.1, sgTupleInvMap_mem_sierpinskiGasket hx⟩ *
          ((lpAlphaFractalLp p q hq α hα hsum f b : sierpinskiGasket → ℝ)
              ⟨sgTupleInvMap w x.1, sgTupleInvMap_mem_sierpinskiGasket hx⟩ -
            (b : sierpinskiGasket → ℝ)
              ⟨sgTupleInvMap w x.1, sgTupleInvMap_mem_sierpinskiGasket hx⟩) :=
  sgLpRBApply_eq_on_sgCell_sdiff_sgVertexSet α f b _ w hx hxv

/-- Almost-everywhere self-referential equation on $L_w(SG)$ for `lpAlphaFractalLp`. -/
theorem lpAlphaFractal_eq_on_sgCell_ae (p : SGProbVec) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (hq : q ≠ ⊤) {N : ℕ} (α : (Fin N → Fin 3) → (sierpinskiGasket → ℝ))
    (hα : ∀ w, MemLp (α w) ⊤ (sgSelfSimilarMeasure p))
    (hsum : sgLpContractionSum p q α < 1)
    (f b : Lp ℝ q (sgSelfSimilarMeasure p)) (w : Fin N → Fin 3) :
    ∀ᵐ x ∂sgSelfSimilarMeasure p, ∀ hx : x.1 ∈ sgCell w,
      (lpAlphaFractalLp p q hq α hα hsum f b : sierpinskiGasket → ℝ) x =
        (f : sierpinskiGasket → ℝ) x +
          α w ⟨sgTupleInvMap w x.1, sgTupleInvMap_mem_sierpinskiGasket hx⟩ *
            ((lpAlphaFractalLp p q hq α hα hsum f b : sierpinskiGasket → ℝ)
                ⟨sgTupleInvMap w x.1, sgTupleInvMap_mem_sierpinskiGasket hx⟩ -
              (b : sierpinskiGasket → ℝ)
                ⟨sgTupleInvMap w x.1, sgTupleInvMap_mem_sierpinskiGasket hx⟩) := by
  have hv_ae : ∀ᵐ x ∂sgSelfSimilarMeasure p, x.1 ∉ sgVertexSet N :=
    compl_mem_ae_iff.mpr (by simpa using sgSelfSimilarMeasure_sgVertexSet p N)
  filter_upwards [lpAlphaFractal_ae_eq_lpAlphaFractalLp p q hq α hα hsum f b, hv_ae]
    with x hgx hxv hx
  rw [← hgx]
  exact lpAlphaFractal_eq_on_sgCell_sdiff_sgVertexSet p q hq α hα hsum f b w hx hxv

end CellIntegralsAndRBOp

section LebesgueFractalOperator

private lemma lpAlphaFractalLp_add (p : SGProbVec) (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ⊤)
    {N : ℕ} (α : (Fin N → Fin 3) → (sierpinskiGasket → ℝ))
    (hα : ∀ w, MemLp (α w) ⊤ (sgSelfSimilarMeasure p))
    (hsum : sgLpContractionSum p q α < 1)
    (f₁ f₂ b₁ b₂ : Lp ℝ q (sgSelfSimilarMeasure p)) :
    lpAlphaFractalLp p q hq α hα hsum (f₁ + f₂) (b₁ + b₂) =
      lpAlphaFractalLp p q hq α hα hsum f₁ b₁ + lpAlphaFractalLp p q hq α hα hsum f₂ b₂ := by
  symm
  refine eq_lpAlphaFractalLp_of_fixedPoint p q hq α hα hsum (Lp.ext ?_)
  let g₁ := lpAlphaFractalLp p q hq α hα hsum f₁ b₁
  let g₂ := lpAlphaFractalLp p q hq α hα hsum f₂ b₂
  have hpb_add : ∀ w : Fin N → Fin 3,
      sgCellPullback w (α w)
          (((g₁ + g₂ : Lp ℝ q (sgSelfSimilarMeasure p)) : sierpinskiGasket → ℝ) -
            ((b₁ + b₂ : Lp ℝ q (sgSelfSimilarMeasure p)) : sierpinskiGasket → ℝ))
        =ᵐ[sgSelfSimilarMeasure p]
        fun x ↦
          sgCellPullback w (α w)
              ((g₁ : sierpinskiGasket → ℝ) - (b₁ : sierpinskiGasket → ℝ)) x +
            sgCellPullback w (α w)
              ((g₂ : sierpinskiGasket → ℝ) - (b₂ : sierpinskiGasket → ℝ)) x := by
    intro w
    have hdiff_ae :
        (((g₁ + g₂ : Lp ℝ q (sgSelfSimilarMeasure p)) : sierpinskiGasket → ℝ) -
          ((b₁ + b₂ : Lp ℝ q (sgSelfSimilarMeasure p)) : sierpinskiGasket → ℝ))
        =ᵐ[sgSelfSimilarMeasure p]
        ((g₁ : sierpinskiGasket → ℝ) - (b₁ : sierpinskiGasket → ℝ)) +
          ((g₂ : sierpinskiGasket → ℝ) - (b₂ : sierpinskiGasket → ℝ)) := by
      filter_upwards [Lp.coeFn_add g₁ g₂, Lp.coeFn_add b₁ b₂] with x hgx hbx
      simp only [Pi.sub_apply, Pi.add_apply, hgx, hbx]; ring
    filter_upwards [sgCellPullback_ae_eq p w Filter.EventuallyEq.rfl hdiff_ae] with x hx
    rw [hx]
    by_cases hxw : x.1 ∈ sgCell w
    · simp only [sgCellPullback_of_mem w (α w) _ hxw, Pi.add_apply, Pi.sub_apply]; ring
    · simp only [sgCellPullback_of_notMem w (α w) _ hxw, add_zero]
  filter_upwards [sgLpRBOp_coeFn p q hq α hα (f₁ + f₂) (b₁ + b₂) (g₁ + g₂),
    Lp.coeFn_add g₁ g₂, Lp.coeFn_add f₁ f₂,
    lpAlphaFractal_ae_eq_lpAlphaFractalLp p q hq α hα hsum f₁ b₁,
    lpAlphaFractal_ae_eq_lpAlphaFractalLp p q hq α hα hsum f₂ b₂,
    ae_all_iff.mpr hpb_add] with x hx_rb hg hf hg₁ hg₂ hpb
  rw [hx_rb, hg, Pi.add_apply, ← hg₁, ← hg₂]
  dsimp only [lpAlphaFractal]
  classical
  by_cases hxv : x.1 ∈ sgVertexSet N
  · simp only [sgLpRBApply, hxv, ↓reduceDIte, hf, Pi.add_apply]
  · simp only [sgLpRBApply, hxv, ↓reduceDIte, hf, Pi.add_apply]
    have hsum_eq :
        ∑ w : Fin N → Fin 3, sgCellPullback w (α w)
          (((g₁ + g₂ : Lp ℝ q (sgSelfSimilarMeasure p)) : sierpinskiGasket → ℝ) -
            ((b₁ + b₂ : Lp ℝ q (sgSelfSimilarMeasure p)) : sierpinskiGasket → ℝ)) x =
        ∑ w : Fin N → Fin 3, sgCellPullback w (α w)
          ((g₁ : sierpinskiGasket → ℝ) - (b₁ : sierpinskiGasket → ℝ)) x +
          ∑ w : Fin N → Fin 3, sgCellPullback w (α w)
            ((g₂ : sierpinskiGasket → ℝ) - (b₂ : sierpinskiGasket → ℝ)) x := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun w _ ↦ hpb w
    rw [hsum_eq]; ring

private lemma lpAlphaFractalLp_smul (p : SGProbVec) (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ⊤)
    {N : ℕ} (α : (Fin N → Fin 3) → (sierpinskiGasket → ℝ))
    (hα : ∀ w, MemLp (α w) ⊤ (sgSelfSimilarMeasure p))
    (hsum : sgLpContractionSum p q α < 1)
    (r : ℝ) (f b : Lp ℝ q (sgSelfSimilarMeasure p)) :
    lpAlphaFractalLp p q hq α hα hsum (r • f) (r • b) =
      r • lpAlphaFractalLp p q hq α hα hsum f b := by
  symm
  refine eq_lpAlphaFractalLp_of_fixedPoint p q hq α hα hsum (Lp.ext ?_)
  let g := lpAlphaFractalLp p q hq α hα hsum f b
  have hpb_smul : ∀ w : Fin N → Fin 3,
      sgCellPullback w (α w)
          (((r • g : Lp ℝ q (sgSelfSimilarMeasure p)) : sierpinskiGasket → ℝ) -
            ((r • b : Lp ℝ q (sgSelfSimilarMeasure p)) : sierpinskiGasket → ℝ))
        =ᵐ[sgSelfSimilarMeasure p]
        fun x ↦ r * sgCellPullback w (α w)
          ((g : sierpinskiGasket → ℝ) - (b : sierpinskiGasket → ℝ)) x := by
    intro w
    have hdiff_ae :
        (((r • g : Lp ℝ q (sgSelfSimilarMeasure p)) : sierpinskiGasket → ℝ) -
          ((r • b : Lp ℝ q (sgSelfSimilarMeasure p)) : sierpinskiGasket → ℝ))
        =ᵐ[sgSelfSimilarMeasure p]
        fun x ↦ r * ((g : sierpinskiGasket → ℝ) x - (b : sierpinskiGasket → ℝ) x) := by
      filter_upwards [Lp.coeFn_smul r g, Lp.coeFn_smul r b] with x hgx hbx
      simp only [Pi.sub_apply, hgx, hbx, Pi.smul_apply, smul_eq_mul]; ring
    filter_upwards [sgCellPullback_ae_eq p w Filter.EventuallyEq.rfl hdiff_ae] with x hx
    rw [hx]
    by_cases hxw : x.1 ∈ sgCell w
    · simp only [sgCellPullback_of_mem w (α w) _ hxw, Pi.sub_apply]; ring
    · simp only [sgCellPullback_of_notMem w (α w) _ hxw, mul_zero]
  filter_upwards [sgLpRBOp_coeFn p q hq α hα (r • f) (r • b) (r • g),
    Lp.coeFn_smul r g, Lp.coeFn_smul r f,
    lpAlphaFractal_ae_eq_lpAlphaFractalLp p q hq α hα hsum f b,
    ae_all_iff.mpr hpb_smul] with x hx_rb hg hf hg₀ hpb
  rw [hx_rb, hg, Pi.smul_apply, smul_eq_mul, ← hg₀]
  dsimp only [lpAlphaFractal]
  classical
  by_cases hxv : x.1 ∈ sgVertexSet N
  · simp only [sgLpRBApply, hxv, ↓reduceDIte, hf, Pi.smul_apply, smul_eq_mul]
  · simp only [sgLpRBApply, hxv, ↓reduceDIte, hf, Pi.smul_apply, smul_eq_mul]
    have hsum_eq :
        ∑ w : Fin N → Fin 3, sgCellPullback w (α w)
          (((r • g : Lp ℝ q (sgSelfSimilarMeasure p)) : sierpinskiGasket → ℝ) -
            ((r • b : Lp ℝ q (sgSelfSimilarMeasure p)) : sierpinskiGasket → ℝ)) x =
        r * ∑ w : Fin N → Fin 3, sgCellPullback w (α w)
          ((g : sierpinskiGasket → ℝ) - (b : sierpinskiGasket → ℝ)) x := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ ↦ hpb w
    rw [hsum_eq]; ring

private lemma norm_lpAlphaFractalLp_sub_le_mul (p : SGProbVec) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (hq : q ≠ ⊤) {N : ℕ} (α : (Fin N → Fin 3) → (sierpinskiGasket → ℝ))
    (hα : ∀ w, MemLp (α w) ⊤ (sgSelfSimilarMeasure p))
    (hsum : sgLpContractionSum p q α < 1)
    (f b : Lp ℝ q (sgSelfSimilarMeasure p)) :
    ‖lpAlphaFractalLp p q hq α hα hsum f b - f‖ ≤
      sgLInfNorm p α * ‖lpAlphaFractalLp p q hq α hα hsum f b - b‖ := by
  let g := lpAlphaFractalLp p q hq α hα hsum f b
  have hae :
      (((g - f : Lp ℝ q (sgSelfSimilarMeasure p)) : sierpinskiGasket → ℝ))
        =ᵐ[sgSelfSimilarMeasure p]
      fun x ↦ sgLpRBApply α f b g x - sgLpRBApply α f b b x := by
    filter_upwards [Lp.coeFn_sub g f,
      lpAlphaFractal_ae_eq_lpAlphaFractalLp p q hq α hα hsum f b] with x hgf hg
    rw [hgf, Pi.sub_apply, ← hg]
    dsimp only [lpAlphaFractal]
    classical
    by_cases hxv : x.1 ∈ sgVertexSet N
    · simp only [sgLpRBApply, hxv, ↓reduceDIte, sub_self]
    · simp only [sgLpRBApply, hxv, ↓reduceDIte, sub_self, add_sub_cancel_left,
        add_sub_add_left_eq_sub]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases hxw : x.1 ∈ sgCell w
      · simp only [sgCellPullback_of_mem w (α w) _ hxw, Pi.sub_apply, Pi.zero_apply]
        dsimp only [g]; ring
      · simp [sgCellPullback_of_notMem w (α w) _ hxw]
  have hnorm_lhs : ‖g - f‖ =
      (eLpNorm (fun x ↦ sgLpRBApply α f b g x - sgLpRBApply α f b b x) q
        (sgSelfSimilarMeasure p)).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae hae]
  have hnorm_rhs : ‖g - b‖ =
      (eLpNorm ((g : sierpinskiGasket → ℝ) - (b : sierpinskiGasket → ℝ)) q
        (sgSelfSimilarMeasure p)).toReal := by
    rw [Lp.norm_def]; congr 1; exact eLpNorm_congr_ae (Lp.coeFn_sub g b)
  rw [hnorm_lhs, hnorm_rhs]
  have hle := eLpNorm_sgLpRBApply_sub_le_sgLInfNorm p q hq hα f b (Lp.memLp g) (Lp.memLp b)
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((Lp.memLp g).sub (Lp.memLp b)).eLpNorm_lt_top.ne)
    hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sgLInfNorm_nonneg p α)] at hreal
  exact hreal

private lemma norm_lpAlphaFractalLp_sub_le (p : SGProbVec) (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ⊤)
    {N : ℕ} (α : (Fin N → Fin 3) → (sierpinskiGasket → ℝ))
    (hα : ∀ w, MemLp (α w) ⊤ (sgSelfSimilarMeasure p))
    (hα_lt : sgLInfNorm p α < 1)
    (f b : Lp ℝ q (sgSelfSimilarMeasure p)) :
    ‖lpAlphaFractalLp p q hq α hα
        (sgLpContractionSum_lt_one_of_sgLInfNorm_lt_one p q hq hα_lt) f b - f‖ ≤
      (sgLInfNorm p α / (1 - sgLInfNorm p α)) * ‖f - b‖ := by
  let c := sgLInfNorm p α
  have hc₀ : 0 ≤ c := sgLInfNorm_nonneg p α
  let g := lpAlphaFractalLp p q hq α hα
    (sgLpContractionSum_lt_one_of_sgLInfNorm_lt_one p q hq hα_lt) f b
  have h1 : ‖g - f‖ ≤ c * ‖g - b‖ :=
    norm_lpAlphaFractalLp_sub_le_mul p q hq α hα _ f b
  have h2 : ‖g - b‖ ≤ ‖g - f‖ + ‖f - b‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (g - f) (f - b)
  have h3 : ‖g - f‖ ≤ c * (‖g - f‖ + ‖f - b‖) :=
    h1.trans (mul_le_mul_of_nonneg_left h2 hc₀)
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hα_lt)]
  linarith

/-- Underlying map $f \mapsto f^\alpha_{N, Tf}$ of the $\mathcal{L}_q(SG, \nu_p)$ fractal
operator $\mathcal{F}^\alpha_{N,T}$. -/
noncomputable def lpFractalOpFun (p : SGProbVec) (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ⊤)
    {N : ℕ} (α : (Fin N → Fin 3) → (sierpinskiGasket → ℝ))
    (hα : ∀ w, MemLp (α w) ⊤ (sgSelfSimilarMeasure p))
    (hα_lt : sgLInfNorm p α < 1)
    (T : Lp ℝ q (sgSelfSimilarMeasure p) →L[ℝ] Lp ℝ q (sgSelfSimilarMeasure p))
    (f : Lp ℝ q (sgSelfSimilarMeasure p)) : Lp ℝ q (sgSelfSimilarMeasure p) :=
  lpAlphaFractalLp p q hq α hα
    (sgLpContractionSum_lt_one_of_sgLInfNorm_lt_one p q hq hα_lt) f (T f)

/-- Bounded linear fractal operator $\mathcal{F}^\alpha_{N,T} : L^q(SG, \nu_p) \to
L^q(SG, \nu_p)$ sending $f \mapsto f^\alpha_{N,Tf}$ for any bounded linear operator
$T : L^q(SG, \nu_p) \to L^q(SG, \nu_p)$ when $\|\alpha\|_{\mathcal{L}_\infty(SG)} < 1$. -/
noncomputable def lpFractalOp (p : SGProbVec) (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ⊤)
    {N : ℕ} (α : (Fin N → Fin 3) → (sierpinskiGasket → ℝ))
    (hα : ∀ w, MemLp (α w) ⊤ (sgSelfSimilarMeasure p))
    (hα_lt : sgLInfNorm p α < 1)
    (T : Lp ℝ q (sgSelfSimilarMeasure p) →L[ℝ] Lp ℝ q (sgSelfSimilarMeasure p)) :
    Lp ℝ q (sgSelfSimilarMeasure p) →L[ℝ] Lp ℝ q (sgSelfSimilarMeasure p) :=
  LinearMap.mkContinuous
    { toFun := lpFractalOpFun p q hq α hα hα_lt T
      map_add' := fun f₁ f₂ ↦ by
        dsimp only [lpFractalOpFun]
        rw [map_add]
        exact lpAlphaFractalLp_add p q hq α hα
          (sgLpContractionSum_lt_one_of_sgLInfNorm_lt_one p q hq hα_lt) f₁ f₂ (T f₁) (T f₂)
      map_smul' := fun r f ↦ by
        dsimp only [lpFractalOpFun]
        rw [map_smul, RingHom.id_apply]
        exact lpAlphaFractalLp_smul p q hq α hα
          (sgLpContractionSum_lt_one_of_sgLInfNorm_lt_one p q hq hα_lt) r f (T f) }
    (1 + (sgLInfNorm p α *
      ‖ContinuousLinearMap.id ℝ (Lp ℝ q (sgSelfSimilarMeasure p)) - T‖) /
      (1 - sgLInfNorm p α))
    (fun f ↦ by
      change ‖lpFractalOpFun p q hq α hα hα_lt T f‖ ≤ _
      dsimp only [lpFractalOpFun]
      have hc₀ : 0 ≤ sgLInfNorm p α := sgLInfNorm_nonneg p α
      have hpert : ‖lpAlphaFractalLp p q hq α hα
          (sgLpContractionSum_lt_one_of_sgLInfNorm_lt_one p q hq hα_lt) f (T f) - f‖ ≤
          (sgLInfNorm p α / (1 - sgLInfNorm p α)) * ‖f - T f‖ :=
        norm_lpAlphaFractalLp_sub_le p q hq α hα hα_lt f (T f)
      have htri : ‖lpAlphaFractalLp p q hq α hα
          (sgLpContractionSum_lt_one_of_sgLInfNorm_lt_one p q hq hα_lt) f (T f)‖ - ‖f‖ ≤
          ‖lpAlphaFractalLp p q hq α hα
            (sgLpContractionSum_lt_one_of_sgLInfNorm_lt_one p q hq hα_lt) f (T f) - f‖ :=
        norm_sub_norm_le _ f
      have hdiff : ‖f - T f‖ ≤
          ‖ContinuousLinearMap.id ℝ (Lp ℝ q (sgSelfSimilarMeasure p)) - T‖ * ‖f‖ := by
        simpa only [sub_apply, id_apply] using
          (ContinuousLinearMap.id ℝ (Lp ℝ q (sgSelfSimilarMeasure p)) - T).le_opNorm f
      have hmul : (sgLInfNorm p α / (1 - sgLInfNorm p α)) * ‖f - T f‖ ≤
          ((sgLInfNorm p α *
            ‖ContinuousLinearMap.id ℝ (Lp ℝ q (sgSelfSimilarMeasure p)) - T‖) /
            (1 - sgLInfNorm p α)) * ‖f‖ := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_right ?_ (sub_nonneg.mpr hα_lt.le)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hdiff hc₀
      linarith)

theorem lpFractalOp_apply (p : SGProbVec) (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ⊤)
    {N : ℕ} (α : (Fin N → Fin 3) → (sierpinskiGasket → ℝ))
    (hα : ∀ w, MemLp (α w) ⊤ (sgSelfSimilarMeasure p))
    (hα_lt : sgLInfNorm p α < 1)
    (T : Lp ℝ q (sgSelfSimilarMeasure p) →L[ℝ] Lp ℝ q (sgSelfSimilarMeasure p))
    (f : Lp ℝ q (sgSelfSimilarMeasure p)) :
    lpFractalOp p q hq α hα hα_lt T f =
      lpAlphaFractalLp p q hq α hα
        (sgLpContractionSum_lt_one_of_sgLInfNorm_lt_one p q hq hα_lt) f (T f) :=
  rfl

theorem lpFractalOp_sub_norm_le_self_sub (p : SGProbVec) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (hq : q ≠ ⊤) {N : ℕ} (α : (Fin N → Fin 3) → (sierpinskiGasket → ℝ))
    (hα : ∀ w, MemLp (α w) ⊤ (sgSelfSimilarMeasure p))
    (hα_lt : sgLInfNorm p α < 1)
    (T : Lp ℝ q (sgSelfSimilarMeasure p) →L[ℝ] Lp ℝ q (sgSelfSimilarMeasure p))
    (f : Lp ℝ q (sgSelfSimilarMeasure p)) :
    ‖lpFractalOp p q hq α hα hα_lt T f - f‖ ≤
      sgLInfNorm p α * ‖lpFractalOp p q hq α hα hα_lt T f - T f‖ :=
  norm_lpAlphaFractalLp_sub_le_mul p q hq α hα
    (sgLpContractionSum_lt_one_of_sgLInfNorm_lt_one p q hq hα_lt) f (T f)

/-- Perturbation error bound:
$\|\mathcal{F}^\alpha_{N,T}(f) - f\|_q \le \frac{\|\alpha\|_{\mathcal{L}_\infty(SG)}}
{1 - \|\alpha\|_{\mathcal{L}_\infty(SG)}} \|f - T f\|_q$. -/
theorem lpFractalOp_sub_norm_le (p : SGProbVec) (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ⊤)
    {N : ℕ} (α : (Fin N → Fin 3) → (sierpinskiGasket → ℝ))
    (hα : ∀ w, MemLp (α w) ⊤ (sgSelfSimilarMeasure p))
    (hα_lt : sgLInfNorm p α < 1)
    (T : Lp ℝ q (sgSelfSimilarMeasure p) →L[ℝ] Lp ℝ q (sgSelfSimilarMeasure p))
    (f : Lp ℝ q (sgSelfSimilarMeasure p)) :
    ‖lpFractalOp p q hq α hα hα_lt T f - f‖ ≤
      (sgLInfNorm p α / (1 - sgLInfNorm p α)) * ‖f - T f‖ :=
  norm_lpAlphaFractalLp_sub_le p q hq α hα hα_lt f (T f)

/-- If $\|\alpha\|_{\mathcal{L}_\infty(SG)} = 0$, then $\mathcal{F}^\alpha_{N,T} = \mathrm{Id}$. -/
theorem lpFractalOp_eq_id_of_sgLInfNorm_eq_zero (p : SGProbVec) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (hq : q ≠ ⊤) {N : ℕ} (α : (Fin N → Fin 3) → (sierpinskiGasket → ℝ))
    (hα : ∀ w, MemLp (α w) ⊤ (sgSelfSimilarMeasure p))
    (hα_lt : sgLInfNorm p α < 1) (hα₀ : sgLInfNorm p α = 0)
    (T : Lp ℝ q (sgSelfSimilarMeasure p) →L[ℝ] Lp ℝ q (sgSelfSimilarMeasure p)) :
    lpFractalOp p q hq α hα hα_lt T =
      ContinuousLinearMap.id ℝ (Lp ℝ q (sgSelfSimilarMeasure p)) := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  have hle := lpFractalOp_sub_norm_le p q hq α hα hα_lt T f
  rw [hα₀, zero_div, zero_mul] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

/-- If $T = \mathrm{Id}$, then $\mathcal{F}^\alpha_{N,\mathrm{Id}} = \mathrm{Id}$. -/
theorem lpFractalOp_eq_id_of_eq_id (p : SGProbVec) (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ⊤)
    {N : ℕ} (α : (Fin N → Fin 3) → (sierpinskiGasket → ℝ))
    (hα : ∀ w, MemLp (α w) ⊤ (sgSelfSimilarMeasure p))
    (hα_lt : sgLInfNorm p α < 1)
    {T : Lp ℝ q (sgSelfSimilarMeasure p) →L[ℝ] Lp ℝ q (sgSelfSimilarMeasure p)}
    (hT : T = ContinuousLinearMap.id ℝ (Lp ℝ q (sgSelfSimilarMeasure p))) :
    lpFractalOp p q hq α hα hα_lt T =
      ContinuousLinearMap.id ℝ (Lp ℝ q (sgSelfSimilarMeasure p)) := by
  subst hT
  refine ContinuousLinearMap.ext fun f ↦ ?_
  have hle := lpFractalOp_sub_norm_le p q hq α hα hα_lt
    (ContinuousLinearMap.id ℝ (Lp ℝ q (sgSelfSimilarMeasure p))) f
  rw [id_apply, sub_self, norm_zero, mul_zero] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

/-- Operator norm bound:
$\|\mathcal{F}^\alpha_{N,T}\| \le 1 + \frac{\|\alpha\|_{\mathcal{L}_\infty(SG)} \|I - T\|}
{1 - \|\alpha\|_{\mathcal{L}_\infty(SG)}}$. -/
theorem opNorm_lpFractalOp_le (p : SGProbVec) (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ⊤)
    {N : ℕ} (α : (Fin N → Fin 3) → (sierpinskiGasket → ℝ))
    (hα : ∀ w, MemLp (α w) ⊤ (sgSelfSimilarMeasure p))
    (hα_lt : sgLInfNorm p α < 1)
    (T : Lp ℝ q (sgSelfSimilarMeasure p) →L[ℝ] Lp ℝ q (sgSelfSimilarMeasure p)) :
    ‖lpFractalOp p q hq α hα hα_lt T‖ ≤
      1 + (sgLInfNorm p α *
        ‖ContinuousLinearMap.id ℝ (Lp ℝ q (sgSelfSimilarMeasure p)) - T‖) /
        (1 - sgLInfNorm p α) := by
  have hC : 0 ≤ sgLInfNorm p α / (1 - sgLInfNorm p α) :=
    div_nonneg (sgLInfNorm_nonneg p α) (sub_nonneg.mpr hα_lt.le)
  have h := opNorm_le_one_add_mul_opNorm_id_sub (lpFractalOp p q hq α hα hα_lt T) T hC
    (lpFractalOp_sub_norm_le p q hq α hα hα_lt T)
  simpa only [div_mul_eq_mul_div] using h

/-- Boundedness from below and injectivity of $\mathcal{F}^\alpha_{N,T}$ when
$\|\alpha\|_{\mathcal{L}_\infty(SG)} \|T\| < 1$. -/
theorem antilipschitz_and_injective_lpFractalOp (p : SGProbVec) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (hq : q ≠ ⊤) {N : ℕ} (α : (Fin N → Fin 3) → (sierpinskiGasket → ℝ))
    (hα : ∀ w, MemLp (α w) ⊤ (sgSelfSimilarMeasure p))
    (hα_lt : sgLInfNorm p α < 1)
    (T : Lp ℝ q (sgSelfSimilarMeasure p) →L[ℝ] Lp ℝ q (sgSelfSimilarMeasure p))
    (hcT : sgLInfNorm p α * ‖T‖ < 1) :
    (∀ f : Lp ℝ q (sgSelfSimilarMeasure p),
        ((1 - sgLInfNorm p α * ‖T‖) / (1 + sgLInfNorm p α)) * ‖f‖ ≤
          ‖lpFractalOp p q hq α hα hα_lt T f‖) ∧
      Function.Injective (lpFractalOp p q hq α hα hα_lt T) := by
  have h := antilipschitz_and_injective_of_perturbation (lpFractalOp p q hq α hα hα_lt T) T
    (sgLInfNorm_nonneg p α) hcT (lpFractalOp_sub_norm_le_self_sub p q hq α hα hα_lt T)
  exact ⟨h.1, h.2.2⟩

/-- Boundedness from below and injectivity of $\mathcal{F}^\alpha_{N,T}$ in the form
$\|\alpha\|_{\mathcal{L}_\infty(SG)} < \|T\|^{-1}$ for $T \ne 0$. -/
theorem antilipschitz_and_injective_lpFractalOp_of_lt_inv (p : SGProbVec) (q : ℝ≥0∞)
    [Fact (1 ≤ q)] (hq : q ≠ ⊤) {N : ℕ} (α : (Fin N → Fin 3) → (sierpinskiGasket → ℝ))
    (hα : ∀ w, MemLp (α w) ⊤ (sgSelfSimilarMeasure p))
    (hα_lt : sgLInfNorm p α < 1)
    {T : Lp ℝ q (sgSelfSimilarMeasure p) →L[ℝ] Lp ℝ q (sgSelfSimilarMeasure p)}
    (hT : T ≠ 0) (hc_inv : sgLInfNorm p α < ‖T‖⁻¹) :
    (∀ f : Lp ℝ q (sgSelfSimilarMeasure p),
        ((1 - sgLInfNorm p α * ‖T‖) / (1 + sgLInfNorm p α)) * ‖f‖ ≤
          ‖lpFractalOp p q hq α hα hα_lt T f‖) ∧
      Function.Injective (lpFractalOp p q hq α hα hα_lt T) := by
  rw [inv_eq_one_div, lt_div_iff₀ (norm_pos_iff.mpr hT)] at hc_inv
  exact antilipschitz_and_injective_lpFractalOp p q hq α hα hα_lt T hc_inv

/-- Topological automorphism $L^q(SG, \nu_p) \simeq_L L^q(SG, \nu_p)$ induced by
$\mathcal{F}^\alpha_{N,T}$ when $\|\alpha\|_{\mathcal{L}_\infty(SG)} \|T\| < 1$. -/
noncomputable def lpFractalOpEquiv (p : SGProbVec) (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ⊤)
    {N : ℕ} (α : (Fin N → Fin 3) → (sierpinskiGasket → ℝ))
    (hα : ∀ w, MemLp (α w) ⊤ (sgSelfSimilarMeasure p))
    (hα_lt : sgLInfNorm p α < 1)
    (T : Lp ℝ q (sgSelfSimilarMeasure p) →L[ℝ] Lp ℝ q (sgSelfSimilarMeasure p))
    (hcT : sgLInfNorm p α * ‖T‖ < 1) :
    Lp ℝ q (sgSelfSimilarMeasure p) ≃L[ℝ] Lp ℝ q (sgSelfSimilarMeasure p) :=
  casazzaChristensenEquivOfPerturbation (lpFractalOp p q hq α hα hα_lt T) T
    (sgLInfNorm_nonneg p α) hα_lt hcT (lpFractalOp_sub_norm_le_self_sub p q hq α hα hα_lt T)

@[simp, grind =]
theorem coe_lpFractalOpEquiv (p : SGProbVec) (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ⊤)
    {N : ℕ} (α : (Fin N → Fin 3) → (sierpinskiGasket → ℝ))
    (hα : ∀ w, MemLp (α w) ⊤ (sgSelfSimilarMeasure p))
    (hα_lt : sgLInfNorm p α < 1)
    (T : Lp ℝ q (sgSelfSimilarMeasure p) →L[ℝ] Lp ℝ q (sgSelfSimilarMeasure p))
    (hcT : sgLInfNorm p α * ‖T‖ < 1) :
    (lpFractalOpEquiv p q hq α hα hα_lt T hcT :
      Lp ℝ q (sgSelfSimilarMeasure p) →L[ℝ] Lp ℝ q (sgSelfSimilarMeasure p)) =
      lpFractalOp p q hq α hα hα_lt T :=
  coe_casazzaChristensenEquivOfPerturbation _ T _ _ _ _

/-- Lower bound on the inverse operator norm
$\frac{1 - \|\alpha\|_{\mathcal{L}_\infty(SG)}}{1 + \|\alpha\|_{\mathcal{L}_\infty(SG)} \|T\|}
\le \|(\mathcal{F}^\alpha_{N,T})^{-1}\|$. -/
theorem le_opNorm_lpFractalOpEquiv_symm (p : SGProbVec) (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ⊤)
    {N : ℕ} (α : (Fin N → Fin 3) → (sierpinskiGasket → ℝ))
    (hα : ∀ w, MemLp (α w) ⊤ (sgSelfSimilarMeasure p))
    (hα_lt : sgLInfNorm p α < 1)
    (T : Lp ℝ q (sgSelfSimilarMeasure p) →L[ℝ] Lp ℝ q (sgSelfSimilarMeasure p))
    (hcT : sgLInfNorm p α * ‖T‖ < 1) :
    (1 - sgLInfNorm p α) / (1 + sgLInfNorm p α * ‖T‖) ≤
      ‖((lpFractalOpEquiv p q hq α hα hα_lt T hcT).symm :
        Lp ℝ q (sgSelfSimilarMeasure p) →L[ℝ] Lp ℝ q (sgSelfSimilarMeasure p))‖ := by
  have : Nontrivial (Lp ℝ q (sgSelfSimilarMeasure p)) := by
    by_contra hnt
    rw [not_nontrivial_iff_subsingleton] at hnt
    exact not_finiteDimensional_Lp_sgSelfSimilarMeasure p q hq inferInstance
  exact le_opNorm_casazzaChristensenEquivOfPerturbation_symm _ T _ _ _ _

/-- Upper bound on the inverse operator norm
$\|(\mathcal{F}^\alpha_{N,T})^{-1}\| \le
\frac{1 + \|\alpha\|_{\mathcal{L}_\infty(SG)}}{1 - \|\alpha\|_{\mathcal{L}_\infty(SG)} \|T\|}$. -/
theorem opNorm_lpFractalOpEquiv_symm_le (p : SGProbVec) (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ⊤)
    {N : ℕ} (α : (Fin N → Fin 3) → (sierpinskiGasket → ℝ))
    (hα : ∀ w, MemLp (α w) ⊤ (sgSelfSimilarMeasure p))
    (hα_lt : sgLInfNorm p α < 1)
    (T : Lp ℝ q (sgSelfSimilarMeasure p) →L[ℝ] Lp ℝ q (sgSelfSimilarMeasure p))
    (hcT : sgLInfNorm p α * ‖T‖ < 1) :
    ‖((lpFractalOpEquiv p q hq α hα hα_lt T hcT).symm :
      Lp ℝ q (sgSelfSimilarMeasure p) →L[ℝ] Lp ℝ q (sgSelfSimilarMeasure p))‖ ≤
      (1 + sgLInfNorm p α) / (1 - sgLInfNorm p α * ‖T‖) :=
  opNorm_casazzaChristensenEquivOfPerturbation_symm_le _ T _ _ _ _

/-- Every fixed point of $T$ is a fixed point of $\mathcal{F}^\alpha_{N,T}$. -/
theorem lpFractalOp_fixedPoint_of_fixedPoint (p : SGProbVec) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (hq : q ≠ ⊤) {N : ℕ} (α : (Fin N → Fin 3) → (sierpinskiGasket → ℝ))
    (hα : ∀ w, MemLp (α w) ⊤ (sgSelfSimilarMeasure p))
    (hα_lt : sgLInfNorm p α < 1)
    (T : Lp ℝ q (sgSelfSimilarMeasure p) →L[ℝ] Lp ℝ q (sgSelfSimilarMeasure p))
    {g : Lp ℝ q (sgSelfSimilarMeasure p)} (hg : T g = g) :
    lpFractalOp p q hq α hα hα_lt T g = g := by
  have hle := lpFractalOp_sub_norm_le p q hq α hα hα_lt T g
  rw [hg, sub_self, norm_zero, mul_zero] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

/-- Conversely, if $\alpha_w \ne 0$ $\nu_p$-a.e. for at least one word $w \in (\mathrm{Fin}\,3)^N$,
then every fixed point of $\mathcal{F}^\alpha_{N,T}$ is a fixed point of $T$. -/
theorem fixedPoint_of_lpFractalOp_fixedPoint (p : SGProbVec) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (hq : q ≠ ⊤) {N : ℕ} (α : (Fin N → Fin 3) → (sierpinskiGasket → ℝ))
    (hα : ∀ w, MemLp (α w) ⊤ (sgSelfSimilarMeasure p))
    (hα_lt : sgLInfNorm p α < 1)
    (T : Lp ℝ q (sgSelfSimilarMeasure p) →L[ℝ] Lp ℝ q (sgSelfSimilarMeasure p))
    (hα_nz : ∃ w : Fin N → Fin 3, ∀ᵐ x ∂sgSelfSimilarMeasure p, α w x ≠ 0)
    {g : Lp ℝ q (sgSelfSimilarMeasure p)} (hg : lpFractalOp p q hq α hα hα_lt T g = g) :
    T g = g := by
  rcases hα_nz with ⟨w, hw_nz⟩
  let hdiff : sierpinskiGasket → ℝ :=
    fun y ↦ α w y * ((g : sierpinskiGasket → ℝ) y - (T g : sierpinskiGasket → ℝ) y)
  have hdiff_meas : AEStronglyMeasurable hdiff (sgSelfSimilarMeasure p) :=
    (hα w).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable g).sub (Lp.aestronglyMeasurable (T g)))
  have hae_rb : (g : sierpinskiGasket → ℝ) =ᵐ[sgSelfSimilarMeasure p] sgLpRBApply α g (T g) g := by
    have h1 := sgLpRBOp_coeFn p q hq α hα g (T g) g
    have hfp : sgLpRBOp p q hq α hα g (T g) g = g := by
      have hfix := lpAlphaFractalLp_fixedPoint p q hq α hα
        (sgLpContractionSum_lt_one_of_sgLInfNorm_lt_one p q hq hα_lt) g (T g)
      have heq : lpAlphaFractalLp p q hq α hα
          (sgLpContractionSum_lt_one_of_sgLInfNorm_lt_one p q hq hα_lt) g (T g) = g := hg
      rw [heq] at hfix
      exact hfix
    rw [hfp] at h1
    exact h1
  have hae_pb : sgCellPullback w (α w) (g - T g) =ᵐ[sgSelfSimilarMeasure p] 0 := by
    have hv_ae : ∀ᵐ x ∂sgSelfSimilarMeasure p, x.1 ∉ sgVertexSet N :=
      compl_mem_ae_iff.mpr (by simpa using sgSelfSimilarMeasure_sgVertexSet p N)
    filter_upwards [hae_rb, hv_ae] with x hgx hxv
    by_cases hxC : x.1 ∈ sgCell w
    · have hsr := sgLpRBApply_eq_on_sgCell_sdiff_sgVertexSet α g (T g) g w hxC hxv
      rw [← hgx] at hsr
      have hval : α w ⟨sgTupleInvMap w x.1, sgTupleInvMap_mem_sierpinskiGasket hxC⟩ *
          ((g : sierpinskiGasket → ℝ)
              ⟨sgTupleInvMap w x.1, sgTupleInvMap_mem_sierpinskiGasket hxC⟩ -
            (T g : sierpinskiGasket → ℝ)
              ⟨sgTupleInvMap w x.1, sgTupleInvMap_mem_sierpinskiGasket hxC⟩) = 0 := by
        linarith
      rw [sgCellPullback_of_mem w (α w) _ hxC]
      exact hval
    · exact sgCellPullback_of_notMem w (α w) _ hxC
  let ha_w := (hα w).aestronglyMeasurable
  let hg_diff := (Lp.aestronglyMeasurable g).sub (Lp.aestronglyMeasurable (T g))
  let pb₀ : sierpinskiGasket → ℝ :=
    sgCellPullback w (ha_w.mk (α w))
      (hg_diff.mk ((g : sierpinskiGasket → ℝ) - (T g : sierpinskiGasket → ℝ)))
  have hpb₀_meas : Measurable pb₀ :=
    measurable_sgCellPullback w ha_w.measurable_mk hg_diff.measurable_mk
  have hpb_ae :
      sgCellPullback w (α w)
        ((g : sierpinskiGasket → ℝ) - (T g : sierpinskiGasket → ℝ))
        =ᵐ[sgSelfSimilarMeasure p] pb₀ :=
    sgCellPullback_ae_eq p w ha_w.ae_eq_mk hg_diff.ae_eq_mk
  let C : Set sierpinskiGasket := {x : sierpinskiGasket | x.1 ∈ sgCell w}
  have hC : MeasurableSet C := measurableSet_sgCellSet w
  have hsupp : C.indicator (fun x ↦ ‖pb₀ x‖ₑ) = fun x ↦ ‖pb₀ x‖ₑ := by
    ext x
    by_cases hx : x ∈ C
    · simp [hx]
    · simp [hx, pb₀, sgCellPullback_of_notMem w _ _ hx]
  have hlint0 : ENNReal.ofReal (sgWordWeight p w) *
      ∫⁻ y, ‖hdiff y‖ₑ ∂sgSelfSimilarMeasure p = 0 := by
    calc ENNReal.ofReal (sgWordWeight p w) * ∫⁻ y, ‖hdiff y‖ₑ ∂sgSelfSimilarMeasure p
        = ENNReal.ofReal (sgWordWeight p w) *
            ∫⁻ y, ‖ha_w.mk (α w) y *
              hg_diff.mk ((g : sierpinskiGasket → ℝ) - (T g : sierpinskiGasket → ℝ)) y‖ₑ
              ∂sgSelfSimilarMeasure p := by
          congr 1
          refine lintegral_congr_ae ?_
          filter_upwards [ha_w.ae_eq_mk, hg_diff.ae_eq_mk] with y hya hyg
          simp only [hdiff, ← hya, ← hyg, Pi.sub_apply]
      _ = ENNReal.ofReal (sgWordWeight p w) *
            ∫⁻ y, ‖pb₀ (sgSubMap w y)‖ₑ ∂sgSelfSimilarMeasure p := by
          simp only [pb₀, sgCellPullback_sgSubMap]
      _ = ENNReal.ofReal (sgWordWeight p w) *
            ∫⁻ x, ‖pb₀ x‖ₑ ∂((sgSelfSimilarMeasure p).map (sgSubMap w)) := by
          rw [lintegral_map hpb₀_meas.eNorm (sgSubMap w).continuous.measurable]
      _ = ∫⁻ x in C, ‖pb₀ x‖ₑ ∂sgSelfSimilarMeasure p := by
          rw [restrict_sgCellSet_sgSelfSimilarMeasure p w, lintegral_smul_measure, smul_eq_mul]
      _ = ∫⁻ x, C.indicator (fun x ↦ ‖pb₀ x‖ₑ) x ∂sgSelfSimilarMeasure p :=
          (lintegral_indicator hC _).symm
      _ = ∫⁻ x, ‖pb₀ x‖ₑ ∂sgSelfSimilarMeasure p := by rw [hsupp]
      _ = ∫⁻ x, ‖sgCellPullback w (α w)
            ((g : sierpinskiGasket → ℝ) - (T g : sierpinskiGasket → ℝ)) x‖ₑ
            ∂sgSelfSimilarMeasure p :=
          lintegral_congr_ae (hpb_ae.symm.mono fun x hx ↦ by simp [hx])
      _ = ∫⁻ x, ‖(0 : sierpinskiGasket → ℝ) x‖ₑ ∂sgSelfSimilarMeasure p :=
          lintegral_congr_ae (hae_pb.mono fun x hx ↦ by simp [hx])
      _ = 0 := by simp
  have hlint_diff : ∫⁻ y, ‖hdiff y‖ₑ ∂sgSelfSimilarMeasure p = 0 :=
    (mul_eq_zero.mp hlint0).resolve_left
      (ENNReal.ofReal_pos.mpr (sgWordWeight_pos p w)).ne'
  have hae_prod : ∀ᵐ y ∂sgSelfSimilarMeasure p, hdiff y = 0 := by
    filter_upwards [(lintegral_eq_zero_iff' hdiff_meas.eNorm).mp hlint_diff] with y hy
    simpa using hy
  symm
  refine Lp.ext ?_
  filter_upwards [hw_nz, hae_prod] with y hy_nz hy_prod
  exact sub_eq_zero.mp ((mul_eq_zero.mp hy_prod).resolve_left hy_nz)

/-- If $1$ lies in the point spectrum of $T$ ($\exists f \ne 0,\, T f = f$), then
$1 \le \|\mathcal{F}^\alpha_{N,T}\|$. -/
theorem one_le_opNorm_lpFractalOp_of_fixedPoint (p : SGProbVec) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (hq : q ≠ ⊤) {N : ℕ} (α : (Fin N → Fin 3) → (sierpinskiGasket → ℝ))
    (hα : ∀ w, MemLp (α w) ⊤ (sgSelfSimilarMeasure p))
    (hα_lt : sgLInfNorm p α < 1)
    (T : Lp ℝ q (sgSelfSimilarMeasure p) →L[ℝ] Lp ℝ q (sgSelfSimilarMeasure p))
    (heig : ∃ f : Lp ℝ q (sgSelfSimilarMeasure p), f ≠ 0 ∧ T f = f) :
    1 ≤ ‖lpFractalOp p q hq α hα hα_lt T‖ :=
  one_le_norm_of_eigenvalue_one (lpFractalOp p q hq α hα hα_lt T) T heig
    (fun _ hf ↦ lpFractalOp_fixedPoint_of_fixedPoint p q hq α hα hα_lt T hf)

/-- $\mathcal{F}^\alpha_{N,T}$ is not a compact operator on $L^q(SG, \nu_p)$ when
$\|\alpha\|_{\mathcal{L}_\infty(SG)} \|T\| < 1$. -/
theorem not_isCompactOperator_lpFractalOp (p : SGProbVec) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (hq : q ≠ ⊤) {N : ℕ} (α : (Fin N → Fin 3) → (sierpinskiGasket → ℝ))
    (hα : ∀ w, MemLp (α w) ⊤ (sgSelfSimilarMeasure p))
    (hα_lt : sgLInfNorm p α < 1)
    (T : Lp ℝ q (sgSelfSimilarMeasure p) →L[ℝ] Lp ℝ q (sgSelfSimilarMeasure p))
    (hcT : sgLInfNorm p α * ‖T‖ < 1) :
    ¬ IsCompactOperator (lpFractalOp p q hq α hα hα_lt T) := by
  have heq : (lpFractalOpEquiv p q hq α hα hα_lt T hcT :
      Lp ℝ q (sgSelfSimilarMeasure p) →L[ℝ] Lp ℝ q (sgSelfSimilarMeasure p)) =
      lpFractalOp p q hq α hα hα_lt T :=
    coe_lpFractalOpEquiv p q hq α hα hα_lt T hcT
  rw [← heq]
  exact not_isCompactOperator_of_equiv (lpFractalOpEquiv p q hq α hα hα_lt T hcT)
    (not_finiteDimensional_Lp_sgSelfSimilarMeasure p q hq)

/-- $\mathcal{F}^\alpha_{N,T}$ is a Fredholm operator of index $0$ on $L^q(SG, \nu_p)$ when
$\|\alpha\|_{\mathcal{L}_\infty(SG)} \|T\| < 1$. -/
theorem isFredholm_and_index_eq_zero_lpFractalOp (p : SGProbVec) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (hq : q ≠ ⊤) {N : ℕ} (α : (Fin N → Fin 3) → (sierpinskiGasket → ℝ))
    (hα : ∀ w, MemLp (α w) ⊤ (sgSelfSimilarMeasure p))
    (hα_lt : sgLInfNorm p α < 1)
    (T : Lp ℝ q (sgSelfSimilarMeasure p) →L[ℝ] Lp ℝ q (sgSelfSimilarMeasure p))
    (hcT : sgLInfNorm p α * ‖T‖ < 1) :
    (lpFractalOp p q hq α hα hα_lt T).IsFredholm ∧
      (lpFractalOp p q hq α hα hα_lt T).index = 0 := by
  have heq : (lpFractalOpEquiv p q hq α hα hα_lt T hcT :
      Lp ℝ q (sgSelfSimilarMeasure p) →L[ℝ] Lp ℝ q (sgSelfSimilarMeasure p)) =
      lpFractalOp p q hq α hα hα_lt T :=
    coe_lpFractalOpEquiv p q hq α hα hα_lt T hcT
  rw [← heq]
  exact isFredholm_and_index_eq_zero_of_equiv (lpFractalOpEquiv p q hq α hα hα_lt T hcT)

/-- Unified summary of all eight operator-theoretic properties of $\mathcal{F}^\alpha_{N,T}$ on
$L^q(SG, \nu_p)$ for $1 \le q < \infty$ under $\|\alpha\|_{\mathcal{L}_\infty(SG)} < 1$. -/
theorem lpFractalOp_properties (p : SGProbVec) (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ⊤)
    {N : ℕ} (α : (Fin N → Fin 3) → (sierpinskiGasket → ℝ))
    (hα : ∀ w, MemLp (α w) ⊤ (sgSelfSimilarMeasure p))
    (hα_lt : sgLInfNorm p α < 1)
    (T : Lp ℝ q (sgSelfSimilarMeasure p) →L[ℝ] Lp ℝ q (sgSelfSimilarMeasure p)) :
    (∀ f : Lp ℝ q (sgSelfSimilarMeasure p),
      ‖lpFractalOp p q hq α hα hα_lt T f - f‖ ≤
        (sgLInfNorm p α / (1 - sgLInfNorm p α)) * ‖f - T f‖) ∧
    ((sgLInfNorm p α = 0 ∨ T = ContinuousLinearMap.id ℝ (Lp ℝ q (sgSelfSimilarMeasure p))) →
      lpFractalOp p q hq α hα hα_lt T =
        ContinuousLinearMap.id ℝ (Lp ℝ q (sgSelfSimilarMeasure p))) ∧
    (‖lpFractalOp p q hq α hα hα_lt T‖ ≤
      1 + (sgLInfNorm p α *
        ‖ContinuousLinearMap.id ℝ (Lp ℝ q (sgSelfSimilarMeasure p)) - T‖) /
        (1 - sgLInfNorm p α)) ∧
    (sgLInfNorm p α * ‖T‖ < 1 →
      (∀ f : Lp ℝ q (sgSelfSimilarMeasure p),
        ((1 - sgLInfNorm p α * ‖T‖) / (1 + sgLInfNorm p α)) * ‖f‖ ≤
          ‖lpFractalOp p q hq α hα hα_lt T f‖) ∧
      Function.Injective (lpFractalOp p q hq α hα hα_lt T)) ∧
    (sgLInfNorm p α * ‖T‖ < 1 →
      ∃ e : Lp ℝ q (sgSelfSimilarMeasure p) ≃L[ℝ] Lp ℝ q (sgSelfSimilarMeasure p),
        (e : Lp ℝ q (sgSelfSimilarMeasure p) →L[ℝ] Lp ℝ q (sgSelfSimilarMeasure p)) =
          lpFractalOp p q hq α hα hα_lt T ∧
        (1 - sgLInfNorm p α) / (1 + sgLInfNorm p α * ‖T‖) ≤
          ‖(e.symm : Lp ℝ q (sgSelfSimilarMeasure p) →L[ℝ] Lp ℝ q (sgSelfSimilarMeasure p))‖ ∧
        ‖(e.symm : Lp ℝ q (sgSelfSimilarMeasure p) →L[ℝ] Lp ℝ q (sgSelfSimilarMeasure p))‖ ≤
          (1 + sgLInfNorm p α) / (1 - sgLInfNorm p α * ‖T‖)) ∧
    ((∀ g : Lp ℝ q (sgSelfSimilarMeasure p), T g = g → lpFractalOp p q hq α hα hα_lt T g = g) ∧
      ((∃ w : Fin N → Fin 3, ∀ᵐ x ∂sgSelfSimilarMeasure p, α w x ≠ 0) →
        ∀ g : Lp ℝ q (sgSelfSimilarMeasure p), lpFractalOp p q hq α hα hα_lt T g = g → T g = g)) ∧
    ((∃ f : Lp ℝ q (sgSelfSimilarMeasure p), f ≠ 0 ∧ T f = f) →
      1 ≤ ‖lpFractalOp p q hq α hα hα_lt T‖) ∧
    (sgLInfNorm p α * ‖T‖ < 1 → ¬ IsCompactOperator (lpFractalOp p q hq α hα hα_lt T)) ∧
    (sgLInfNorm p α * ‖T‖ < 1 →
      (lpFractalOp p q hq α hα hα_lt T).IsFredholm ∧
        (lpFractalOp p q hq α hα hα_lt T).index = 0) :=
  ⟨lpFractalOp_sub_norm_le p q hq α hα hα_lt T,
    fun h ↦ h.elim (fun h₀ ↦ lpFractalOp_eq_id_of_sgLInfNorm_eq_zero p q hq α hα hα_lt h₀ T)
      (lpFractalOp_eq_id_of_eq_id p q hq α hα hα_lt),
    opNorm_lpFractalOp_le p q hq α hα hα_lt T,
    antilipschitz_and_injective_lpFractalOp p q hq α hα hα_lt T,
    fun hcT ↦ ⟨lpFractalOpEquiv p q hq α hα hα_lt T hcT,
      coe_lpFractalOpEquiv p q hq α hα hα_lt T hcT,
      le_opNorm_lpFractalOpEquiv_symm p q hq α hα hα_lt T hcT,
      opNorm_lpFractalOpEquiv_symm_le p q hq α hα hα_lt T hcT⟩,
    ⟨fun _ hg ↦ lpFractalOp_fixedPoint_of_fixedPoint p q hq α hα hα_lt T hg,
      fun hnz _ hg ↦ fixedPoint_of_lpFractalOp_fixedPoint p q hq α hα hα_lt T hnz hg⟩,
    one_le_opNorm_lpFractalOp_of_fixedPoint p q hq α hα hα_lt T,
    not_isCompactOperator_lpFractalOp p q hq α hα hα_lt T,
    isFredholm_and_index_eq_zero_lpFractalOp p q hq α hα hα_lt T⟩

end LebesgueFractalOperator

end Papers.arxiv_2508_14436
