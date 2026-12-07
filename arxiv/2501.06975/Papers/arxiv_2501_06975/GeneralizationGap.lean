module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tongseok Lim, Kyeongsik Nam, Jinwon Sohn,
   "Monotone Curve Estimation via Convex Duality", arXiv:2501.06975 (v2),
   https://arxiv.org/abs/2501.06975v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_06975.Defs
public import Papers.arxiv_2501_06975.CoveringBound
public import Papers.arxiv_2501_06975.Existence
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProductMeasure

/-!
# Empirical-to-Generalization MSE Gap Bound

Statistical generalization gap analysis for *Monotone Curve Estimation via Convex Duality*
(`arXiv:2501.06975v2`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

- Expected empirical MSE $E_n^{\mathrm{emp}}$ and generalized MSE $E_n^{\mathrm{gen}}$ for
  estimated monotone curves $\widehat{\gamma} = \gamma_{\widehat{\mathbf{f}}}$.
- Explicit generalization error constant $C'(m_1, \kappa)$ (`supp_monotone.tex:258`).
- Two-sided Hoeffding tail bound for sums of independent centered bounded random variables via
  sub-Gaussian moment generating functions, and pairwise independence from joint `Sum.elim`
  independence.
- Main generalization gap inequality
  $|E_n^{\mathrm{gen}} - E_n^{\mathrm{emp}}| \le C'(m_1, \kappa) k n^{-1/3}$
  (`MonotoneCurve.tex:658`, `supp_monotone.tex:194-260`).

## Main declarations

- `Papers.arxiv_2501_06975.empiricalMSE`, `generalizedMSE`, `genErrConst`: MSE functionals and
  the explicit generalization gap constant $C'(m_1, \kappa)$.
- `Papers.arxiv_2501_06975.genErrConst_nonneg`, `genErrConst_pos`: sign properties of
  `genErrConst`.
- `Papers.arxiv_2501_06975.hoeffding_abs_sum_le`: two-sided Hoeffding inequality for sums of
  independent centered random variables in $[-M^2, M^2]$.
- `Papers.arxiv_2501_06975.iIndepFun_pair_of_iIndepFun_sumElim`: grouping `Sum.elim X Y` into
  independent pairs `(X m, Y m)`.
- `Papers.arxiv_2501_06975.integral_sq_sub_eq_average_iid`: ghost-sample averaging identity for
  `generalizedMSE`.
- `Papers.arxiv_2501_06975.abs_generalizedMSE_sub_empiricalMSE_le`: the generalization gap bound
  $|E_n^{\mathrm{gen}} - E_n^{\mathrm{emp}}| \le C'(m_1, \kappa) k n^{-1/3}$.

## Source correspondence

- `MonotoneCurve.tex` lines 646, 655–663: `empiricalMSE`, `generalizedMSE`,
  `abs_generalizedMSE_sub_empiricalMSE_le`.
- `supp_monotone.tex` lines 194–260: `integral_sq_sub_eq_average_iid`, `hoeffding_abs_sum_le`,
  `genErrConst`, `abs_generalizedMSE_sub_empiricalMSE_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_06975

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

/-! ### Part 1: Empirical MSE, generalized MSE, and the generalization constant -/

section MSEDefs

/-- Expected empirical mean squared error
$E_n^{\mathrm{emp}} = \mathbb{E}\bigl[n^{-1} \sum_{m=1}^n
\|\gamma_{\mathbf{f}}(s(\mathbf{X}_m)) - \gamma_{\widehat{\mathbf{f}}}(s(\mathbf{X}_m))\|^2
\bigr]$. -/
def empiricalMSE {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k n : ℕ}
    (X : Fin n → Ω → EuclideanSpace ℝ (Fin k))
    (f : Fin k → ℝ → ℝ) (fHat : Ω → Fin k → ℝ → ℝ) : ℝ :=
  ∫ ω, ((n : ℝ)⁻¹ * ∑ m : Fin n,
    ‖curveFromRealTuple f (diagSum (X m ω)) -
      curveFromRealTuple (fHat ω) (diagSum (X m ω))‖ ^ 2) ∂P

@[simp]
theorem empiricalMSE_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k n : ℕ}
    (X : Fin n → Ω → EuclideanSpace ℝ (Fin k))
    (f : Fin k → ℝ → ℝ) (fHat : Ω → Fin k → ℝ → ℝ) :
    empiricalMSE P X f fHat =
      ∫ ω, ((n : ℝ)⁻¹ * ∑ m : Fin n,
        ‖curveFromRealTuple f (diagSum (X m ω)) -
          curveFromRealTuple (fHat ω) (diagSum (X m ω))‖ ^ 2) ∂P :=
  (rfl)

/-- Generalized mean squared error
$E_n^{\mathrm{gen}} = \mathbb{E}\bigl[
\|\gamma_{\mathbf{f}}(s(\mathbf{Y})) - \gamma_{\widehat{\mathbf{f}}}(s(\mathbf{Y}))\|^2
\bigr]$ on an unseen test sample $\mathbf{Y}$. -/
def generalizedMSE {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k : ℕ}
    (Y : Ω → EuclideanSpace ℝ (Fin k))
    (f : Fin k → ℝ → ℝ) (fHat : Ω → Fin k → ℝ → ℝ) : ℝ :=
  ∫ ω, ‖curveFromRealTuple f (diagSum (Y ω)) -
    curveFromRealTuple (fHat ω) (diagSum (Y ω))‖ ^ 2 ∂P

@[simp]
theorem generalizedMSE_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k : ℕ}
    (Y : Ω → EuclideanSpace ℝ (Fin k))
    (f : Fin k → ℝ → ℝ) (fHat : Ω → Fin k → ℝ → ℝ) :
    generalizedMSE P Y f fHat =
      ∫ ω, ‖curveFromRealTuple f (diagSum (Y ω)) -
        curveFromRealTuple (fHat ω) (diagSum (Y ω))‖ ^ 2 ∂P :=
  (rfl)

/-- Explicit generalization error constant $C'(m_1, \kappa)$ from `\eqref{C'}`:
$(2 m_1 + \kappa)\bigl(\sqrt{2}(2 m_1 + \kappa)(\sqrt{\pi} + \sqrt{2 \kappa \log 3 +
\log(36(2 m_1 + \kappa) + 54)}) + 4\bigr)$. -/
def genErrConst (m₁ κ : ℝ) : ℝ :=
  (2 * m₁ + κ) *
    (Real.sqrt 2 * (2 * m₁ + κ) *
      (Real.sqrt Real.pi +
        Real.sqrt (2 * κ * Real.log 3 + Real.log (36 * (2 * m₁ + κ) + 54))) + 4)

@[simp]
theorem genErrConst_def (m₁ κ : ℝ) :
    genErrConst m₁ κ =
      (2 * m₁ + κ) *
        (Real.sqrt 2 * (2 * m₁ + κ) *
          (Real.sqrt Real.pi +
            Real.sqrt (2 * κ * Real.log 3 + Real.log (36 * (2 * m₁ + κ) + 54))) + 4) :=
  (rfl)

/-- `genErrConst m₁ κ` is nonnegative whenever `m₁ ≥ 0` and `κ ≥ 0`. -/
theorem genErrConst_nonneg {m₁ κ : ℝ} (hm₁ : 0 ≤ m₁) (hκ : 0 ≤ κ) :
    0 ≤ genErrConst m₁ κ := by
  rw [genErrConst_def]
  have hM : 0 ≤ 2 * m₁ + κ := by linarith
  positivity

/-- `genErrConst m₁ κ` is strictly positive whenever `m₁ ≥ 0`, `κ ≥ 0`, and `2 * m₁ + κ > 0`. -/
theorem genErrConst_pos {m₁ κ : ℝ} (hm₁ : 0 ≤ m₁) (hκ : 0 ≤ κ) (hpos : 0 < 2 * m₁ + κ) :
    0 < genErrConst m₁ κ := by
  rw [genErrConst_def]
  have hM : 0 ≤ 2 * m₁ + κ := add_nonneg (mul_nonneg (by norm_num) hm₁) hκ
  have hlog : 0 ≤ 2 * κ * Real.log 3 + Real.log (36 * (2 * m₁ + κ) + 54) :=
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hκ) (Real.log_nonneg (by norm_num)))
      (Real.log_nonneg (by linarith))
  have hsqrt_nonneg :
      0 ≤ Real.sqrt 2 * (2 * m₁ + κ) *
        (Real.sqrt Real.pi +
          Real.sqrt (2 * κ * Real.log 3 + Real.log (36 * (2 * m₁ + κ) + 54))) :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hM)
      (add_nonneg (Real.sqrt_nonneg Real.pi) (Real.sqrt_nonneg _))
  exact mul_pos hpos (by linarith)

/-- If every ghost sample `Y m` has the same generalized MSE as `Y₀`, then `generalizedMSE`
equals the expectation of the empirical average over `Y`. -/
theorem integral_sq_sub_eq_average_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k n : ℕ} (hn : 0 < n) {Y : Fin n → Ω → EuclideanSpace ℝ (Fin k)}
    {Y₀ : Ω → EuclideanSpace ℝ (Fin k)} {f : Fin k → ℝ → ℝ} {fHat : Ω → Fin k → ℝ → ℝ}
    (hint : ∀ m, Integrable (fun ω ↦
      ‖curveFromRealTuple f (diagSum (Y m ω)) -
        curveFromRealTuple (fHat ω) (diagSum (Y m ω))‖ ^ 2) P)
    (hgen_eq : ∀ m, generalizedMSE P Y₀ f fHat = generalizedMSE P (Y m) f fHat) :
    generalizedMSE P Y₀ f fHat =
      ∫ ω, ((n : ℝ)⁻¹ * ∑ m : Fin n,
        ‖curveFromRealTuple f (diagSum (Y m ω)) -
          curveFromRealTuple (fHat ω) (diagSum (Y m ω))‖ ^ 2) ∂P := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [integral_const_mul, integral_finsetSum Finset.univ (fun m _ ↦ hint m)]
  have hsum : (∑ m : Fin n,
      ∫ ω, ‖curveFromRealTuple f (diagSum (Y m ω)) -
        curveFromRealTuple (fHat ω) (diagSum (Y m ω))‖ ^ 2 ∂P) =
      (n : ℝ) * generalizedMSE P Y₀ f fHat := by
    calc (∑ m : Fin n,
          ∫ ω, ‖curveFromRealTuple f (diagSum (Y m ω)) -
            curveFromRealTuple (fHat ω) (diagSum (Y m ω))‖ ^ 2 ∂P)
        = ∑ _m : Fin n, generalizedMSE P Y₀ f fHat :=
          Finset.sum_congr rfl fun m _ ↦ (hgen_eq m).symm
      _ = (n : ℝ) * generalizedMSE P Y₀ f fHat := by simp
  rw [hsum, inv_mul_cancel_left₀ hn_pos.ne']

end MSEDefs

/-! ### Part 2: Two-sided Hoeffding inequality and pairwise independence -/

section ProbabilityHelpers

/-- Two-sided Hoeffding tail inequality for a sum of independent centered random variables taking
values in `[-M^2, M^2]` almost surely. -/
theorem hoeffding_abs_sum_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {Z : Fin n → Ω → ℝ}
    (hindep : iIndepFun Z P) (hmeas : ∀ m, AEMeasurable (Z m) P)
    {M : ℝ} (hM : 0 < M)
    (hbdd : ∀ m, ∀ᵐ ω ∂P, Z m ω ∈ Set.Icc (-M ^ 2) (M ^ 2))
    (hmean : ∀ m, ∫ ω, Z m ω ∂P = 0)
    (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |∑ m : Fin n, Z m ω|} ≤
      2 * Real.exp (-t ^ 2 / (2 * (n : ℝ) * M ^ 4)) := by
  have hM_pos : 0 < M := hM
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hden_pos : 0 < 2 * (n : ℝ) * M ^ 4 := by positivity
  set c : ℝ≥0 := (‖M ^ 2 - (-M ^ 2)‖₊ / 2) ^ 2
  have hc_coe : (c : ℝ) = M ^ 4 := by
    have hpos : 0 ≤ M ^ 2 - (-M ^ 2) := by nlinarith [hden_pos]
    dsimp [c]
    rw [abs_of_nonneg hpos]
    ring
  have hsum_c : ((∑ _m : Fin n, c : ℝ≥0) : ℝ) = (n : ℝ) * M ^ 4 := by
    simp [hc_coe]
  have hsubG : ∀ m : Fin n, HasSubgaussianMGF (Z m) c P := fun m ↦
    hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (hmeas m) (hbdd m) (hmean m)
  have hsubG_neg : ∀ m : Fin n, HasSubgaussianMGF (fun ω ↦ -Z m ω) c P := fun m ↦
    (hsubG m).neg
  have hindep_neg : iIndepFun (fun m ω ↦ -Z m ω) P :=
    hindep.comp (fun _ x ↦ -x) (fun _ ↦ measurable_neg)
  have hpos_tail := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep
    (c := fun _ ↦ c) (s := Finset.univ) (fun m _ ↦ hsubG m) ht
  have hneg_tail := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep_neg
    (c := fun _ ↦ c) (s := Finset.univ) (fun m _ ↦ hsubG_neg m) ht
  have hpos_real : P.real {ω | t ≤ ∑ m : Fin n, Z m ω} ≤
      Real.exp (-t ^ 2 / (2 * (n : ℝ) * M ^ 4)) := by
    have h1 : P.real {ω | t ≤ ∑ m : Fin n, Z m ω} ≤
        Real.exp (-t ^ 2 / (2 * ↑(∑ _m : Fin n, c))) := hpos_tail
    rwa [hsum_c, ← mul_assoc] at h1
  have hneg_real : P.real {ω | t ≤ ∑ m : Fin n, -Z m ω} ≤
      Real.exp (-t ^ 2 / (2 * (n : ℝ) * M ^ 4)) := by
    have h1 : P.real {ω | t ≤ ∑ m : Fin n, -Z m ω} ≤
        Real.exp (-t ^ 2 / (2 * ↑(∑ _m : Fin n, c))) := hneg_tail
    rwa [hsum_c, ← mul_assoc] at h1
  have hsub : {ω | t ≤ |∑ m : Fin n, Z m ω|} ⊆
      {ω | t ≤ ∑ m : Fin n, Z m ω} ∪ {ω | t ≤ ∑ m : Fin n, -Z m ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Finset.sum_neg_distrib] at hω ⊢
    rcases le_total 0 (∑ m : Fin n, Z m ω) with hge | hle
    · left; rwa [abs_of_nonneg hge] at hω
    · right; rwa [abs_of_nonpos hle] at hω
  calc P.real {ω | t ≤ |∑ m : Fin n, Z m ω|}
      ≤ P.real ({ω | t ≤ ∑ m : Fin n, Z m ω} ∪ {ω | t ≤ ∑ m : Fin n, -Z m ω}) :=
        measureReal_mono hsub
    _ ≤ P.real {ω | t ≤ ∑ m : Fin n, Z m ω} + P.real {ω | t ≤ ∑ m : Fin n, -Z m ω} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-t ^ 2 / (2 * (n : ℝ) * M ^ 4)) +
          Real.exp (-t ^ 2 / (2 * (n : ℝ) * M ^ 4)) := add_le_add hpos_real hneg_real
    _ = 2 * Real.exp (-t ^ 2 / (2 * (n : ℝ) * M ^ 4)) := by ring

/-- Grouping a jointly independent family `Sum.elim X Y` on `Fin n ⊕ Fin n` into pairs
`m ↦ (X m, Y m)` yields an independent family of pairs. -/
theorem iIndepFun_pair_of_iIndepFun_sumElim {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {P : Measure Ω} {n : ℕ}
    {X Y : Fin n → Ω → E} (hX : ∀ m, Measurable (X m)) (hY : ∀ m, Measurable (Y m))
    (h : iIndepFun (Sum.elim X Y) P) :
    iIndepFun (fun m ω ↦ (X m ω, Y m ω)) P := by
  let π : Fin n → Set (Set Ω) := fun m ↦
    Set.image2 (fun A B : Set E ↦ X m ⁻¹' A ∩ Y m ⁻¹' B)
      {A : Set E | MeasurableSet A} {B : Set E | MeasurableSet B}
  have hpi : ∀ m, IsPiSystem (π m) := by
    intro m s₁ ⟨A₁, hA₁, B₁, hB₁, hs₁⟩ s₂ ⟨A₂, hA₂, B₂, hB₂, hs₂⟩ _
    refine ⟨A₁ ∩ A₂, hA₁.inter hA₂, B₁ ∩ B₂, hB₁.inter hB₂, ?_⟩
    rw [← hs₁, ← hs₂]
    ext ω; simp [and_assoc, and_left_comm]
  have hgen : ∀ m : Fin n,
      MeasurableSpace.comap (fun ω ↦ (X m ω, Y m ω)) inferInstance =
        MeasurableSpace.generateFrom (π m) := by
    intro m
    change MeasurableSpace.comap (fun ω ↦ (X m ω, Y m ω)) Prod.instMeasurableSpace = _
    rw [← generateFrom_prod, MeasurableSpace.comap_generateFrom]
    congr 1
    ext s
    simp only [Set.mem_image, Set.mem_image2, Set.mem_ofPred_eq, π]
    constructor
    · rintro ⟨U, ⟨A, hA, B, hB, rfl⟩, rfl⟩
      exact ⟨A, hA, B, hB, rfl⟩
    · rintro ⟨A, hA, B, hB, rfl⟩
      exact ⟨A ×ˢ B, ⟨A, hA, B, hB, rfl⟩, rfl⟩
  rw [iIndepFun_iff_iIndep]
  refine iIndepSets.iIndep (fun m ↦ ((hX m).prodMk (hY m)).comap_le) π hpi hgen ?_
  rw [iIndepSets_iff]
  intro S f hf
  choose A hA B hB hf_eq using fun m (hm : m ∈ S) ↦ hf m hm
  have hinter_eq : (⋂ m ∈ S, f m) =
      (⋂ m ∈ S, X m ⁻¹' A m (by assumption)) ∩
        (⋂ m ∈ S, Y m ⁻¹' B m (by assumption)) := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_inter_iff]
    constructor
    · intro hω
      refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
      · have := hω m hm; rw [← hf_eq m hm] at this; exact this.1
      · have := hω m hm; rw [← hf_eq m hm] at this; exact this.2
    · rintro ⟨h1, h2⟩ m hm
      rw [← hf_eq m hm]
      exact ⟨h1 m hm, h2 m hm⟩
  classical
  let gA : Fin n → Set E := fun m ↦ if hm : m ∈ S then A m hm else Set.univ
  let gB : Fin n → Set E := fun m ↦ if hm : m ∈ S then B m hm else Set.univ
  have hgA_meas : ∀ m, MeasurableSet (gA m) := fun m ↦ by
    dsimp [gA]; split_ifs with hm
    · exact hA m hm
    · exact MeasurableSet.univ
  have hgB_meas : ∀ m, MeasurableSet (gB m) := fun m ↦ by
    dsimp [gB]; split_ifs with hm
    · exact hB m hm
    · exact MeasurableSet.univ
  let S₁ : Finset (Fin n ⊕ Fin n) := S.map ⟨Sum.inl, Sum.inl_injective⟩
  let S₂ : Finset (Fin n ⊕ Fin n) := S.map ⟨Sum.inr, Sum.inr_injective⟩
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    rcases Finset.mem_map.mp hj₁ with ⟨m₁, _, rfl⟩
    rcases Finset.mem_map.mp hj₂ with ⟨m₂, _, hcontra⟩
    cases hcontra
  have hinter_sum : (⋂ m ∈ S, f m) =
      ⋂ j ∈ S₁ ∪ S₂, Sum.elim X Y j ⁻¹' Sum.elim gA gB j := by
    rw [hinter_eq]
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_union, Finset.mem_map,
      Function.Embedding.coeFn_mk, Set.mem_preimage, S₁, S₂]
    constructor
    · rintro ⟨h1, h2⟩ j (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩)
      · simpa [gA, hm] using h1 m hm
      · simpa [gB, hm] using h2 m hm
    · intro hω
      refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
      · have := hω (Sum.inl m) (Or.inl ⟨m, hm, rfl⟩)
        simpa [gA, hm] using this
      · have := hω (Sum.inr m) (Or.inr ⟨m, hm, rfl⟩)
        simpa [gB, hm] using this
  have hsets_meas : ∀ j ∈ S₁ ∪ S₂, MeasurableSet (Sum.elim gA gB j) := fun j _ ↦ by
    cases j with
    | inl m => exact hgA_meas m
    | inr m => exact hgB_meas m
  have hindep_all := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp h) (S₁ ∪ S₂) hsets_meas
  rw [hinter_sum, hindep_all, Finset.prod_union hdisj,
    Finset.prod_map, Finset.prod_map, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun m hm ↦ ?_
  have hij : (Sum.inl m : Fin n ⊕ Fin n) ≠ Sum.inr m := by simp
  have hAm : MeasurableSet (A m hm) := hA m hm
  have hBm : MeasurableSet (B m hm) := hB m hm
  have hind_pair :=
    (h.indepFun hij).measure_inter_preimage_eq_mul (A m hm) (B m hm) hAm hBm
  simp only [Sum.elim_inl, Sum.elim_inr] at hind_pair
  simp only [Function.Embedding.coeFn_mk, Sum.elim_inl, Sum.elim_inr, gA, gB, dite_eq_left hm,
    ← hf_eq m hm]
  exact hind_pair.symm

end ProbabilityHelpers

/-! ### Part 3: Generalization gap bound -/

section GeneralizationGapProof

private lemma sq_norm_curve_sub_eq_sum {k : ℕ} (f g : Fin k → ℝ → ℝ) (s : ℝ) :
    ‖curveFromRealTuple f s - curveFromRealTuple g s‖ ^ 2 =
      ∑ i : Fin k,
        (TauCeti.proximalMap (coeTuple f i) 1 s -
          TauCeti.proximalMap (coeTuple g i) 1 s) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

private lemma integrable_sq_norm_curve_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {m₀ m₁ m₂ m₃ κ : ℝ}
    {Z : Ω → EuclideanSpace ℝ (Fin k)} {f : Fin k → ℝ → ℝ} {fHat : Ω → Fin k → ℝ → ℝ}
    (hf : ∀ i : Fin k, f i ∈ admissibleClass m₀ m₁ m₂ m₃)
    (hfHat : ∀ ω, ∀ i : Fin k, fHat ω i ∈ admissibleClass m₀ m₁ m₂ m₃)
    (hZ_meas : Measurable Z)
    (hZ_supp : ∀ᵐ ω ∂P, diagSum (Z ω) ∈ Set.Icc (-κ) κ)
    (hγHat_meas : AEStronglyMeasurable
      (fun ω ↦ curveFromRealTuple (fHat ω) (diagSum (Z ω))) P) :
    Integrable (fun ω ↦
      ‖curveFromRealTuple f (diagSum (Z ω)) -
        curveFromRealTuple (fHat ω) (diagSum (Z ω))‖ ^ 2) P := by
  have hcont_curve : Continuous (curveFromRealTuple f) := by
    have hcont_pi : Continuous (fun s : ℝ ↦ fun i : Fin k ↦
        TauCeti.proximalMap (coeTuple f i) 1 s) := by
      refine continuous_pi fun i ↦ ?_
      have hcoe : coeTuple f i = fun t ↦ (f i t : EReal) := funext fun t ↦ coeTuple_def f i t
      rw [hcoe]
      exact (lipschitzWith_one_proximalMap (hf i)).continuous
    have htoLp := (PiLp.continuous_toLp 2 (fun _ : Fin k ↦ ℝ)).comp hcont_pi
    have hfn : curveFromRealTuple f =
        WithLp.toLp 2 ∘ (fun s : ℝ ↦ fun i : Fin k ↦
          TauCeti.proximalMap (coeTuple f i) 1 s) := by
      ext s i
      rw [curveFromRealTuple_apply_ofLp]
      rfl
    rwa [hfn]
  have hγ_meas : AEStronglyMeasurable (fun ω ↦ curveFromRealTuple f (diagSum (Z ω))) P :=
    (hcont_curve.comp (continuous_diagSum k)).measurable.comp hZ_meas |>.aestronglyMeasurable
  have hdiff_meas : AEStronglyMeasurable
      (fun ω ↦ ‖curveFromRealTuple f (diagSum (Z ω)) -
        curveFromRealTuple (fHat ω) (diagSum (Z ω))‖ ^ 2) P :=
    ((hγ_meas.sub hγHat_meas).norm).pow 2
  refine Integrable.of_bound hdiff_meas ((k : ℝ) * (2 * m₁ + κ) ^ 2) ?_
  filter_upwards [hZ_supp] with ω hω
  rw [Real.norm_of_nonneg (sq_nonneg _), sq_norm_curve_sub_eq_sum]
  have habs_s : |diagSum (Z ω)| ≤ κ := abs_le.mpr hω
  calc ∑ i : Fin k,
        (TauCeti.proximalMap (coeTuple f i) 1 (diagSum (Z ω)) -
          TauCeti.proximalMap (coeTuple (fHat ω) i) 1 (diagSum (Z ω))) ^ 2
      ≤ ∑ _i : Fin k, (2 * m₁ + κ) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hcoe1 : coeTuple f i = fun t ↦ (f i t : EReal) := funext fun t ↦ coeTuple_def f i t
        have hcoe2 : coeTuple (fHat ω) i = fun t ↦ (fHat ω i t : EReal) :=
          funext fun t ↦ coeTuple_def (fHat ω) i t
        have hbd : |TauCeti.proximalMap (coeTuple f i) 1 (diagSum (Z ω)) -
            TauCeti.proximalMap (coeTuple (fHat ω) i) 1 (diagSum (Z ω))| ≤ 2 * m₁ + κ := by
          rw [hcoe1, hcoe2]
          exact (abs_sub_proximalMap_le_of_mem_admissibleClass (hf i) (hfHat ω i)
            (diagSum (Z ω))).trans (by linarith)
        have hM_nn : 0 ≤ 2 * m₁ + κ := (abs_nonneg _).trans hbd
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hbd 2
    _ = (k : ℝ) * (2 * m₁ + κ) ^ 2 := by simp

private lemma ae_zero_case_M_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} {m₀ m₁ m₂ m₃ κ : ℝ} (hm₁ : 0 ≤ m₁) (hκ : 0 ≤ κ) (hM0 : 2 * m₁ + κ = 0)
    {Z : Ω → EuclideanSpace ℝ (Fin k)} {f : Fin k → ℝ → ℝ} {fHat : Ω → Fin k → ℝ → ℝ}
    (hf : ∀ i : Fin k, f i ∈ admissibleClass m₀ m₁ m₂ m₃)
    (hfHat : ∀ ω, ∀ i : Fin k, fHat ω i ∈ admissibleClass m₀ m₁ m₂ m₃)
    (hZ_supp : ∀ᵐ ω ∂P, diagSum (Z ω) ∈ Set.Icc (-κ) κ) :
    ∀ᵐ ω ∂P,
      ‖curveFromRealTuple f (diagSum (Z ω)) -
        curveFromRealTuple (fHat ω) (diagSum (Z ω))‖ ^ 2 = 0 := by
  have hm₁0 : m₁ = 0 := by linarith
  have hκ0 : κ = 0 := by linarith
  filter_upwards [hZ_supp] with ω hω
  rw [sq_norm_curve_sub_eq_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hs0 : diagSum (Z ω) = 0 := by
    rw [hκ0, neg_zero, Set.mem_Icc] at hω; linarith
  have hcoe1 : coeTuple f i = fun t ↦ (f i t : EReal) := funext fun t ↦ coeTuple_def f i t
  have hcoe2 : coeTuple (fHat ω) i = fun t ↦ (fHat ω i t : EReal) :=
    funext fun t ↦ coeTuple_def (fHat ω) i t
  have hbd : |TauCeti.proximalMap (coeTuple f i) 1 0 -
      TauCeti.proximalMap (coeTuple (fHat ω) i) 1 0| ≤ 0 := by
    rw [hcoe1, hcoe2]
    have h0 := abs_sub_proximalMap_le_of_mem_admissibleClass (hf i) (hfHat ω i) 0
    rw [hm₁0, abs_zero] at h0
    linarith
  have hzero : TauCeti.proximalMap (coeTuple f i) 1 0 -
      TauCeti.proximalMap (coeTuple (fHat ω) i) 1 0 = 0 :=
    abs_nonpos_iff.mp hbd
  rw [hs0, hzero]; norm_num

private lemma rpow_gap_algebra {M C : ℝ} {n : ℕ} (hM : 0 < M) (hC : 0 ≤ C) (hn : 0 < n) :
    M ^ 2 * Real.sqrt (2 / (n : ℝ)) *
      (Real.sqrt Real.pi + Real.sqrt (C / ((n : ℝ) ^ (-(1 : ℝ) / 3)))) +
      4 * M * ((n : ℝ) ^ (-(1 : ℝ) / 3)) ≤
      M * (Real.sqrt 2 * M * (Real.sqrt Real.pi + Real.sqrt C) + 4) *
        ((n : ℝ) ^ (-(1 : ℝ) / 3)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn_one : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set δ : ℝ := (n : ℝ) ^ (-(1 : ℝ) / 3)
  have hsqrt_2n : Real.sqrt (2 / (n : ℝ)) = Real.sqrt 2 * (n : ℝ) ^ (-(1 : ℝ) / 2) := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_eq_rpow (n : ℝ), div_eq_mul_inv,
      ← Real.rpow_neg hn_pos.le, neg_div]
  have hsqrt_div : Real.sqrt (2 / (n : ℝ)) * Real.sqrt (C / δ) =
      Real.sqrt 2 * Real.sqrt C * δ := by
    rw [hsqrt_2n, Real.sqrt_div hC, Real.sqrt_eq_rpow δ]
    have hδ_half : δ ^ ((1 : ℝ) / 2) = (n : ℝ) ^ (-(1 : ℝ) / 6) := by
      dsimp [δ]
      rw [← Real.rpow_mul hn_pos.le]
      congr 1; norm_num
    rw [hδ_half]
    have hratio : (n : ℝ) ^ (-(1 : ℝ) / 2) / (n : ℝ) ^ (-(1 : ℝ) / 6) = δ := by
      dsimp [δ]
      rw [← Real.rpow_sub hn_pos]
      congr 1; norm_num
    calc Real.sqrt 2 * (n : ℝ) ^ (-(1 : ℝ) / 2) * (Real.sqrt C / (n : ℝ) ^ (-(1 : ℝ) / 6))
        = Real.sqrt 2 * Real.sqrt C *
            ((n : ℝ) ^ (-(1 : ℝ) / 2) / (n : ℝ) ^ (-(1 : ℝ) / 6)) := by ring
      _ = Real.sqrt 2 * Real.sqrt C * δ := by rw [hratio]
  have hn_half_le : (n : ℝ) ^ (-(1 : ℝ) / 2) ≤ δ :=
    Real.rpow_le_rpow_of_exponent_le hn_one (by norm_num)
  have hpi_term : Real.sqrt (2 / (n : ℝ)) * Real.sqrt Real.pi ≤
      Real.sqrt 2 * Real.sqrt Real.pi * δ := by
    rw [hsqrt_2n]
    calc Real.sqrt 2 * (n : ℝ) ^ (-(1 : ℝ) / 2) * Real.sqrt Real.pi
        = Real.sqrt 2 * Real.sqrt Real.pi * (n : ℝ) ^ (-(1 : ℝ) / 2) := by ring
      _ ≤ Real.sqrt 2 * Real.sqrt Real.pi * δ := by
          gcongr
  have hmain : M ^ 2 * Real.sqrt (2 / (n : ℝ)) *
      (Real.sqrt Real.pi + Real.sqrt (C / δ)) ≤
      M ^ 2 * Real.sqrt 2 * (Real.sqrt Real.pi + Real.sqrt C) * δ := by
    have h1 : Real.sqrt (2 / (n : ℝ)) * (Real.sqrt Real.pi + Real.sqrt (C / δ)) ≤
        Real.sqrt 2 * (Real.sqrt Real.pi + Real.sqrt C) * δ := by
      rw [mul_add, hsqrt_div]
      linarith
    calc M ^ 2 * Real.sqrt (2 / (n : ℝ)) * (Real.sqrt Real.pi + Real.sqrt (C / δ))
        = M ^ 2 * (Real.sqrt (2 / (n : ℝ)) * (Real.sqrt Real.pi + Real.sqrt (C / δ))) := by ring
      _ ≤ M ^ 2 * (Real.sqrt 2 * (Real.sqrt Real.pi + Real.sqrt C) * δ) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg M)
      _ = M ^ 2 * Real.sqrt 2 * (Real.sqrt Real.pi + Real.sqrt C) * δ := by ring
  have hM_nn : 0 ≤ M := hM.le
  linarith [show M * (Real.sqrt 2 * M * (Real.sqrt Real.pi + Real.sqrt C) + 4) * δ =
      M ^ 2 * Real.sqrt 2 * (Real.sqrt Real.pi + Real.sqrt C) * δ + 4 * M * δ by ring]

private lemma measurable_finset_sup' {Ω ι : Type*} [MeasurableSpace Ω]
    (s : Finset ι) (hs : s.Nonempty) (F : ι → Ω → ℝ) (hF : ∀ i ∈ s, Measurable (F i)) :
    Measurable (fun ω ↦ s.sup' hs (fun i ↦ F i ω)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a t ha ih =>
      rcases t.eq_empty_or_nonempty with rfl | ht
      · simpa using hF a (Finset.mem_singleton_self a)
      · have heq : (fun ω ↦ (insert a t).sup' hs (fun i ↦ F i ω)) =
            fun ω ↦ F a ω ⊔ t.sup' ht (fun i ↦ F i ω) := by
          ext ω; exact Finset.sup'_insert ht (fun i ↦ F i ω)
        rw [heq]
        exact (hF a (Finset.mem_insert_self a t)).sup
          (ih ht (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)))

private lemma pointwise_discretization_bound {k n Nδ : ℕ} {m₀ m₁ m₂ m₃ κ δ : ℝ}
    (hκ : 0 ≤ κ) (hδ : 0 < δ) (hn : 0 < n) (hne : (Finset.univ : Finset (Fin Nδ)).Nonempty)
    {f g : Fin k → ℝ → ℝ}
    (hf : ∀ i : Fin k, f i ∈ admissibleClass m₀ m₁ m₂ m₃)
    (hg : ∀ i : Fin k, g i ∈ admissibleClass m₀ m₁ m₂ m₃)
    {w : Fin Nδ → (Set.Icc (-κ) κ →ᵇ ℝ)}
    (hw_mem : ∀ ℓ, w ℓ ∈ lipOneSet (-κ) κ (-(2 * m₁ + κ)) (2 * m₁ + κ))
    (hw_cov : ∀ φ ∈ lipOneSet (-κ) κ (-(2 * m₁ + κ)) (2 * m₁ + κ),
      ∃ ℓ : Fin Nδ, dist φ (w ℓ) ≤ δ)
    {x y : Fin n → EuclideanSpace ℝ (Fin k)}
    (hx : ∀ m, diagSum (x m) ∈ Set.Icc (-κ) κ)
    (hy : ∀ m, diagSum (y m) ∈ Set.Icc (-κ) κ) :
    let hκ_le : -κ ≤ κ := by linarith
    |(n : ℝ)⁻¹ * ∑ m : Fin n,
        (‖curveFromRealTuple f (diagSum (y m)) - curveFromRealTuple g (diagSum (y m))‖ ^ 2 -
          ‖curveFromRealTuple f (diagSum (x m)) - curveFromRealTuple g (diagSum (x m))‖ ^ 2)| ≤
      (k : ℝ) *
        ((Finset.univ.sup' hne (fun ℓ : Fin Nδ ↦
          |∑ m : Fin n,
            ((w ℓ (Set.projIcc (-κ) κ hκ_le (diagSum (y m)))) ^ 2 -
              (w ℓ (Set.projIcc (-κ) κ hκ_le (diagSum (x m)))) ^ 2)|)) / (n : ℝ) +
          4 * (2 * m₁ + κ) * δ) := by
  intro hκ_le
  set M : ℝ := 2 * m₁ + κ
  let wExt : Fin Nδ → ℝ → ℝ := fun ℓ s ↦ w ℓ (Set.projIcc (-κ) κ hκ_le s)
  let hFun : Fin Nδ → EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) → ℝ :=
    fun ℓ p ↦ (wExt ℓ (diagSum p.2)) ^ 2 - (wExt ℓ (diagSum p.1)) ^ 2
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  set Ssup : ℝ := Finset.univ.sup' hne (fun ℓ : Fin Nδ ↦ |∑ m : Fin n, hFun ℓ (x m, y m)|)
  let Δ : Fin k → ℝ → ℝ := fun i s ↦
    TauCeti.proximalMap (coeTuple f i) 1 s - TauCeti.proximalMap (coeTuple g i) 1 s
  have hrewrite :
      (∑ m : Fin n,
        (‖curveFromRealTuple f (diagSum (y m)) - curveFromRealTuple g (diagSum (y m))‖ ^ 2 -
          ‖curveFromRealTuple f (diagSum (x m)) - curveFromRealTuple g (diagSum (x m))‖ ^ 2)) =
        ∑ i : Fin k, ∑ m : Fin n,
          ((Δ i (diagSum (y m))) ^ 2 - (Δ i (diagSum (x m))) ^ 2) := by
    simp_rw [sq_norm_curve_sub_eq_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_comm
  have hcoord : ∀ i : Fin k,
      |∑ m : Fin n, ((Δ i (diagSum (y m))) ^ 2 - (Δ i (diagSum (x m))) ^ 2)| ≤
        Ssup + (n : ℝ) * (4 * M * δ) := by
    intro i
    have hcoe_f : coeTuple f i = fun t ↦ (f i t : EReal) := funext fun t ↦ coeTuple_def f i t
    have hcoe_g : coeTuple g i = fun t ↦ (g i t : EReal) := funext fun t ↦ coeTuple_def g i t
    have hf_mono : Monotone (fun s ↦ TauCeti.proximalMap (coeTuple f i) 1 s) := by
      rw [hcoe_f]; exact monotone_proximalMap_of_mem_admissibleClass (hf i)
    have hf_lip : LipschitzWith 1 (fun s ↦ TauCeti.proximalMap (coeTuple f i) 1 s) := by
      rw [hcoe_f]; exact lipschitzWith_one_proximalMap (hf i)
    have hg_mono : Monotone (fun s ↦ TauCeti.proximalMap (coeTuple g i) 1 s) := by
      rw [hcoe_g]; exact monotone_proximalMap_of_mem_admissibleClass (hg i)
    have hg_lip : LipschitzWith 1 (fun s ↦ TauCeti.proximalMap (coeTuple g i) 1 s) := by
      rw [hcoe_g]; exact lipschitzWith_one_proximalMap (hg i)
    have hΔ_lip : LipschitzWith 1 (Δ i) :=
      lipschitzWith_one_sub_of_monotone_lipschitzWith_one hf_mono hf_lip hg_mono hg_lip
    have hΔ_bd : ∀ s ∈ Set.Icc (-κ) κ, |Δ i s| ≤ M := fun s hs ↦ by
      have habs : |s| ≤ κ := abs_le.mpr hs
      have h0 : |Δ i s| ≤ 2 * m₁ + |s| := by
        dsimp [Δ]; rw [hcoe_f, hcoe_g]
        exact abs_sub_proximalMap_le_of_mem_admissibleClass (hf i) (hg i) s
      exact h0.trans (by linarith)
    have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hΔ_bd 0 ⟨by linarith, hκ⟩)
    let φ : Set.Icc (-κ) κ →ᵇ ℝ :=
      BoundedContinuousFunction.mkOfBound
        ⟨fun s : Set.Icc (-κ) κ ↦ Δ i s.1, hΔ_lip.continuous.comp continuous_subtype_val⟩
        (2 * M) (fun s t ↦ by
          rw [Real.dist_eq]
          have hs := hΔ_bd s.1 s.2
          have ht := hΔ_bd t.1 t.2
          calc |Δ i s.1 - Δ i t.1| ≤ |Δ i s.1| + |Δ i t.1| := abs_sub _ _
            _ ≤ M + M := add_le_add hs ht
            _ = 2 * M := by ring)
    have hφ_mem : φ ∈ lipOneSet (-κ) κ (-M) M := by
      rw [mem_lipOneSet_iff]
      refine ⟨fun s ↦ abs_le.mp (hΔ_bd s.1 s.2), ?_⟩
      refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
      change dist (Δ i s.1) (Δ i t.1) ≤ (1 : ℝ≥0) * dist s.1 t.1
      exact hΔ_lip.dist_le_mul s.1 t.1
    obtain ⟨ℓ, hℓ⟩ := hw_cov φ hφ_mem
    have hsq_err : ∀ s ∈ Set.Icc (-κ) κ, |(Δ i s) ^ 2 - (wExt ℓ s) ^ 2| ≤ 2 * M * δ := by
      intro s hs
      have hw_s : wExt ℓ s = w ℓ ⟨s, hs⟩ := by
        dsimp [wExt]; rw [Set.projIcc_of_mem hκ_le hs]
      have hdiff : |Δ i s - wExt ℓ s| ≤ δ := by
        rw [hw_s]
        have hd := BoundedContinuousFunction.dist_coe_le_dist (f := φ) (g := w ℓ) ⟨s, hs⟩
        rw [Real.dist_eq] at hd
        exact hd.trans hℓ
      have hw_bd : |wExt ℓ s| ≤ M := by
        rw [hw_s]; exact abs_le.mpr ((mem_lipOneSet_iff.mp (hw_mem ℓ)).1 ⟨s, hs⟩)
      have hsum_bd : |Δ i s + wExt ℓ s| ≤ 2 * M := by
        calc |Δ i s + wExt ℓ s| ≤ |Δ i s| + |wExt ℓ s| := abs_add_le _ _
          _ ≤ M + M := add_le_add (hΔ_bd s hs) hw_bd
          _ = 2 * M := by ring
      calc |(Δ i s) ^ 2 - (wExt ℓ s) ^ 2|
          = |Δ i s - wExt ℓ s| * |Δ i s + wExt ℓ s| := by
              rw [← abs_mul]; congr 1; ring
        _ ≤ δ * (2 * M) :=
            mul_le_mul hdiff hsum_bd (abs_nonneg _) hδ.le
        _ = 2 * M * δ := by ring
    have hterm_err : ∀ m : Fin n,
        |((Δ i (diagSum (y m))) ^ 2 - (Δ i (diagSum (x m))) ^ 2) - hFun ℓ (x m, y m)| ≤
          4 * M * δ := fun m ↦ by
      have heq : ((Δ i (diagSum (y m))) ^ 2 - (Δ i (diagSum (x m))) ^ 2) - hFun ℓ (x m, y m) =
          ((Δ i (diagSum (y m))) ^ 2 - (wExt ℓ (diagSum (y m))) ^ 2) -
            ((Δ i (diagSum (x m))) ^ 2 - (wExt ℓ (diagSum (x m))) ^ 2) := by
        dsimp [hFun]; ring
      rw [heq]
      calc |((Δ i (diagSum (y m))) ^ 2 - (wExt ℓ (diagSum (y m))) ^ 2) -
              ((Δ i (diagSum (x m))) ^ 2 - (wExt ℓ (diagSum (x m))) ^ 2)|
          ≤ |(Δ i (diagSum (y m))) ^ 2 - (wExt ℓ (diagSum (y m))) ^ 2| +
              |(Δ i (diagSum (x m))) ^ 2 - (wExt ℓ (diagSum (x m))) ^ 2| := abs_sub _ _
        _ ≤ 2 * M * δ + 2 * M * δ :=
            add_le_add (hsq_err _ (hy m)) (hsq_err _ (hx m))
        _ = 4 * M * δ := by ring
    have hsplit : (∑ m : Fin n, ((Δ i (diagSum (y m))) ^ 2 - (Δ i (diagSum (x m))) ^ 2)) =
        (∑ m : Fin n, hFun ℓ (x m, y m)) +
          ∑ m : Fin n,
            (((Δ i (diagSum (y m))) ^ 2 - (Δ i (diagSum (x m))) ^ 2) - hFun ℓ (x m, y m)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    have hS_le : |∑ m : Fin n, hFun ℓ (x m, y m)| ≤ Ssup :=
      Finset.le_sup' (f := fun ℓ' : Fin Nδ ↦ |∑ m : Fin n, hFun ℓ' (x m, y m)|)
        (Finset.mem_univ ℓ)
    calc |∑ m : Fin n, ((Δ i (diagSum (y m))) ^ 2 - (Δ i (diagSum (x m))) ^ 2)|
        ≤ |∑ m : Fin n, hFun ℓ (x m, y m)| +
            |∑ m : Fin n,
              (((Δ i (diagSum (y m))) ^ 2 - (Δ i (diagSum (x m))) ^ 2) - hFun ℓ (x m, y m))| := by
          rw [hsplit]; exact abs_add_le _ _
      _ ≤ Ssup + ∑ m : Fin n,
            |((Δ i (diagSum (y m))) ^ 2 - (Δ i (diagSum (x m))) ^ 2) - hFun ℓ (x m, y m)| :=
          add_le_add hS_le (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ Ssup + ∑ _m : Fin n, (4 * M * δ) :=
          add_le_add le_rfl (Finset.sum_le_sum fun m _ ↦ hterm_err m)
      _ = Ssup + (n : ℝ) * (4 * M * δ) := by simp
  rw [hrewrite, abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
  calc (n : ℝ)⁻¹ * |∑ i : Fin k, ∑ m : Fin n,
          ((Δ i (diagSum (y m))) ^ 2 - (Δ i (diagSum (x m))) ^ 2)|
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin k,
          |∑ m : Fin n, ((Δ i (diagSum (y m))) ^ 2 - (Δ i (diagSum (x m))) ^ 2)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hn_pos.le)
    _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin k, (Ssup + (n : ℝ) * (4 * M * δ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hcoord i)
          (inv_nonneg.mpr hn_pos.le)
    _ = (k : ℝ) * (Ssup / (n : ℝ) + 4 * M * δ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn_pos.ne']

private lemma abs_generalizedMSE_sub_empiricalMSE_le_of_ghost {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k n : ℕ} (hn : 0 < n)
    {m₀ m₁ m₂ m₃ κ : ℝ} (hm₁ : 0 ≤ m₁) (hκ : 0 ≤ κ)
    {X Y : Fin n → Ω → EuclideanSpace ℝ (Fin k)} {Y₀ : Ω → EuclideanSpace ℝ (Fin k)}
    {f : Fin k → ℝ → ℝ} {fHat : Ω → Fin k → ℝ → ℝ}
    (hf : ∀ i : Fin k, f i ∈ admissibleClass m₀ m₁ m₂ m₃)
    (hfHat : ∀ ω, ∀ i : Fin k, fHat ω i ∈ admissibleClass m₀ m₁ m₂ m₃)
    (hX_meas : ∀ m, Measurable (X m)) (hY_meas : ∀ m, Measurable (Y m))
    (hXY_indep : iIndepFun (fun m ω ↦ (X m ω, Y m ω)) P)
    (hXY_ident : ∀ m, IdentDistrib (X m) (Y m) P P)
    (hX_supp : ∀ m, ∀ᵐ ω ∂P, diagSum (X m ω) ∈ Set.Icc (-κ) κ)
    (hY_supp : ∀ m, ∀ᵐ ω ∂P, diagSum (Y m ω) ∈ Set.Icc (-κ) κ)
    (hγHatX_meas : ∀ m, AEStronglyMeasurable
      (fun ω ↦ curveFromRealTuple (fHat ω) (diagSum (X m ω))) P)
    (hγHatY_meas : ∀ m, AEStronglyMeasurable
      (fun ω ↦ curveFromRealTuple (fHat ω) (diagSum (Y m ω))) P)
    (hgen_eq : ∀ m, generalizedMSE P Y₀ f fHat = generalizedMSE P (Y m) f fHat) :
    |generalizedMSE P Y₀ f fHat - empiricalMSE P X f fHat| ≤
      genErrConst m₁ κ * (k : ℝ) * ((n : ℝ) ^ (-(1 : ℝ) / 3)) := by
  set M : ℝ := 2 * m₁ + κ
  have hM_nn : 0 ≤ M := by dsimp [M]; linarith
  rcases hM_nn.eq_or_lt with hM0_symm | hM_pos
  · have hM0 : 2 * m₁ + κ = 0 := hM0_symm.symm
    have hgen0 : generalizedMSE P Y₀ f fHat = 0 := by
      rw [hgen_eq ⟨0, hn⟩, generalizedMSE_def]
      exact integral_eq_zero_of_ae (ae_zero_case_M_eq_zero hm₁ hκ hM0 hf hfHat (hY_supp ⟨0, hn⟩))
    have hemp0 : empiricalMSE P X f fHat = 0 := by
      rw [empiricalMSE_def]
      have hae_all : ∀ᵐ ω ∂P, ∀ m : Fin n,
          ‖curveFromRealTuple f (diagSum (X m ω)) -
            curveFromRealTuple (fHat ω) (diagSum (X m ω))‖ ^ 2 = 0 :=
        ae_all_iff.mpr fun m ↦ ae_zero_case_M_eq_zero hm₁ hκ hM0 hf hfHat (hX_supp m)
      have hae_zero : ∀ᵐ ω ∂P,
          (n : ℝ)⁻¹ * ∑ m : Fin n,
            ‖curveFromRealTuple f (diagSum (X m ω)) -
              curveFromRealTuple (fHat ω) (diagSum (X m ω))‖ ^ 2 = 0 := by
        filter_upwards [hae_all] with ω hω
        rw [Finset.sum_eq_zero (fun m _ ↦ hω m), mul_zero]
      exact integral_eq_zero_of_ae hae_zero
    rw [hgen0, hemp0, sub_self, abs_zero, genErrConst_def, hM0]
    simp
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn_one : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set δ : ℝ := (n : ℝ) ^ (-(1 : ℝ) / 3)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hn_pos _
  have hδ_le1 : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn_one (by norm_num)
  have hκ_le : -κ ≤ κ := by linarith
  have hM_le : -M ≤ M := by linarith
  have hex := exists_fin_cover_lipOneSet hκ_le hM_le hδ_pos
  set Nδ : ℕ := (Metric.coveringNumber ⟨δ, hδ_pos.le⟩ (lipOneSet (-κ) κ (-M) M)).toNat
  obtain ⟨hN_ge1, w, hw_mem, hw_cov⟩ := hex
  have hN_pos : 0 < Nδ := Nat.lt_of_lt_of_le Nat.zero_lt_one hN_ge1
  have hne : (Finset.univ : Finset (Fin Nδ)).Nonempty :=
    ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩
  let wExt : Fin Nδ → ℝ → ℝ := fun ℓ s ↦ w ℓ (Set.projIcc (-κ) κ hκ_le s)
  have hwExt_cont : ∀ ℓ, Continuous (wExt ℓ) := fun ℓ ↦
    (w ℓ).continuous.comp continuous_projIcc
  have hwExt_bd : ∀ ℓ s, |wExt ℓ s| ≤ M := fun ℓ s ↦ by
    have hmem := (mem_lipOneSet_iff.mp (hw_mem ℓ)).1 (Set.projIcc (-κ) κ hκ_le s)
    rw [Set.mem_Icc] at hmem
    exact abs_le.mpr hmem
  let hFun : Fin Nδ → EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) → ℝ :=
    fun ℓ p ↦ (wExt ℓ (diagSum p.2)) ^ 2 - (wExt ℓ (diagSum p.1)) ^ 2
  have hhFun_cont : ∀ ℓ, Continuous (hFun ℓ) := fun ℓ ↦
    (((hwExt_cont ℓ).comp ((continuous_diagSum k).comp continuous_snd)).pow 2).sub
      (((hwExt_cont ℓ).comp ((continuous_diagSum k).comp continuous_fst)).pow 2)
  have hhFun_bdd : ∀ ℓ p, hFun ℓ p ∈ Set.Icc (-M ^ 2) (M ^ 2) := fun ℓ p ↦ by
    have h1 : (wExt ℓ (diagSum p.1)) ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hwExt_bd ℓ _) 2
    have h2 : (wExt ℓ (diagSum p.2)) ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hwExt_bd ℓ _) 2
    dsimp [hFun]
    exact ⟨by nlinarith [sq_nonneg (wExt ℓ (diagSum p.2))],
      by nlinarith [sq_nonneg (wExt ℓ (diagSum p.1))]⟩
  have hhFun_meas : ∀ ℓ m, Measurable (fun ω ↦ hFun ℓ (X m ω, Y m ω)) := fun ℓ m ↦
    (hhFun_cont ℓ).measurable.comp ((hX_meas m).prodMk (hY_meas m))
  have hhFun_mean : ∀ ℓ m, ∫ ω, hFun ℓ (X m ω, Y m ω) ∂P = 0 := fun ℓ m ↦ by
    let φ : EuclideanSpace ℝ (Fin k) → ℝ := fun x ↦ (wExt ℓ (diagSum x)) ^ 2
    have hφ_cont : Continuous φ := ((hwExt_cont ℓ).comp (continuous_diagSum k)).pow 2
    have hφ_bd : ∀ x, ‖φ x‖ ≤ M ^ 2 := fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hwExt_bd ℓ _) 2
    have hintX : Integrable (fun ω ↦ φ (X m ω)) P :=
      Integrable.of_bound (hφ_cont.measurable.comp (hX_meas m)).aestronglyMeasurable (M ^ 2)
        (Eventually.of_forall fun ω ↦ hφ_bd _)
    have hintY : Integrable (fun ω ↦ φ (Y m ω)) P :=
      Integrable.of_bound (hφ_cont.measurable.comp (hY_meas m)).aestronglyMeasurable (M ^ 2)
        (Eventually.of_forall fun ω ↦ hφ_bd _)
    have hident : IdentDistrib (fun ω ↦ φ (X m ω)) (fun ω ↦ φ (Y m ω)) P P :=
      (hXY_ident m).comp hφ_cont.measurable
    change ∫ ω, (φ (Y m ω) - φ (X m ω)) ∂P = 0
    rw [integral_sub hintY hintX, hident.integral_eq, sub_self]
  let Ssup : Ω → ℝ := fun ω ↦
    Finset.univ.sup' hne (fun ℓ : Fin Nδ ↦ |∑ m : Fin n, hFun ℓ (X m ω, Y m ω)|)
  have hSsup_meas : Measurable Ssup :=
    measurable_finset_sup' Finset.univ hne
      (fun ℓ ω ↦ |∑ m : Fin n, hFun ℓ (X m ω, Y m ω)|)
      (fun ℓ _ ↦ continuous_abs.measurable.comp
        (Finset.measurable_sum Finset.univ fun m _ ↦ hhFun_meas ℓ m))
  have hSsup_nonneg : ∀ ω, 0 ≤ Ssup ω := fun ω ↦
    (abs_nonneg _).trans
      (Finset.le_sup' (f := fun ℓ : Fin Nδ ↦ |∑ m : Fin n, hFun ℓ (X m ω, Y m ω)|)
        (Finset.mem_univ ⟨0, hN_pos⟩))
  have hSsup_int : Integrable Ssup P := by
    refine Integrable.of_bound hSsup_meas.aestronglyMeasurable ((n : ℝ) * M ^ 2)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (hSsup_nonneg ω)]
    refine Finset.sup'_le hne _ fun ℓ _ ↦ ?_
    calc |∑ m : Fin n, hFun ℓ (X m ω, Y m ω)|
        ≤ ∑ m : Fin n, |hFun ℓ (X m ω, Y m ω)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m : Fin n, M ^ 2 :=
          Finset.sum_le_sum fun m _ ↦ abs_le.mpr (hhFun_bdd ℓ (X m ω, Y m ω))
      _ = (n : ℝ) * M ^ 2 := by simp
  have hSsup_tail : ∀ t : ℝ, 0 ≤ t →
      P.real {ω | t ≤ Ssup ω} ≤
        min 1 ((2 * (Nδ : ℝ)) * Real.exp (-t ^ 2 / (2 * M ^ 4 * (n : ℝ)))) := by
    intro t ht
    refine le_min measureReal_le_one ?_
    have hsub : {ω | t ≤ Ssup ω} ⊆
        ⋃ ℓ : Fin Nδ, {ω | t ≤ |∑ m : Fin n, hFun ℓ (X m ω, Y m ω)|} := by
      intro ω hω
      obtain ⟨ℓ, _, hℓeq⟩ :=
        Finset.exists_mem_eq_sup' hne (fun ℓ : Fin Nδ ↦ |∑ m : Fin n, hFun ℓ (X m ω, Y m ω)|)
      refine Set.mem_iUnion.mpr ⟨ℓ, ?_⟩
      change t ≤ |∑ m : Fin n, hFun ℓ (X m ω, Y m ω)|
      rw [← hℓeq]
      exact hω
    have hhoeff : ∀ ℓ : Fin Nδ,
        P.real {ω | t ≤ |∑ m : Fin n, hFun ℓ (X m ω, Y m ω)|} ≤
          2 * Real.exp (-t ^ 2 / (2 * (n : ℝ) * M ^ 4)) := fun ℓ ↦
      hoeffding_abs_sum_le
        (hXY_indep.comp (fun _ ↦ hFun ℓ) (fun _ ↦ (hhFun_cont ℓ).measurable))
        (fun m ↦ (hhFun_meas ℓ m).aemeasurable) hM_pos
        (fun m ↦ Eventually.of_forall fun ω ↦ hhFun_bdd ℓ _) (hhFun_mean ℓ) hn ht
    calc P.real {ω | t ≤ Ssup ω}
        ≤ P.real (⋃ ℓ : Fin Nδ, {ω | t ≤ |∑ m : Fin n, hFun ℓ (X m ω, Y m ω)|}) :=
          measureReal_mono hsub
      _ ≤ ∑ ℓ : Fin Nδ, P.real {ω | t ≤ |∑ m : Fin n, hFun ℓ (X m ω, Y m ω)|} :=
          measureReal_iUnion_fintype_le _
      _ ≤ ∑ _ℓ : Fin Nδ, (2 * Real.exp (-t ^ 2 / (2 * (n : ℝ) * M ^ 4))) :=
          Finset.sum_le_sum fun ℓ _ ↦ hhoeff ℓ
      _ = (2 * (Nδ : ℝ)) * Real.exp (-t ^ 2 / (2 * M ^ 4 * (n : ℝ))) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring_nf
  have hE_Ssup : (∫ ω, Ssup ω ∂P) / (n : ℝ) ≤
      M ^ 2 * Real.sqrt (2 / (n : ℝ)) *
        (Real.sqrt Real.pi + Real.sqrt (Real.log (2 * (Nδ : ℝ)))) :=
    expectation_div_le_of_tail_min_exp_n hSsup_meas.aestronglyMeasurable hSsup_nonneg
      hM_pos hn hN_ge1 hSsup_tail
  have hintX : ∀ m, Integrable (fun ω ↦
      ‖curveFromRealTuple f (diagSum (X m ω)) -
        curveFromRealTuple (fHat ω) (diagSum (X m ω))‖ ^ 2) P := fun m ↦
    integrable_sq_norm_curve_sub hf hfHat (hX_meas m) (hX_supp m) (hγHatX_meas m)
  have hintY : ∀ m, Integrable (fun ω ↦
      ‖curveFromRealTuple f (diagSum (Y m ω)) -
        curveFromRealTuple (fHat ω) (diagSum (Y m ω))‖ ^ 2) P := fun m ↦
    integrable_sq_norm_curve_sub hf hfHat (hY_meas m) (hY_supp m) (hγHatY_meas m)
  let D : Ω → ℝ := fun ω ↦
    (n : ℝ)⁻¹ * ∑ m : Fin n,
      (‖curveFromRealTuple f (diagSum (Y m ω)) -
          curveFromRealTuple (fHat ω) (diagSum (Y m ω))‖ ^ 2 -
        ‖curveFromRealTuple f (diagSum (X m ω)) -
          curveFromRealTuple (fHat ω) (diagSum (X m ω))‖ ^ 2)
  have hdiff_eq : generalizedMSE P Y₀ f fHat - empiricalMSE P X f fHat = ∫ ω, D ω ∂P := by
    rw [integral_sq_sub_eq_average_iid hn hintY hgen_eq, empiricalMSE_def,
      ← integral_sub ((integrable_finsetSum _ fun m _ ↦ hintY m).const_mul _)
        ((integrable_finsetSum _ fun m _ ↦ hintX m).const_mul _)]
    congr 1; ext ω
    dsimp [D]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
  have hintD : Integrable D P := by
    have hD_eq : D = fun ω ↦
        ((n : ℝ)⁻¹ * ∑ m : Fin n,
          ‖curveFromRealTuple f (diagSum (Y m ω)) -
            curveFromRealTuple (fHat ω) (diagSum (Y m ω))‖ ^ 2) -
        ((n : ℝ)⁻¹ * ∑ m : Fin n,
          ‖curveFromRealTuple f (diagSum (X m ω)) -
            curveFromRealTuple (fHat ω) (diagSum (X m ω))‖ ^ 2) := by
      ext ω; dsimp [D]; rw [← mul_sub, ← Finset.sum_sub_distrib]
    rw [hD_eq]
    exact ((integrable_finsetSum _ fun m _ ↦ hintY m).const_mul _).sub
      ((integrable_finsetSum _ fun m _ ↦ hintX m).const_mul _)
  have hae_bound : ∀ᵐ ω ∂P, |D ω| ≤ (k : ℝ) * (Ssup ω / (n : ℝ) + 4 * M * δ) := by
    have hXY_supp : ∀ᵐ ω ∂P,
        (∀ m : Fin n, diagSum (X m ω) ∈ Set.Icc (-κ) κ) ∧
        (∀ m : Fin n, diagSum (Y m ω) ∈ Set.Icc (-κ) κ) :=
      (ae_all_iff.mpr hX_supp).and (ae_all_iff.mpr hY_supp)
    filter_upwards [hXY_supp] with ω ⟨hxω, hyω⟩
    exact pointwise_discretization_bound hκ hδ_pos hn hne hf (hfHat ω) hw_mem hw_cov hxω hyω
  have hint_rhs : Integrable (fun ω ↦ (k : ℝ) * (Ssup ω / (n : ℝ) + 4 * M * δ)) P :=
    ((hSsup_int.div_const (n : ℝ)).add (integrable_const _)).const_mul _
  have hstep1 : |generalizedMSE P Y₀ f fHat - empiricalMSE P X f fHat| ≤
      (k : ℝ) * ((∫ ω, Ssup ω ∂P) / (n : ℝ) + 4 * M * δ) := by
    rw [hdiff_eq]
    calc |∫ ω, D ω ∂P|
        ≤ ∫ ω, |D ω| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ ω, (k : ℝ) * (Ssup ω / (n : ℝ) + 4 * M * δ) ∂P :=
          integral_mono_ae hintD.abs hint_rhs hae_bound
      _ = (k : ℝ) * ((∫ ω, Ssup ω ∂P) / (n : ℝ) + 4 * M * δ) := by
          rw [integral_const_mul, integral_add (hSsup_int.div_const _) (integrable_const _),
            integral_div, integral_const, probReal_univ, one_smul]
  set C : ℝ := 2 * κ * Real.log 3 + Real.log (36 * M + 54)
  have hC_nn : 0 ≤ C := by
    dsimp [C]
    have h1 : 0 ≤ 2 * κ * Real.log 3 :=
      mul_nonneg (by linarith) (Real.log_nonneg (by norm_num))
    have h2 : 0 ≤ Real.log (36 * M + 54) := Real.log_nonneg (by linarith)
    linarith
  have hentropy : Real.log (2 * (Nδ : ℝ)) ≤ C / δ := by
    have hlog := log_two_mul_coveringNumber_lipOneSet_le hκ_le hM_le hδ_pos hδ_le1
    have hsimp : (κ - -κ) * Real.log 3 + Real.log (18 * (M - -M) + 54) = C := by
      dsimp [C]; congr 1 <;> ring_nf
    exact hlog.trans_eq (by rw [hsimp])
  have hsqrt_ent : Real.sqrt (Real.log (2 * (Nδ : ℝ))) ≤ Real.sqrt (C / δ) :=
    Real.sqrt_le_sqrt hentropy
  have hstep2 : (∫ ω, Ssup ω ∂P) / (n : ℝ) + 4 * M * δ ≤
      genErrConst m₁ κ * δ := by
    have h1 : (∫ ω, Ssup ω ∂P) / (n : ℝ) ≤
        M ^ 2 * Real.sqrt (2 / (n : ℝ)) * (Real.sqrt Real.pi + Real.sqrt (C / δ)) :=
      hE_Ssup.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hsqrt_ent) (by positivity))
    calc (∫ ω, Ssup ω ∂P) / (n : ℝ) + 4 * M * δ
        ≤ M ^ 2 * Real.sqrt (2 / (n : ℝ)) * (Real.sqrt Real.pi + Real.sqrt (C / δ)) +
            4 * M * δ := add_le_add h1 le_rfl
      _ ≤ M * (Real.sqrt 2 * M * (Real.sqrt Real.pi + Real.sqrt C) + 4) * δ :=
          rpow_gap_algebra hM_pos hC_nn hn
      _ = genErrConst m₁ κ * δ := by rw [genErrConst_def]
  calc |generalizedMSE P Y₀ f fHat - empiricalMSE P X f fHat|
      ≤ (k : ℝ) * ((∫ ω, Ssup ω ∂P) / (n : ℝ) + 4 * M * δ) := hstep1
    _ ≤ (k : ℝ) * (genErrConst m₁ κ * δ) :=
        mul_le_mul_of_nonneg_left hstep2 (Nat.cast_nonneg k)
    _ = genErrConst m₁ κ * (k : ℝ) * δ := by ring

/-- Generalization gap bound (`MonotoneCurve.tex:658`, `supp_monotone.tex:194-260`):
for i.i.d. samples $\mathbf{X}_1, \dots, \mathbf{X}_n$ identically distributed to an unseen test
point $\mathbf{Y}_0$ independent of the measurable estimator $\widehat{\mathbf{f}}$, with
$s(\mathbf{Y}_0) \in [-\kappa, \kappa]$ a.s.,
$|E_n^{\mathrm{gen}} - E_n^{\mathrm{emp}}| \le C'(m_1, \kappa) k n^{-1/3}$. -/
theorem abs_generalizedMSE_sub_empiricalMSE_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k n : ℕ} (hn : 0 < n)
    {m₀ m₁ m₂ m₃ κ : ℝ} (hm₁ : 0 ≤ m₁) (hκ : 0 ≤ κ)
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin k)} {Y₀ : Ω → EuclideanSpace ℝ (Fin k)}
    {f : Fin k → ℝ → ℝ} {fHat : Ω → AdmissibleTuple k m₀ m₁ m₂ m₃}
    (hf : ∀ i : Fin k, f i ∈ admissibleClass m₀ m₁ m₂ m₃)
    (hX_meas : ∀ m, Measurable (X m)) (hY₀_meas : Measurable Y₀)
    (hX_indep : iIndepFun X P)
    (hXY₀_ident : ∀ m, IdentDistrib (X m) Y₀ P P)
    (hY₀_supp : ∀ᵐ ω ∂P, diagSum (Y₀ ω) ∈ Set.Icc (-κ) κ)
    (hfHat_meas : Measurable fHat)
    (hfHat_indep : IndepFun fHat Y₀ P) :
    |generalizedMSE P Y₀ f (fun ω i ↦ (fHat ω i).1) -
        empiricalMSE P X f (fun ω i ↦ (fHat ω i).1)| ≤
      genErrConst m₁ κ * (k : ℝ) * ((n : ℝ) ^ (-(1 : ℝ) / 3)) := by
  let μY : Measure (EuclideanSpace ℝ (Fin k)) := P.map Y₀
  have hμY_prob : IsProbabilityMeasure μY :=
    (Measure.isProbabilityMeasure_map_iff hY₀_meas.aemeasurable).mpr inferInstance
  let Q : Measure (Fin n → EuclideanSpace ℝ (Fin k)) := Measure.pi fun _ : Fin n ↦ μY
  have hQ_prob : IsProbabilityMeasure Q := Measure.pi.instIsProbabilityMeasure _
  let Ω' := Ω × (Fin n → EuclideanSpace ℝ (Fin k))
  let P' : Measure Ω' := P.prod Q
  have hP'_prob : IsProbabilityMeasure P' :=
    @Measure.prod.instIsProbabilityMeasure _ _ _ _ P Q _ hQ_prob
  let X' : Fin n → Ω' → EuclideanSpace ℝ (Fin k) := fun m p ↦ X m p.1
  let Y' : Fin n → Ω' → EuclideanSpace ℝ (Fin k) := fun m p ↦ p.2 m
  let Y₀' : Ω' → EuclideanSpace ℝ (Fin k) := fun p ↦ Y₀ p.1
  let fHat' : Ω' → Fin k → ℝ → ℝ := fun p i ↦ (fHat p.1 i).1
  have hX'_meas : ∀ m, Measurable (X' m) := fun m ↦ (hX_meas m).comp measurable_fst
  have hY'_meas : ∀ m, Measurable (Y' m) := fun m ↦ (measurable_pi_apply m).comp measurable_snd
  have hY₀'_meas : Measurable Y₀' := hY₀_meas.comp measurable_fst
  have hfHat'_meas : Measurable (fun p : Ω' ↦ fHat p.1) := hfHat_meas.comp measurable_fst
  have hmp_fst : MeasurePreserving Prod.fst P' P := measurePreserving_fst
  have hmp_snd : MeasurePreserving Prod.snd P' Q := measurePreserving_snd
  have hmp_eval : ∀ m : Fin n, MeasurePreserving (Y' m) P' μY := fun m ↦
    (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ μY) m).comp hmp_snd
  have hS_meas : MeasurableSet {x : EuclideanSpace ℝ (Fin k) | diagSum x ∈ Set.Icc (-κ) κ} :=
    (measurable_diagSum k) measurableSet_Icc
  have hX_supp : ∀ m, ∀ᵐ ω ∂P, diagSum (X m ω) ∈ Set.Icc (-κ) κ := fun m ↦ by
    have h0 : P {ω | ¬ diagSum (Y₀ ω) ∈ Set.Icc (-κ) κ} = 0 := ae_iff.mp hY₀_supp
    have h1 : P {ω | ¬ diagSum (X m ω) ∈ Set.Icc (-κ) κ} = 0 := by
      have hpre₁ : {ω | ¬ diagSum (X m ω) ∈ Set.Icc (-κ) κ} =
          X m ⁻¹' {x | diagSum x ∈ Set.Icc (-κ) κ}ᶜ := rfl
      have hpre₂ : {ω | ¬ diagSum (Y₀ ω) ∈ Set.Icc (-κ) κ} =
          Y₀ ⁻¹' {x | diagSum x ∈ Set.Icc (-κ) κ}ᶜ := rfl
      rw [hpre₁, ← Measure.map_apply (hX_meas m) hS_meas.compl, (hXY₀_ident m).map_eq,
        Measure.map_apply hY₀_meas hS_meas.compl, ← hpre₂, h0]
    exact ae_iff.mpr h1
  have hX'_supp : ∀ m, ∀ᵐ p ∂P', diagSum (X' m p) ∈ Set.Icc (-κ) κ := fun m ↦
    hmp_fst.quasiMeasurePreserving.ae (hX_supp m)
  have hY'_supp : ∀ m, ∀ᵐ p ∂P', diagSum (Y' m p) ∈ Set.Icc (-κ) κ := fun m ↦ by
    have h0 : P {ω | ¬ diagSum (Y₀ ω) ∈ Set.Icc (-κ) κ} = 0 := ae_iff.mp hY₀_supp
    have h1 : P' {p | ¬ diagSum (Y' m p) ∈ Set.Icc (-κ) κ} = 0 := by
      have hpre₁ : {p | ¬ diagSum (Y' m p) ∈ Set.Icc (-κ) κ} =
          Y' m ⁻¹' {x | diagSum x ∈ Set.Icc (-κ) κ}ᶜ := rfl
      have hpre₂ : {ω | ¬ diagSum (Y₀ ω) ∈ Set.Icc (-κ) κ} =
          Y₀ ⁻¹' {x | diagSum x ∈ Set.Icc (-κ) κ}ᶜ := rfl
      rw [hpre₁, ← Measure.map_apply (hY'_meas m) hS_meas.compl, (hmp_eval m).map_eq,
        Measure.map_apply hY₀_meas hS_meas.compl, ← hpre₂, h0]
    exact ae_iff.mpr h1
  have hXY'_ident : ∀ m, IdentDistrib (X' m) (Y' m) P' P' := fun m ↦ by
    refine ⟨(hX'_meas m).aemeasurable, (hY'_meas m).aemeasurable, ?_⟩
    have h1 : P'.map (X' m) = P.map (X m) := by
      rw [show X' m = X m ∘ Prod.fst from rfl,
        ← Measure.map_map (hX_meas m) measurable_fst, hmp_fst.map_eq]
    rw [h1, (hXY₀_ident m).map_eq, (hmp_eval m).map_eq]
  have hY'_indep : iIndepFun (fun m (y : Fin n → EuclideanSpace ℝ (Fin k)) ↦ y m) Q :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hXY'_sum_indep : iIndepFun (Sum.elim X' Y') P' := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    let S₁ : Finset (Fin n) := S.preimage Sum.inl Sum.inl_injective.injOn
    let S₂ : Finset (Fin n) := S.preimage Sum.inr Sum.inr_injective.injOn
    let A : Set Ω := ⋂ m ∈ S₁, X m ⁻¹' sets (Sum.inl m)
    let B : Set (Fin n → EuclideanSpace ℝ (Fin k)) :=
      ⋂ m ∈ S₂, (fun y : Fin n → EuclideanSpace ℝ (Fin k) ↦ y m) ⁻¹' sets (Sum.inr m)
    have hinter : (⋂ j ∈ S, Sum.elim X' Y' j ⁻¹' sets j) = A ×ˢ B := by
      ext ⟨ω, y⟩
      rw [Set.mem_prod]
      dsimp only [A, B, S₁, S₂]
      simp only [Set.mem_iInter, Set.mem_preimage, Finset.mem_preimage]
      constructor
      · intro h
        exact ⟨fun m hm ↦ h (Sum.inl m) hm, fun m hm ↦ h (Sum.inr m) hm⟩
      · rintro ⟨hA, hB⟩ (m | m) hm
        · exact hA m hm
        · exact hB m hm
    have hP_A : P A = ∏ m ∈ S₁, P (X m ⁻¹' sets (Sum.inl m)) :=
      (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hX_indep) S₁ fun m hm ↦
        hsets (Sum.inl m) (Finset.mem_preimage.mp hm)
    have hQ_B : Q B = ∏ m ∈ S₂, Q ((fun y ↦ y m) ⁻¹' sets (Sum.inr m)) :=
      (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hY'_indep) S₂ fun m hm ↦
        hsets (Sum.inr m) (Finset.mem_preimage.mp hm)
    have hP'_left : ∀ m ∈ S₁, P (X m ⁻¹' sets (Sum.inl m)) =
        P' (Sum.elim X' Y' (Sum.inl m) ⁻¹' sets (Sum.inl m)) := fun m hm ↦ by
      have hmS := hsets (Sum.inl m) (Finset.mem_preimage.mp hm)
      rw [← hmp_fst.measure_preimage ((hX_meas m) hmS).nullMeasurableSet]; rfl
    have hP'_right : ∀ m ∈ S₂, Q ((fun y ↦ y m) ⁻¹' sets (Sum.inr m)) =
        P' (Sum.elim X' Y' (Sum.inr m) ⁻¹' sets (Sum.inr m)) := fun m hm ↦ by
      have hmS := hsets (Sum.inr m) (Finset.mem_preimage.mp hm)
      rw [← hmp_snd.measure_preimage (((measurable_pi_apply m) hmS).nullMeasurableSet)]; rfl
    have hS_split : ∏ j ∈ S, P' (Sum.elim X' Y' j ⁻¹' sets j) =
        (∏ m ∈ S₁, P' (Sum.elim X' Y' (Sum.inl m) ⁻¹' sets (Sum.inl m))) *
        (∏ m ∈ S₂, P' (Sum.elim X' Y' (Sum.inr m) ⁻¹' sets (Sum.inr m))) := by
      let T₁ := S₁.map ⟨(Sum.inl : Fin n → Fin n ⊕ Fin n), Sum.inl_injective⟩
      let T₂ := S₂.map ⟨(Sum.inr : Fin n → Fin n ⊕ Fin n), Sum.inr_injective⟩
      have hdisj : Disjoint T₁ T₂ := by
        rw [Finset.disjoint_left]
        rintro _ h1 h2
        rcases Finset.mem_map.mp h1 with ⟨m₁, _, rfl⟩
        rcases Finset.mem_map.mp h2 with ⟨m₂, _, hc⟩
        cases hc
      have hSunion : S = T₁ ∪ T₂ := by
        ext (m | m) <;> simp [T₁, T₂, S₁, S₂]
      rw [hSunion, Finset.prod_union hdisj, Finset.prod_map, Finset.prod_map]; rfl
    rw [hinter, Measure.prod_prod, hP_A, hQ_B,
      Finset.prod_congr rfl hP'_left, Finset.prod_congr rfl hP'_right, hS_split]
  have hXY'_indep : iIndepFun (fun m p ↦ (X' m p, Y' m p)) P' :=
    iIndepFun_pair_of_iIndepFun_sumElim hX'_meas hY'_meas hXY'_sum_indep
  have hγHatX'_meas : ∀ m, AEStronglyMeasurable
      (fun p ↦ curveFromRealTuple (fHat' p) (diagSum (X' m p))) P' := fun m ↦
    (measurable_curveFromRealTuple_comp _ hfHat'_meas (X' m) (hX'_meas m)).aestronglyMeasurable
  have hγHatY'_meas : ∀ m, AEStronglyMeasurable
      (fun p ↦ curveFromRealTuple (fHat' p) (diagSum (Y' m p))) P' := fun m ↦
    (measurable_curveFromRealTuple_comp _ hfHat'_meas (Y' m) (hY'_meas m)).aestronglyMeasurable
  have hgen_eq' : ∀ m, generalizedMSE P' Y₀' f fHat' = generalizedMSE P' (Y' m) f fHat' := by
    intro m
    let G : AdmissibleTuple k m₀ m₁ m₂ m₃ × EuclideanSpace ℝ (Fin k) → ℝ := fun q ↦
      ‖curveFromRealTuple f (diagSum q.2) -
        curveFromRealTuple (fun i ↦ (q.1 i).1) (diagSum q.2)‖ ^ 2
    have hcont_f : Continuous (curveFromRealTuple f) := continuous_curveFromRealTuple hf
    have hG_cont : Continuous G := by
      have h1 : Continuous (fun q : AdmissibleTuple k m₀ m₁ m₂ m₃ × EuclideanSpace ℝ (Fin k) ↦
          curveFromRealTuple f (diagSum q.2)) :=
        hcont_f.comp ((continuous_diagSum k).comp continuous_snd)
      have h2 : Continuous (fun q : AdmissibleTuple k m₀ m₁ m₂ m₃ × EuclideanSpace ℝ (Fin k) ↦
          curveFromRealTuple (fun i ↦ (q.1 i).1) (diagSum q.2)) :=
        continuous_curveFromRealTuple_eval.comp
          (continuous_fst.prodMk ((continuous_diagSum k).comp continuous_snd))
      exact ((h1.sub h2).norm).pow 2
    have hG_meas : Measurable G := hG_cont.measurable
    have hind_map : P.map (fun ω ↦ (fHat ω, Y₀ ω)) = (P.map fHat).prod μY :=
      (indepFun_iff_map_prod_eq_prod_map_map hfHat_meas.aemeasurable
        hY₀_meas.aemeasurable).mp hfHat_indep
    have hprod_map : P'.map (fun p : Ω' ↦ (fHat p.1, Y' m p)) = (P.map fHat).prod μY := by
      have h1 : (fun p : Ω' ↦ (fHat p.1, Y' m p)) =
          Prod.map fHat (fun y : Fin n → EuclideanSpace ℝ (Fin k) ↦ y m) := rfl
      rw [h1, ← Measure.map_prod_map P Q hfHat_meas (measurable_pi_apply m),
        (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ μY) m).map_eq]
    have hLHS : generalizedMSE P' Y₀' f fHat' = ∫ q, G q ∂((P.map fHat).prod μY) := by
      rw [generalizedMSE_def]
      have hcomp : (fun p : Ω' ↦
            ‖curveFromRealTuple f (diagSum (Y₀' p)) -
              curveFromRealTuple (fHat' p) (diagSum (Y₀' p))‖ ^ 2) =
          (fun ω ↦ G (fHat ω, Y₀ ω)) ∘ Prod.fst := rfl
      have hmap1 : ∫ p, ((fun ω ↦ G (fHat ω, Y₀ ω)) ∘ Prod.fst) p ∂P' =
          ∫ ω, G (fHat ω, Y₀ ω) ∂P := by
        have h := integral_map (μ := P') measurable_fst.aemeasurable
          (hG_meas.comp (hfHat_meas.prodMk hY₀_meas)).aestronglyMeasurable
        rw [hmp_fst.map_eq] at h
        exact h.symm
      have hmap2 : ∫ ω, G (fHat ω, Y₀ ω) ∂P = ∫ q, G q ∂((P.map fHat).prod μY) := by
        have h := integral_map (μ := P) (hfHat_meas.prodMk hY₀_meas).aemeasurable
          hG_meas.aestronglyMeasurable
        rw [hind_map] at h
        exact h.symm
      rw [hcomp]
      exact hmap1.trans hmap2
    have hRHS : generalizedMSE P' (Y' m) f fHat' = ∫ q, G q ∂((P.map fHat).prod μY) := by
      rw [generalizedMSE_def]
      have hcomp : (fun p : Ω' ↦
            ‖curveFromRealTuple f (diagSum (Y' m p)) -
              curveFromRealTuple (fHat' p) (diagSum (Y' m p))‖ ^ 2) =
          G ∘ (fun p : Ω' ↦ (fHat p.1, Y' m p)) := rfl
      have h := integral_map (μ := P') (hfHat'_meas.prodMk (hY'_meas m)).aemeasurable
        hG_meas.aestronglyMeasurable
      rw [hprod_map] at h
      rw [hcomp]
      exact h.symm
    exact hLHS.trans hRHS.symm
  have hmain := abs_generalizedMSE_sub_empiricalMSE_le_of_ghost (fHat := fHat') hn hm₁ hκ hf
    (fun p i ↦ (fHat p.1 i).2) hX'_meas hY'_meas hXY'_indep hXY'_ident hX'_supp hY'_supp
    hγHatX'_meas hγHatY'_meas hgen_eq'
  have hgen_fst : generalizedMSE P' Y₀' f fHat' =
      generalizedMSE P Y₀ f (fun ω i ↦ (fHat ω i).1) := by
    rw [generalizedMSE_def, generalizedMSE_def]
    have hmeas : Measurable (fun ω ↦
        ‖curveFromRealTuple f (diagSum (Y₀ ω)) -
          curveFromRealTuple (fun i ↦ (fHat ω i).1) (diagSum (Y₀ ω))‖ ^ 2) :=
      (((continuous_curveFromRealTuple hf).comp (continuous_diagSum k)).measurable.comp
        hY₀_meas |>.sub
          (measurable_curveFromRealTuple_comp _ hfHat_meas Y₀ hY₀_meas)).norm.pow_const 2
    have hcomp : (fun p : Ω' ↦
          ‖curveFromRealTuple f (diagSum (Y₀' p)) -
            curveFromRealTuple (fHat' p) (diagSum (Y₀' p))‖ ^ 2) =
        (fun ω ↦ ‖curveFromRealTuple f (diagSum (Y₀ ω)) -
          curveFromRealTuple (fun i ↦ (fHat ω i).1) (diagSum (Y₀ ω))‖ ^ 2) ∘ Prod.fst := rfl
    have h := integral_map (μ := P') measurable_fst.aemeasurable hmeas.aestronglyMeasurable
    rw [hmp_fst.map_eq] at h
    rw [hcomp]
    exact h.symm
  have hemp_fst : empiricalMSE P' X' f fHat' =
      empiricalMSE P X f (fun ω i ↦ (fHat ω i).1) := by
    rw [empiricalMSE_def, empiricalMSE_def]
    have hmeas : Measurable (fun ω ↦ (n : ℝ)⁻¹ * ∑ m : Fin n,
        ‖curveFromRealTuple f (diagSum (X m ω)) -
          curveFromRealTuple (fun i ↦ (fHat ω i).1) (diagSum (X m ω))‖ ^ 2) :=
      Measurable.const_mul (Finset.measurable_sum Finset.univ fun m _ ↦
        (((continuous_curveFromRealTuple hf).comp (continuous_diagSum k)).measurable.comp
          (hX_meas m) |>.sub
            (measurable_curveFromRealTuple_comp _ hfHat_meas (X m) (hX_meas m))).norm.pow_const 2)
        _
    have hcomp : (fun p : Ω' ↦ (n : ℝ)⁻¹ * ∑ m : Fin n,
          ‖curveFromRealTuple f (diagSum (X' m p)) -
            curveFromRealTuple (fHat' p) (diagSum (X' m p))‖ ^ 2) =
        (fun ω ↦ (n : ℝ)⁻¹ * ∑ m : Fin n,
          ‖curveFromRealTuple f (diagSum (X m ω)) -
            curveFromRealTuple (fun i ↦ (fHat ω i).1) (diagSum (X m ω))‖ ^ 2) ∘ Prod.fst := rfl
    have h := integral_map (μ := P') measurable_fst.aemeasurable hmeas.aestronglyMeasurable
    rw [hmp_fst.map_eq] at h
    rw [hcomp]
    exact h.symm
  rwa [hgen_fst, hemp_fst] at hmain

end GeneralizationGapProof

end Papers.arxiv_2501_06975
