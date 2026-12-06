module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrien Weihs, Jingmin Sun, Zecheng Zhang,
   Hayden Schaeffer, "A Deep Learning Framework for Multi-Operator Learning: Architectures and
   Approximation Theory", arXiv:2510.25379 (v1), https://arxiv.org/abs/2510.25379. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25379.Defs
public import PaperLib.Analysis.Approximation.OperatorApproximation.BranchTrunk

import PaperLib.Topology.InfiniteDimensionalManifolds.AbsoluteRetract
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Sequences

/-!
# Continuous Universal Approximation for Multi-Operator Networks

Formalizes Lemma 2.5 (finite-dimensional hat-basis approximations), Theorems 2.4 & 2.3 (Chen–Chen
ridge and single-operator UAP), and Theorem 3.4 & Corollary 4.1 (`MONet`, `ShallowMNO`, and
`MONetVect` `L^∞` universal approximation) from Adrien Weihs, Jingmin Sun, Zecheng Zhang, and
Hayden Schaeffer, *"A Deep Learning Framework for Multi-Operator Learning: Architectures and
Approximation Theory"* (`arXiv:2510.25379v1`), under standard Lean axioms.

## Source correspondence (`arXiv:2510.25379v1`)

- Lemma 2.5 `\label{lemma2}` (L447–476): `hatBasisStar`, `hatBasis`, `netApproxOp`,
  `netApproxSet`, `exists_finite_dim_approx_of_isCompact`.
- Theorem 2.4 `\label{theory_1}` (L424–430):
  `exists_uniform_ridge_approx_with_linear_coeffs` (+ `_of_strict`).
- Theorem 2.3 `\label{theory_3}` (L413–418): `exists_chenChenNet_approx` (+ `_of_strict`).
- Theorem 3.4 `\label{thm:mainResult:universalApproximationI}` (L700–707, L1485–1561):
  `exists_monet_uniform_approx`, `exists_shallowMNO_uniform_approx`.
- Corollary 4.1 `\label{theory_4c}` (L1565–1572 & Remark 3.2 L630–638):
  `exists_monetVect_uniform_approx`.
-/

public section

namespace Papers.arxiv_2510_25379

open Filter Metric PaperLib Topology

/-! ### Section 1: Finite-Dimensional Hat-Basis Approximations (Lemma 2.5) -/

/-- Unnormalized hat basis function `T_{η, j}^*(y) = max 0 (1 - dist y x₀ / η)` around `x₀`. -/
noncomputable def hatBasisStar {Ω : Type*} [PseudoMetricSpace Ω] (η : ℝ) (x₀ y : Ω) : ℝ :=
  max 0 (1 - dist y x₀ / η)

/-- Definitional unfolding of `hatBasisStar`. -/
theorem hatBasisStar_def {Ω : Type*} [PseudoMetricSpace Ω] (η : ℝ) (x₀ : Ω) :
    hatBasisStar η x₀ = fun y ↦ max 0 (1 - dist y x₀ / η) := by rfl

@[simp, grind =]
lemma hatBasisStar_apply {Ω : Type*} [PseudoMetricSpace Ω] (η : ℝ) (x₀ y : Ω) :
    hatBasisStar η x₀ y = max 0 (1 - dist y x₀ / η) := by rfl

@[fun_prop]
theorem continuous_hatBasisStar {Ω : Type*} [PseudoMetricSpace Ω] (η : ℝ) (x₀ : Ω) :
    Continuous (hatBasisStar η x₀) := by
  rw [hatBasisStar_def]
  exact continuous_const.max (continuous_const.sub ((continuous_dist.comp
    (Continuous.prodMk_left x₀)).div_const η))

theorem hatBasisStar_nonneg {Ω : Type*} [PseudoMetricSpace Ω] (η : ℝ) (x₀ y : Ω) :
    0 ≤ hatBasisStar η x₀ y := le_max_left 0 _

theorem hatBasisStar_le_one {Ω : Type*} [PseudoMetricSpace Ω] {η : ℝ} (hη : 0 < η)
    (x₀ y : Ω) : hatBasisStar η x₀ y ≤ 1 := by
  rw [hatBasisStar_apply, max_le_iff]
  exact ⟨zero_le_one, sub_le_self 1 (div_nonneg dist_nonneg hη.le)⟩

theorem hatBasisStar_pos_iff {Ω : Type*} [PseudoMetricSpace Ω] {η : ℝ} (hη : 0 < η)
    {x₀ y : Ω} : 0 < hatBasisStar η x₀ y ↔ dist y x₀ < η := by
  rw [hatBasisStar_apply, lt_max_iff]; simp [sub_pos, div_lt_one hη]

theorem hatBasisStar_eq_zero_of_le {Ω : Type*} [PseudoMetricSpace Ω] {η : ℝ} (hη : 0 < η)
    {x₀ y : Ω} (h : η ≤ dist y x₀) : hatBasisStar η x₀ y = 0 := by
  rw [hatBasisStar_apply, max_eq_left]; linarith [(one_le_div hη).mpr h]

theorem hatBasisStar_self {Ω : Type*} [PseudoMetricSpace Ω] (η : ℝ) (x₀ : Ω) :
    hatBasisStar η x₀ x₀ = 1 := by simp [hatBasisStar_apply]

theorem hatBasisStar_sum_pos {Ω : Type*} [PseudoMetricSpace Ω] {n : ℕ} {η : ℝ} (hη : 0 < η)
    {x : Fin n → Ω} (hnet : ∀ y : Ω, ∃ j, dist y (x j) < η) (y : Ω) :
    0 < ∑ l : Fin n, hatBasisStar η (x l) y := by
  obtain ⟨j, hj⟩ := hnet y
  exact lt_of_lt_of_le ((hatBasisStar_pos_iff hη).mpr hj)
    (Finset.single_le_sum (fun l _ ↦ hatBasisStar_nonneg η (x l) y) (Finset.mem_univ j))

/-- Normalized hat basis function `T_{η, j} ∈ C(Ω, ℝ)` on a strict `η`-net `x : Fin n → Ω`. -/
noncomputable def hatBasis {Ω : Type*} [PseudoMetricSpace Ω] {n : ℕ} {η : ℝ} (hη : 0 < η)
    (x : Fin n → Ω) (hnet : ∀ y : Ω, ∃ j, dist y (x j) < η) (j : Fin n) : C(Ω, ℝ) where
  toFun y := hatBasisStar η (x j) y / ∑ l : Fin n, hatBasisStar η (x l) y
  continuous_toFun :=
    (continuous_hatBasisStar η (x j)).div (by fun_prop)
      fun y ↦ (hatBasisStar_sum_pos hη hnet y).ne'

/-- Definitional function-level unfolding of `hatBasis`. -/
theorem hatBasis_def {Ω : Type*} [PseudoMetricSpace Ω] {n : ℕ} {η : ℝ} (hη : 0 < η)
    (x : Fin n → Ω) (hnet : ∀ y : Ω, ∃ j, dist y (x j) < η) (j : Fin n) :
    ⇑(hatBasis hη x hnet j) =
      fun y ↦ hatBasisStar η (x j) y / ∑ l : Fin n, hatBasisStar η (x l) y := by rfl

@[simp, grind =]
lemma hatBasis_apply {Ω : Type*} [PseudoMetricSpace Ω] {n : ℕ} {η : ℝ} (hη : 0 < η)
    (x : Fin n → Ω) (hnet : ∀ y : Ω, ∃ j, dist y (x j) < η) (j : Fin n) (y : Ω) :
    hatBasis hη x hnet j y =
      hatBasisStar η (x j) y / ∑ l : Fin n, hatBasisStar η (x l) y := by rfl

theorem hatBasis_nonneg {Ω : Type*} [PseudoMetricSpace Ω] {n : ℕ} {η : ℝ} (hη : 0 < η)
    (x : Fin n → Ω) (hnet : ∀ y : Ω, ∃ j, dist y (x j) < η) (j : Fin n) (y : Ω) :
    0 ≤ hatBasis hη x hnet j y :=
  div_nonneg (hatBasisStar_nonneg η (x j) y) (hatBasisStar_sum_pos hη hnet y).le

theorem hatBasis_le_one {Ω : Type*} [PseudoMetricSpace Ω] {n : ℕ} {η : ℝ} (hη : 0 < η)
    (x : Fin n → Ω) (hnet : ∀ y : Ω, ∃ j, dist y (x j) < η) (j : Fin n) (y : Ω) :
    hatBasis hη x hnet j y ≤ 1 :=
  div_le_one_of_le₀
    (Finset.single_le_sum (fun l _ ↦ hatBasisStar_nonneg η (x l) y) (Finset.mem_univ j))
    (hatBasisStar_sum_pos hη hnet y).le

theorem hatBasis_sum_eq_one {Ω : Type*} [PseudoMetricSpace Ω] {n : ℕ} {η : ℝ} (hη : 0 < η)
    (x : Fin n → Ω) (hnet : ∀ y : Ω, ∃ j, dist y (x j) < η) (y : Ω) :
    ∑ j : Fin n, hatBasis hη x hnet j y = 1 := by
  simp_rw [hatBasis_apply]; rw [← Finset.sum_div, div_self (hatBasisStar_sum_pos hη hnet y).ne']

theorem hatBasis_eq_zero_of_le {Ω : Type*} [PseudoMetricSpace Ω] {n : ℕ} {η : ℝ} (hη : 0 < η)
    (x : Fin n → Ω) (hnet : ∀ y : Ω, ∃ j, dist y (x j) < η) (j : Fin n) {y : Ω}
    (h : η ≤ dist y (x j)) : hatBasis hη x hnet j y = 0 := by
  rw [hatBasis_apply, hatBasisStar_eq_zero_of_le hη h, zero_div]

theorem hatBasis_apply_center {Ω : Type*} [PseudoMetricSpace Ω] {n : ℕ} {η : ℝ} (hη : 0 < η)
    (x : Fin n → Ω) (hnet : ∀ y : Ω, ∃ j, dist y (x j) < η)
    (hsep : ∀ i j, i ≠ j → η ≤ dist (x i) (x j)) (j l : Fin n) :
    hatBasis hη x hnet j (x l) = if j = l then 1 else 0 := by
  have hsum : ∑ m : Fin n, hatBasisStar η (x m) (x l) = 1 := by
    rw [Finset.sum_eq_single l]
    · exact hatBasisStar_self η (x l)
    · exact fun m _ hml ↦ hatBasisStar_eq_zero_of_le hη (by rw [dist_comm]; exact hsep m l hml)
    · exact fun h ↦ False.elim (h (Finset.mem_univ l))
  rw [hatBasis_apply, hsum, div_one]
  split_ifs with hjl
  · subst hjl; exact hatBasisStar_self η (x j)
  · exact hatBasisStar_eq_zero_of_le hη (by rw [dist_comm]; exact hsep j l hjl)

theorem linearIndependent_hatBasis {Ω : Type*} [PseudoMetricSpace Ω] {n : ℕ} {η : ℝ}
    (hη : 0 < η) (x : Fin n → Ω) (hnet : ∀ y : Ω, ∃ j, dist y (x j) < η)
    (hsep : ∀ i j, i ≠ j → η ≤ dist (x i) (x j)) :
    LinearIndependent ℝ (hatBasis hη x hnet) := by
  rw [Fintype.linearIndependent_iff]; intro c hc l
  have heval := congrArg (fun f : C(Ω, ℝ) ↦ f (x l)) hc
  simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, ContinuousMap.zero_apply] at heval
  simpa [hatBasis_apply_center hη x hnet hsep _ l] using heval

theorem finrank_span_hatBasis {Ω : Type*} [PseudoMetricSpace Ω] {n : ℕ} {η : ℝ} (hη : 0 < η)
    (x : Fin n → Ω) (hnet : ∀ y : Ω, ∃ j, dist y (x j) < η)
    (hsep : ∀ i j, i ≠ j → η ≤ dist (x i) (x j)) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range (hatBasis hη x hnet))) = n := by
  rw [finrank_span_eq_card (linearIndependent_hatBasis hη x hnet hsep), Fintype.card_fin]

/-- Finite-dimensional hat-basis approximation operator `v ↦ ∑ j, v(x_j) • T_{η, j}`. -/
noncomputable def netApproxOp {Ω : Type*} [PseudoMetricSpace Ω] [CompactSpace Ω] {n : ℕ}
    {η : ℝ} (hη : 0 < η) (x : Fin n → Ω) (hnet : ∀ y : Ω, ∃ j, dist y (x j) < η) :
    C(Ω, ℝ) →L[ℝ] C(Ω, ℝ) :=
  ∑ j : Fin n, (ContinuousMap.evalCLM ℝ (x j)).smulRight (hatBasis hη x hnet j)

/-- Definitional unfolding of `netApproxOp`. -/
theorem netApproxOp_def {Ω : Type*} [PseudoMetricSpace Ω] [CompactSpace Ω] {n : ℕ} {η : ℝ}
    (hη : 0 < η) (x : Fin n → Ω) (hnet : ∀ y : Ω, ∃ j, dist y (x j) < η) (v : C(Ω, ℝ)) :
    netApproxOp hη x hnet v = ∑ j : Fin n, v (x j) • hatBasis hη x hnet j := by
  simp [netApproxOp]

@[simp, grind =]
lemma netApproxOp_apply {Ω : Type*} [PseudoMetricSpace Ω] [CompactSpace Ω] {n : ℕ} {η : ℝ}
    (hη : 0 < η) (x : Fin n → Ω) (hnet : ∀ y : Ω, ∃ j, dist y (x j) < η) (v : C(Ω, ℝ))
    (y : Ω) :
    netApproxOp hη x hnet v y = ∑ j : Fin n, v (x j) * hatBasis hη x hnet j y := by
  rw [netApproxOp_def]; simp [ContinuousMap.coe_sum, Finset.sum_apply, smul_eq_mul]

theorem continuous_netApproxOp {Ω : Type*} [PseudoMetricSpace Ω] [CompactSpace Ω] {n : ℕ}
    {η : ℝ} (hη : 0 < η) (x : Fin n → Ω) (hnet : ∀ y : Ω, ∃ j, dist y (x j) < η) :
    Continuous (netApproxOp hη x hnet) := (netApproxOp hη x hnet).continuous

theorem netApproxOp_apply_center {Ω : Type*} [PseudoMetricSpace Ω] [CompactSpace Ω] {n : ℕ}
    {η : ℝ} (hη : 0 < η) (x : Fin n → Ω) (hnet : ∀ y : Ω, ∃ j, dist y (x j) < η)
    (hsep : ∀ i j, i ≠ j → η ≤ dist (x i) (x j)) (v : C(Ω, ℝ)) (l : Fin n) :
    netApproxOp hη x hnet v (x l) = v (x l) := by
  rw [netApproxOp_apply]; simp [hatBasis_apply_center hη x hnet hsep _ l]

theorem netApproxOp_mem_span {Ω : Type*} [PseudoMetricSpace Ω] [CompactSpace Ω] {n : ℕ}
    {η : ℝ} (hη : 0 < η) (x : Fin n → Ω) (hnet : ∀ y : Ω, ∃ j, dist y (x j) < η)
    (v : C(Ω, ℝ)) :
    netApproxOp hη x hnet v ∈ Submodule.span ℝ (Set.range (hatBasis hη x hnet)) := by
  rw [netApproxOp_def]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

theorem norm_sub_netApproxOp_lt {Ω : Type*} [PseudoMetricSpace Ω] [CompactSpace Ω] {n : ℕ}
    {η : ℝ} (hη : 0 < η) (x : Fin n → Ω) (hnet : ∀ y : Ω, ∃ j, dist y (x j) < η)
    {v : C(Ω, ℝ)} {δ : ℝ} (hδ : 0 < δ)
    (hmod : ∀ y₁ y₂ : Ω, dist y₁ y₂ < η → |v y₁ - v y₂| < δ) :
    ‖v - netApproxOp hη x hnet v‖ < δ := by
  rw [ContinuousMap.norm_lt_iff _ hδ]; intro y
  rw [ContinuousMap.sub_apply, Real.norm_eq_abs, netApproxOp_apply]
  have hsum1 : v y = ∑ j : Fin n, v y * hatBasis hη x hnet j y := by
    rw [← Finset.mul_sum, hatBasis_sum_eq_one hη x hnet y, mul_one]
  rw [hsum1, ← Finset.sum_sub_distrib]
  obtain ⟨j₀, hj₀⟩ := hnet y
  have hj₀_pos : 0 < hatBasis hη x hnet j₀ y :=
    div_pos ((hatBasisStar_pos_iff hη).mpr hj₀) (hatBasisStar_sum_pos hη hnet y)
  calc |∑ j : Fin n, (v y * hatBasis hη x hnet j y - v (x j) * hatBasis hη x hnet j y)|
      ≤ ∑ j : Fin n, |v y - v (x j)| * hatBasis hη x hnet j y := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
        rw [← sub_mul, abs_mul, abs_of_nonneg (hatBasis_nonneg hη x hnet j y)]
    _ < ∑ j : Fin n, δ * hatBasis hη x hnet j y := by
        refine Finset.sum_lt_sum (fun j _ ↦ ?_)
          ⟨j₀, Finset.mem_univ j₀, mul_lt_mul_of_pos_right (hmod y (x j₀) hj₀) hj₀_pos⟩
        by_cases hdist : dist y (x j) < η
        · exact mul_le_mul_of_nonneg_right (hmod y (x j) hdist).le (hatBasis_nonneg hη x hnet j y)
        · simp [hatBasis_eq_zero_of_le hη x hnet j (le_of_not_gt hdist)]
    _ = δ := by rw [← Finset.mul_sum, hatBasis_sum_eq_one hη x hnet y, mul_one]

/-- Image `V_η = {v_η : v ∈ V}` of `V ⊆ C(Ω, ℝ)` under `netApproxOp`. -/
noncomputable def netApproxSet {Ω : Type*} [PseudoMetricSpace Ω] [CompactSpace Ω] {n : ℕ} {η : ℝ}
    (hη : 0 < η) (x : Fin n → Ω) (hnet : ∀ y : Ω, ∃ j, dist y (x j) < η)
    (V : Set C(Ω, ℝ)) : Set C(Ω, ℝ) :=
  (netApproxOp hη x hnet) '' V

/-- Definitional unfolding of `netApproxSet`. -/
theorem netApproxSet_def {Ω : Type*} [PseudoMetricSpace Ω] [CompactSpace Ω] {n : ℕ} {η : ℝ}
    (hη : 0 < η) (x : Fin n → Ω) (hnet : ∀ y : Ω, ∃ j, dist y (x j) < η)
    (V : Set C(Ω, ℝ)) : netApproxSet hη x hnet V = (netApproxOp hη x hnet) '' V := by rfl

@[simp, grind =]
lemma mem_netApproxSet_iff {Ω : Type*} [PseudoMetricSpace Ω] [CompactSpace Ω] {n : ℕ} {η : ℝ}
    (hη : 0 < η) (x : Fin n → Ω) (hnet : ∀ y : Ω, ∃ j, dist y (x j) < η)
    (V : Set C(Ω, ℝ)) {w : C(Ω, ℝ)} :
    w ∈ netApproxSet hη x hnet V ↔ ∃ v ∈ V, netApproxOp hη x hnet v = w := by rfl

theorem isCompact_netApproxSet {Ω : Type*} [PseudoMetricSpace Ω] [CompactSpace Ω] {n : ℕ}
    {η : ℝ} (hη : 0 < η) (x : Fin n → Ω) (hnet : ∀ y : Ω, ∃ j, dist y (x j) < η)
    {V : Set C(Ω, ℝ)} (hV : IsCompact V) : IsCompact (netApproxSet hη x hnet V) :=
  hV.image (continuous_netApproxOp hη x hnet)

theorem netApproxSet_subset_span {Ω : Type*} [PseudoMetricSpace Ω] [CompactSpace Ω] {n : ℕ}
    {η : ℝ} (hη : 0 < η) (x : Fin n → Ω) (hnet : ∀ y : Ω, ∃ j, dist y (x j) < η)
    (V : Set C(Ω, ℝ)) :
    netApproxSet hη x hnet V ⊆
      (Submodule.span ℝ (Set.range (hatBasis hη x hnet)) : Set C(Ω, ℝ)) := by
  rintro _ ⟨v, _, rfl⟩; exact netApproxOp_mem_span hη x hnet v

private lemma exists_separated_strict_net {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω]
    {η : ℝ} (hη : 0 < η) :
    ∃ (n : ℕ) (x : Fin n → Ω),
      (∀ i j, i ≠ j → η ≤ dist (x i) (x j)) ∧ ∀ y : Ω, ∃ j, dist y (x j) < η := by
  classical
  obtain ⟨t, ht_fin, ht_cov⟩ :=
    Metric.totallyBounded_iff.mp (isCompact_univ (X := Ω)).totallyBounded (η / 2) (half_pos hη)
  let T : Finset Ω := ht_fin.toFinset
  let IsSep (S : Finset Ω) : Prop := ∀ a ∈ S, ∀ b ∈ S, a ≠ b → η ≤ dist a b
  have hcard_le : ∀ S : Finset Ω, IsSep S → S.card ≤ T.card := fun S hS ↦ by
    have hex : ∀ a : Ω, ∃ c ∈ T, dist a c < η / 2 := fun a ↦ by
      rcases Set.mem_iUnion₂.mp (ht_cov (Set.mem_univ a)) with ⟨c, hct, hac⟩
      exact ⟨c, ht_fin.mem_toFinset.mpr hct, Metric.mem_ball.mp hac⟩
    choose f hfT hfd using hex
    refine Finset.card_le_card_of_injOn f (fun a _ ↦ hfT a) fun a ha b hb hab ↦ ?_
    by_contra hne
    have htri : dist a b ≤ dist a (f a) + dist (f b) b := by
      simpa [hab] using dist_triangle a (f a) b
    linarith [hS a ha b hb hne, hfd a, show dist (f b) b < η / 2 by rw [dist_comm]; exact hfd b]
  let P (k : ℕ) : Prop := ∃ S : Finset Ω, IsSep S ∧ S.card = k
  let m : ℕ := Nat.findGreatest P T.card
  obtain ⟨S, hS_sep, hS_card⟩ := Nat.findGreatest_spec (P := P) (m := 0) (Nat.zero_le T.card)
    ⟨∅, fun _ h ↦ False.elim (Finset.notMem_empty _ h), rfl⟩
  have hcov : ∀ y : Ω, ∃ a ∈ S, dist y a < η := fun y ↦ by
    by_contra hno; push Not at hno
    have hy_not : y ∉ S := fun hy ↦ by linarith [hno y hy, dist_self y]
    have hS'_sep : IsSep (insert y S) := fun a ha b hb hab ↦ by
      rcases Finset.mem_insert.mp ha with rfl | haS <;>
        rcases Finset.mem_insert.mp hb with rfl | hbS
      · exact False.elim (hab rfl)
      · exact hno b hbS
      · rw [dist_comm]; exact hno a haS
      · exact hS_sep a haS b hbS hab
    have hS'_card : (insert y S).card = m + 1 := by
      rw [Finset.card_insert_of_notMem hy_not, hS_card]
    have hle : m + 1 ≤ T.card := hS'_card ▸ hcard_le _ hS'_sep
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self m) hle ⟨insert y S, hS'_sep, hS'_card⟩
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (by simp)).symm
  refine ⟨S.card, fun i ↦ (e i).1,
    fun i j hij ↦ hS_sep _ (e i).2 _ (e j).2 fun h ↦ hij (e.injective (Subtype.ext h)),
    fun y ↦ by obtain ⟨a, haS, hya⟩ := hcov y; exact ⟨e.symm ⟨a, haS⟩, by simpa using hya⟩⟩

private lemma exists_modulus_of_isCompact {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω]
    {V : Set C(Ω, ℝ)} (hV : IsCompact V) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∀ v ∈ V, ∀ x y : Ω, dist x y < η → |v x - v y| < δ := by
  classical
  rcases V.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · exact ⟨1, one_pos, fun _ h ↦ False.elim h⟩
  · obtain ⟨t, ht_fin, ht_cov⟩ :=
      Metric.totallyBounded_iff.mp hV.totallyBounded (δ / 3) (by positivity)
    let T : Finset C(Ω, ℝ) := ht_fin.toFinset
    have hT_ne : T.Nonempty := by
      obtain ⟨w, hwt, -⟩ := Set.mem_iUnion₂.mp (ht_cov hv₀)
      exact ⟨w, ht_fin.mem_toFinset.mpr hwt⟩
    have huc : ∀ w : C(Ω, ℝ), ∃ η_w > 0, ∀ x y : Ω, dist x y < η_w → |w x - w y| < δ / 3 :=
      fun w ↦ Metric.uniformContinuous_iff.mp
        (CompactSpace.uniformContinuous_of_continuous w.continuous) (δ / 3) (by positivity)
    choose η_w hη_w_pos hη_w using huc
    refine ⟨T.inf' hT_ne η_w, (Finset.lt_inf'_iff hT_ne).mpr fun w _ ↦ hη_w_pos w,
      fun v hv x y hxy ↦ ?_⟩
    obtain ⟨w, hwt, hvw⟩ := Set.mem_iUnion₂.mp (ht_cov hv)
    have hpt : ∀ z, |v z - w z| < δ / 3 := fun z ↦ by
      have hvw_norm : ‖v - w‖ < δ / 3 := by simpa [Metric.mem_ball, dist_eq_norm] using hvw
      simpa [Real.norm_eq_abs] using
        (ContinuousMap.norm_lt_iff (v - w) (by positivity)).mp hvw_norm z
    have hwx := hη_w w x y (lt_of_lt_of_le hxy (Finset.inf'_le η_w (ht_fin.mem_toFinset.mpr hwt)))
    linarith [hpt x, hpt y, abs_sub_le (v x) (w x) (v y), abs_sub_le (w x) (w y) (v y),
      abs_sub_comm (w y) (v y)]

/-- **Lemma 2.5** (`Finite-dimensional approximations of function spaces`, Chen–Chen 1995):
for any compact metric space `Ω`, compact subset `V ⊆ C(Ω, ℝ)`, and positive sequence `δ k → 0`,
there exist a strictly decreasing sequence `η k → 0` and `η_k`-separated strict `η_k`-nets
`x k : Fin (n k) → Ω` such that `V_{η_k}` is compact and spans an `n_k`-dimensional subspace,
`‖v - v_{η_k}‖ < δ k` for all `v ∈ V`, and `V* = V ∪ ⋃ k, V_{η_k}` is compact in `C(Ω, ℝ)`. -/
theorem exists_finite_dim_approx_of_isCompact {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω]
    {V : Set C(Ω, ℝ)} (hV : IsCompact V) {δ : ℕ → ℝ} (hδ_pos : ∀ k, 0 < δ k)
    (hδ_lim : Tendsto δ atTop (𝓝 0)) :
    ∃ (η : ℕ → ℝ) (hη : ∀ k, 0 < η k) (n : ℕ → ℕ) (x : ∀ k, Fin (n k) → Ω)
      (hnet : ∀ k (y : Ω), ∃ j, dist y (x k j) < η k),
      StrictAnti η ∧ Tendsto η atTop (𝓝 0) ∧
      (∀ k i j, i ≠ j → η k ≤ dist (x k i) (x k j)) ∧
      (∀ k, IsCompact (netApproxSet (hη k) (x k) (hnet k) V) ∧
        netApproxSet (hη k) (x k) (hnet k) V ⊆
          (Submodule.span ℝ (Set.range (hatBasis (hη k) (x k) (hnet k))) : Set C(Ω, ℝ)) ∧
        Module.finrank ℝ (Submodule.span ℝ (Set.range (hatBasis (hη k) (x k) (hnet k)))) = n k) ∧
      (∀ k, ∀ v ∈ V, ‖v - netApproxOp (hη k) (x k) (hnet k) v‖ < δ k) ∧
      IsCompact (V ∪ ⋃ k : ℕ, netApproxSet (hη k) (x k) (hnet k) V) := by
  classical
  have hmod_ex : ∀ k : ℕ, ∃ η₀ > 0, ∀ v ∈ V, ∀ y₁ y₂ : Ω, dist y₁ y₂ < η₀ → |v y₁ - v y₂| < δ k :=
    fun k ↦ exists_modulus_of_isCompact hV (hδ_pos k)
  choose η_raw hη_raw_pos hη_raw using hmod_ex
  let η : ℕ → ℝ := Nat.rec (motive := fun _ ↦ ℝ) (min (η_raw 0) 1)
    fun k prev ↦ min (η_raw (k + 1)) (prev / 2)
  have hη_pos : ∀ k, 0 < η k := fun k ↦ by
    induction k with
    | zero => exact lt_min (hη_raw_pos 0) one_pos
    | succ k ih => exact lt_min (hη_raw_pos (k + 1)) (half_pos ih)
  have hη_bound : ∀ k, η k ≤ (1 / 2 : ℝ) ^ k := fun k ↦ by
    induction k with
    | zero => rw [pow_zero]; exact min_le_right (η_raw 0) 1
    | succ k ih => calc η (k + 1) ≤ η k / 2 := min_le_right _ _
      _ ≤ ((1 / 2 : ℝ) ^ k) / 2 := by linarith
      _ = (1 / 2 : ℝ) ^ (k + 1) := by ring
  have hη_lim : Tendsto η atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      (fun k ↦ (hη_pos k).le) hη_bound
  have hnet_ex : ∀ k, ∃ (nk : ℕ) (xk : Fin nk → Ω),
      (∀ i j, i ≠ j → η k ≤ dist (xk i) (xk j)) ∧ ∀ y : Ω, ∃ j, dist y (xk j) < η k :=
    fun k ↦ exists_separated_strict_net (hη_pos k)
  choose n x hsep hnet using hnet_ex
  have happrox : ∀ k, ∀ v ∈ V, ‖v - netApproxOp (hη_pos k) (x k) (hnet k) v‖ < δ k :=
    fun k v hv ↦ norm_sub_netApproxOp_lt (hη_pos k) (x k) (hnet k) (hδ_pos k)
      fun y₁ y₂ hxy ↦ hη_raw k v hv y₁ y₂
        (lt_of_lt_of_le hxy (by cases k <;> exact min_le_left _ _))
  have hstar : IsCompact (V ∪ ⋃ k : ℕ, netApproxSet (hη_pos k) (x k) (hnet k) V) := by
    rw [isCompact_iff_isSeqCompact]; intro s hs
    have extract : ∀ {P : ℕ → Prop}, {i : ℕ | P i}.Infinite →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m, P (φ m) := fun hP ↦
      Filter.extraction_of_frequently_atTop
        (Nat.cofinite_eq_atTop ▸ Set.infinite_iff_frequently_cofinite.mp hP)
    by_cases hV_inf : {i : ℕ | s i ∈ V}.Infinite
    · obtain ⟨φ, hφ_mono, hφ_mem⟩ := extract hV_inf
      obtain ⟨v, hv, ψ, hψ_mono, hψ_lim⟩ := (isCompact_iff_isSeqCompact.mp hV) (fun m ↦ hφ_mem m)
      exact ⟨v, Set.mem_union_left _ hv, φ ∘ ψ, hφ_mono.comp hψ_mono, hψ_lim⟩
    · have hU_inf :
          {i : ℕ | s i ∈ ⋃ k : ℕ, netApproxSet (hη_pos k) (x k) (hnet k) V}.Infinite :=
        (Set.infinite_univ.sdiff (Set.not_infinite.mp hV_inf)).mono fun i hi ↦
          (hs i).elim (fun h ↦ False.elim (((Set.mem_sdiff _).mp hi).2 h)) id
      obtain ⟨φ, hφ_mono, hφ_mem⟩ := extract hU_inf
      have hex_kv : ∀ m : ℕ, ∃ k : ℕ, ∃ v ∈ V, netApproxOp (hη_pos k) (x k) (hnet k) v = s (φ m) :=
        fun m ↦ by simpa [netApproxSet] using Set.mem_iUnion.mp (hφ_mem m)
      choose k v hvV hv_eq using hex_kv
      by_cases hk_inf : ∃ k₀ : ℕ, {m : ℕ | k m = k₀}.Infinite
      · obtain ⟨k₀, hk₀⟩ := hk_inf
        obtain ⟨ψ, hψ_mono, hψ_eq⟩ := extract hk₀
        obtain ⟨w, hw, ρ, hρ_mono, hρ_lim⟩ :=
          (isCompact_iff_isSeqCompact.mp (isCompact_netApproxSet (hη_pos k₀) (x k₀) (hnet k₀) hV))
            fun m ↦ ⟨v (ψ m), hvV (ψ m), by have hkeq : k (ψ m) = k₀ := hψ_eq m; rw [← hkeq, hv_eq]⟩
        exact ⟨w, Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨k₀, hw⟩),
          φ ∘ ψ ∘ ρ, hφ_mono.comp (hψ_mono.comp hρ_mono), hρ_lim⟩
      · push Not at hk_inf
        have hk_lim : Tendsto k atTop atTop := tendsto_atTop_atTop.mpr fun B ↦ by
          obtain ⟨M, hM⟩ := ((Finset.finite_toSet (Finset.range B)).biUnion
            fun j _ ↦ hk_inf j).bddAbove
          refine ⟨M + 1, fun m hm ↦ ?_⟩; by_contra hlt; push Not at hlt
          exact absurd (hM (Set.mem_biUnion (Finset.mem_range.mpr hlt) rfl)) (by omega)
        obtain ⟨vLim, hvLim, ψ, hψ_mono, hψ_lim⟩ := (isCompact_iff_isSeqCompact.mp hV) hvV
        have hdist_lim : Tendsto (fun m ↦ dist (s (φ (ψ m))) (v (ψ m))) atTop (𝓝 0) :=
          tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
            (hδ_lim.comp (hk_lim.comp hψ_mono.tendsto_atTop)) (fun _ ↦ dist_nonneg) fun m ↦ by
              rw [← hv_eq (ψ m), dist_comm, dist_eq_norm]
              exact (happrox (k (ψ m)) (v (ψ m)) (hvV (ψ m))).le
        have hlim : Tendsto (fun m ↦ s (φ (ψ m))) atTop (𝓝 vLim) := by
          rw [tendsto_iff_dist_tendsto_zero]
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
            (by simpa using hdist_lim.add (tendsto_iff_dist_tendsto_zero.mp hψ_lim))
            (fun _ ↦ dist_nonneg) fun m ↦ dist_triangle _ (v (ψ m)) vLim
        exact ⟨vLim, Set.mem_union_left _ hvLim, φ ∘ ψ, hφ_mono.comp hψ_mono, hlim⟩
  exact ⟨η, hη_pos, n, x, hnet,
    strictAnti_nat_of_succ_lt fun k ↦ (min_le_right _ _).trans_lt (half_lt_self (hη_pos k)),
    hη_lim, hsep, fun k ↦ ⟨isCompact_netApproxSet (hη_pos k) (x k) (hnet k) hV,
      netApproxSet_subset_span (hη_pos k) (x k) (hnet k) V,
      finrank_span_hatBasis (hη_pos k) (x k) (hnet k) (hsep k)⟩, happrox, hstar⟩


/-! ### Section 2: Uniform Ridge Approximation and Chen–Chen UAP (Theorems 2.4 & 2.3) -/

private lemma exists_grouped_ridge_approx {σ : ℝ → ℝ} (hσ : Real.IsTauberWiener σ)
    {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω)
    {V : Set C(Ω, ℝ)} (hV : IsCompact V) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (pts : Fin n → Ω) (M : Fin n → ℕ)
      (a θ : ∀ j : Fin n, Fin (M j) → ℝ)
      (ω : ∀ j : Fin n, Fin (M j) → EuclideanSpace ℝ (Fin d)),
      (Ω.Nonempty → 0 < n) ∧ (∀ j, 0 < M j) ∧
      (∀ f ∈ V, ∀ x : Ω,
        |f x - ∑ j : Fin n, f (pts j) *
          ∑ m : Fin (M j), a j m *
            σ (inner ℝ (ω j m) (x : EuclideanSpace ℝ (Fin d)) + θ j m)| < ε) ∧
      (∀ j : Fin n, ∀ x : Ω,
        |∑ m : Fin (M j), a j m *
          σ (inner ℝ (ω j m) (x : EuclideanSpace ℝ (Fin d)) + θ j m)| ≤ 2) := by
  classical
  have : CompactSpace Ω := isCompact_iff_compactSpace.mp hΩ
  let δ : ℕ → ℝ := fun k ↦ (ε / 2) / ((k : ℝ) + 1)
  have hδ_pos : ∀ k, 0 < δ k := fun k ↦ by dsimp [δ]; positivity
  obtain ⟨η, hη, n_seq, x_seq, hnet, -, -, -, -, happrox, -⟩ :=
    exists_finite_dim_approx_of_isCompact hV hδ_pos
      (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  let n : ℕ := n_seq 0
  let pts : Fin n → Ω := x_seq 0
  have hne_pos : Ω.Nonempty → 0 < n := fun ⟨y, hy⟩ ↦ by
    obtain ⟨j, -⟩ := hnet 0 ⟨y, hy⟩; exact Fin.pos j
  rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
  · refine ⟨n, pts, fun _ ↦ 1, fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0,
      hne_pos, fun _ ↦ one_pos, fun f hf x ↦ ?_, fun j ↦ Fin.elim0 (hn0 ▸ j)⟩
    have h0 : netApproxOp (hη 0) pts (hnet 0) f x = 0 := by
      rw [netApproxOp_apply]; exact Finset.sum_eq_zero fun j _ ↦ Fin.elim0 (hn0 ▸ j)
    have hsum0 : (∑ j : Fin n, f (pts j) * ∑ m : Fin 1, (0 : ℝ) *
        σ (inner ℝ (0 : EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) + 0)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ Fin.elim0 (hn0 ▸ j)
    have hpt : |f x| ≤ ‖f - netApproxOp (hη 0) pts (hnet 0) f‖ := by
      simpa [h0, Real.norm_eq_abs] using
        ContinuousMap.norm_coe_le_norm (f - netApproxOp (hη 0) pts (hnet 0) f) x
    rw [hsum0, sub_zero]; linarith [happrox 0 f hf, show δ 0 = ε / 2 by simp [δ]]
  · obtain ⟨B₀, hB₀⟩ := hV.isBounded.subset_closedBall (0 : C(Ω, ℝ))
    let B : ℝ := max 1 B₀
    have hB_pos : 0 < B := lt_of_lt_of_le one_pos (le_max_left 1 B₀)
    have hf_bdd : ∀ f ∈ V, ∀ y : Ω, |f y| ≤ B := fun f hf y ↦
      (by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f y : |f y| ≤ ‖f‖).trans
        ((by simpa [Metric.mem_closedBall, dist_zero_right] using hB₀ hf : ‖f‖ ≤ B₀).trans
          (le_max_right 1 B₀))
    let δ_r : ℝ := min 1 ((ε / 2) / ((n : ℝ) * B))
    have hδ_r : 0 < δ_r :=
      lt_min one_pos (div_pos (half_pos hε) (mul_pos (Nat.cast_pos.mpr hn_pos) hB_pos))
    have hridge_ex : ∀ j : Fin n, ∃ (M_j : ℕ) (_ : 0 < M_j) (a_j θ_j : Fin M_j → ℝ)
        (ω_j : Fin M_j → EuclideanSpace ℝ (Fin d)), ∀ x : Ω, |hatBasis (hη 0) pts (hnet 0) j x -
          ∑ m : Fin M_j, a_j m * σ (inner ℝ (ω_j m) (x : EuclideanSpace ℝ (Fin d)) + θ_j m)| <
          δ_r := fun j ↦ by
      obtain ⟨M_j, hM_j, a_j, θ_j, ω_j, hpt, -, -⟩ :=
        hσ.exists_euclidean_ridge_approx hΩ (hatBasis (hη 0) pts (hnet 0) j) hδ_r
      exact ⟨M_j, hM_j, a_j, θ_j, ω_j, hpt⟩
    choose M hM a θ ω hridge using hridge_ex
    refine ⟨n, pts, M, a, θ, ω, hne_pos, hM, fun f hf x ↦ ?_, fun j x ↦ ?_⟩
    · have h1 : |f x - netApproxOp (hη 0) pts (hnet 0) f x| < ε / 2 := by
        have hpt : |f x - netApproxOp (hη 0) pts (hnet 0) f x| ≤
            ‖f - netApproxOp (hη 0) pts (hnet 0) f‖ := by
          simpa [Real.norm_eq_abs] using
            ContinuousMap.norm_coe_le_norm (f - netApproxOp (hη 0) pts (hnet 0) f) x
        linarith [happrox 0 f hf, show δ 0 = ε / 2 by simp [δ]]
      have h2 : |netApproxOp (hη 0) pts (hnet 0) f x - ∑ j : Fin n, f (pts j) *
          ∑ m : Fin (M j), a j m * σ (inner ℝ (ω j m) (x : EuclideanSpace ℝ (Fin d)) + θ j m)| ≤
          ε / 2 := by
        rw [netApproxOp_apply, ← Finset.sum_sub_distrib]
        calc |∑ j : Fin n, (f (pts j) * hatBasis (hη 0) pts (hnet 0) j x - f (pts j) *
                ∑ m : Fin (M j), a j m *
                  σ (inner ℝ (ω j m) (x : EuclideanSpace ℝ (Fin d)) + θ j m))|
            ≤ ∑ j : Fin n, |f (pts j)| * |hatBasis (hη 0) pts (hnet 0) j x -
                ∑ m : Fin (M j), a j m *
                  σ (inner ℝ (ω j m) (x : EuclideanSpace ℝ (Fin d)) + θ j m)| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
              rw [← mul_sub, abs_mul]
          _ ≤ ∑ _j : Fin n, B * ((ε / 2) / ((n : ℝ) * B)) := by
              gcongr with j; exacts [hf_bdd f hf (pts j), (hridge j x).le.trans (min_le_right _ _)]
          _ = ε / 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
      linarith [abs_sub_le (f x) (netApproxOp (hη 0) pts (hnet 0) f x)
        (∑ j : Fin n, f (pts j) * ∑ m : Fin (M j), a j m *
          σ (inner ℝ (ω j m) (x : EuclideanSpace ℝ (Fin d)) + θ j m))]
    · have h3 : |∑ m : Fin (M j), a j m *
            σ (inner ℝ (ω j m) (x : EuclideanSpace ℝ (Fin d)) + θ j m) -
          hatBasis (hη 0) pts (hnet 0) j x| ≤ 1 := by
        rw [abs_sub_comm]; exact (hridge j x).le.trans (min_le_left _ _)
      have htri := abs_sub_le (∑ m : Fin (M j), a j m *
          σ (inner ℝ (ω j m) (x : EuclideanSpace ℝ (Fin d)) + θ j m))
        (hatBasis (hη 0) pts (hnet 0) j x) 0
      simp_rw [sub_zero, abs_of_nonneg (hatBasis_nonneg (hη 0) pts (hnet 0) j x)] at htri
      linarith [hatBasis_le_one (hη 0) pts (hnet 0) j x]

/-- **Theorem 2.4** (`Universal Approximation for Functions`, Chen–Chen 1995):
any Tauber–Wiener activation `σ` uniformly approximates every compact family `U ⊆ C(Ω_U, ℝ)`
on compact `Ω_U ⊆ ℝ^d` using shared frequencies `ω_i`, biases `θ_i`, and continuous linear
coeff functionals `c_i : C(Ω_U, ℝ) →L[ℝ] ℝ`. -/
theorem exists_uniform_ridge_approx_with_linear_coeffs {σ : ℝ → ℝ}
    (hσ : Real.IsTauberWiener σ) {d : ℕ} {Ω_U : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_U : IsCompact Ω_U) {U : Set C(Ω_U, ℝ)} (hU : IsCompact U) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (θ : Fin N → ℝ) (ω : Fin N → EuclideanSpace ℝ (Fin d))
      (c : Fin N → (C(Ω_U, ℝ) →L[ℝ] ℝ)),
      ∀ f ∈ U, ∀ x : Ω_U,
        |f x - ∑ i : Fin N, c i f * σ (inner ℝ (ω i) (x : EuclideanSpace ℝ (Fin d)) + θ i)| <
          ε := by
  classical
  have : CompactSpace Ω_U := isCompact_iff_compactSpace.mp hΩ_U
  obtain ⟨n, pts, M, a, θ, ω, -, -, happrox, -⟩ := exists_grouped_ridge_approx hσ hΩ_U hU hε
  let Idx := Σ j : Fin n, Fin (M j)
  let N : ℕ := Fintype.card Idx
  let e : Fin N ≃ Idx := (Fintype.equivFin Idx).symm
  refine ⟨N, fun i ↦ θ (e i).1 (e i).2, fun i ↦ ω (e i).1 (e i).2,
    fun i ↦ a (e i).1 (e i).2 • ContinuousMap.evalCLM ℝ (pts (e i).1), fun f hf x ↦ ?_⟩
  have heq : (∑ i : Fin N,
      (a (e i).1 (e i).2 • ContinuousMap.evalCLM ℝ (pts (e i).1)) f *
        σ (inner ℝ (ω (e i).1 (e i).2) (x : EuclideanSpace ℝ (Fin d)) + θ (e i).1 (e i).2)) =
      ∑ j : Fin n, f (pts j) * ∑ m : Fin (M j), a j m *
        σ (inner ℝ (ω j m) (x : EuclideanSpace ℝ (Fin d)) + θ j m) := by
    rw [Fintype.sum_equiv e _ (fun p ↦ a p.1 p.2 * f (pts p.1) *
        σ (inner ℝ (ω p.1 p.2) (x : EuclideanSpace ℝ (Fin d)) + θ p.1 p.2))
      (fun i ↦ by simp [ContinuousMap.evalCLM_apply, smul_eq_mul]), Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [heq]; exact happrox f hf x

/-- Corollary of Theorem 2.4 under `IsStrictTauberWiener`. -/
theorem exists_uniform_ridge_approx_with_linear_coeffs_of_strict {σ : ℝ → ℝ}
    (hσ : IsStrictTauberWiener σ) {d : ℕ} {Ω_U : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_U : IsCompact Ω_U) {U : Set C(Ω_U, ℝ)} (hU : IsCompact U) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (θ : Fin N → ℝ) (ω : Fin N → EuclideanSpace ℝ (Fin d))
      (c : Fin N → (C(Ω_U, ℝ) →L[ℝ] ℝ)),
      ∀ f ∈ U, ∀ x : Ω_U,
        |f x - ∑ i : Fin N, c i f * σ (inner ℝ (ω i) (x : EuclideanSpace ℝ (Fin d)) + θ i)| <
          ε :=
  exists_uniform_ridge_approx_with_linear_coeffs
    (isStrictTauberWiener_iff_isTauberWiener.mp hσ) hΩ_U hU hε

/-- **Theorem 2.3** (`Universal Approximation Theorem for Single Operator`, Chen–Chen 1995):
for any Tauber–Wiener activation `σ`, compact `Ω_U ⊆ E_U`, compact `U ⊆ C(Ω_U, ℝ)`, compact
`Ω_V ⊆ ℝ^d`, and continuous `G : U → C(Ω_V, ℝ)`, there exists a `ChenChenNet` uniformly
approximating `G` within `ε` (both pointwise and in `sSup`). -/
theorem exists_chenChenNet_approx {σ : ℝ → ℝ} (hσ : Real.IsTauberWiener σ)
    {E_U : Type*} [TopologicalSpace E_U]
    {Ω_U : Set E_U} {U : Set C(Ω_U, ℝ)} (hU : IsCompact U)
    {d : ℕ} {Ω_V : Set (EuclideanSpace ℝ (Fin d))} (hΩ_V : IsCompact Ω_V)
    {G : U → C(Ω_V, ℝ)} (hG : Continuous G) {ε : ℝ} (hε : 0 < ε) :
    ∃ net : ChenChenNet Ω_U d,
      0 < net.nWidth ∧ 0 < net.pTrunk ∧
      (∀ (u : U) (x : Ω_V),
        |G u x - net.eval σ u.1 (x : EuclideanSpace ℝ (Fin d))| < ε) ∧
      BddAbove (Set.range fun ux : U × Ω_V ↦
        |G ux.1 ux.2 - net.eval σ ux.1.1 (ux.2 : EuclideanSpace ℝ (Fin d))|) ∧
      sSup (Set.range fun ux : U × Ω_V ↦
        |G ux.1 ux.2 - net.eval σ ux.1.1 (ux.2 : EuclideanSpace ℝ (Fin d))|) < ε := by
  obtain ⟨M, N, K, hM, hK, c, ζ, θ, ξ, ω, y, hpt, hbdd, hsup⟩ :=
    hσ.exists_operator_approx hΩ_V hU hG hε
  refine ⟨⟨N, M, K, c, ζ, θ, ξ, ω, y⟩, hM, hK, ?_⟩
  simpa only [ChenChenNet.eval_apply] using ⟨hpt, hbdd, hsup⟩

/-- Corollary of Theorem 2.3 under `IsStrictTauberWiener`. -/
theorem exists_chenChenNet_approx_of_strict {σ : ℝ → ℝ} (hσ : IsStrictTauberWiener σ)
    {E_U : Type*} [TopologicalSpace E_U]
    {Ω_U : Set E_U} {U : Set C(Ω_U, ℝ)} (hU : IsCompact U)
    {d : ℕ} {Ω_V : Set (EuclideanSpace ℝ (Fin d))} (hΩ_V : IsCompact Ω_V)
    {G : U → C(Ω_V, ℝ)} (hG : Continuous G) {ε : ℝ} (hε : 0 < ε) :
    ∃ net : ChenChenNet Ω_U d,
      0 < net.nWidth ∧ 0 < net.pTrunk ∧
      (∀ (u : U) (x : Ω_V),
        |G u x - net.eval σ u.1 (x : EuclideanSpace ℝ (Fin d))| < ε) ∧
      BddAbove (Set.range fun ux : U × Ω_V ↦
        |G ux.1 ux.2 - net.eval σ ux.1.1 (ux.2 : EuclideanSpace ℝ (Fin d))|) ∧
      sSup (Set.range fun ux : U × Ω_V ↦
        |G ux.1 ux.2 - net.eval σ ux.1.1 (ux.2 : EuclideanSpace ℝ (Fin d))|) < ε :=
  exists_chenChenNet_approx (isStrictTauberWiener_iff_isTauberWiener.mp hσ)
    hU hΩ_V hG hε

/-! ### Section 3: Continuous Multi-Operator UAP (Theorem 3.4 & Corollary 4.1) -/

private noncomputable def basisCombo {Ω : Type*} [TopologicalSpace Ω] {m : ℕ}
    (b : Fin m → C(Ω, ℝ)) (z : EuclideanSpace ℝ (Fin m)) : C(Ω, ℝ) :=
  ∑ l : Fin m, z.ofLp l • b l

private lemma continuous_basisCombo {Ω : Type*} [TopologicalSpace Ω] {m : ℕ}
    (b : Fin m → C(Ω, ℝ)) : Continuous (basisCombo b) :=
  continuous_finsetSum Finset.univ fun l _ ↦
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) l).smul continuous_const

private lemma abs_sum_mul_sub_lt {ι : Type*} [Fintype ι] [Nonempty ι] {a b w : ι → ℝ}
    {δ B : ℝ} (hB : 0 < B) (hδ : ∀ i, |a i - b i| < δ) (hw : ∀ i, |w i| ≤ B) :
    |∑ i, a i * w i - ∑ i, b i * w i| < (Fintype.card ι : ℝ) * (δ * B) := by
  rw [← Finset.sum_sub_distrib]
  calc |∑ i, (a i * w i - b i * w i)|
      ≤ ∑ i, |a i - b i| * |w i| := (Finset.abs_sum_le_sum_abs _ _).trans_eq <|
        Finset.sum_congr rfl fun i _ ↦ by rw [← sub_mul, abs_mul]
    _ < ∑ _i : ι, δ * B := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦
        (mul_le_mul_of_nonneg_left (hw i) (abs_nonneg _)).trans_lt
          (mul_lt_mul_of_pos_right (hδ i) hB)
    _ = (Fintype.card ι : ℝ) * (δ * B) := by simp

private lemma exists_dugundji_net_approx {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω]
    {V : Set C(Ω, ℝ)} (hV : IsCompact V) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ι : Type*} [Finite ι] [Nonempty ι] (f : ι → C(V, F)) {tol : ℝ} (htol : 0 < tol) :
    ∃ (m : ℕ) (sens : Fin m → Ω),
      let K : Set (EuclideanSpace ℝ (Fin m)) :=
        Set.range fun v : V ↦ WithLp.toLp 2 fun l ↦ v.1 (sens l)
      IsCompact K ∧ ∃ (fExt : ι → C(K, F)),
        ∀ (j : ι) (v : V),
          ‖f j v - fExt j ⟨WithLp.toLp 2 fun l ↦ v.1 (sens l), ⟨v, rfl⟩⟩‖ < tol := by
  classical
  have : CompactSpace V := isCompact_iff_compactSpace.mp hV
  let instFintype : Fintype ι := Fintype.ofFinite ι
  have : LocallyConvexSpace ℝ F := NormedSpace.toLocallyConvexSpace' ℝ
  obtain ⟨η, hη, n_seq, sens_seq, hnet, -, -, -, -, happrox, hV_star⟩ :=
    exists_finite_dim_approx_of_isCompact (δ := fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) hV
      (fun k ↦ by positivity)
      (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  let V_star : Set C(Ω, ℝ) := V ∪ ⋃ k : ℕ, netApproxSet (hη k) (sens_seq k) (hnet k) V
  have : CompactSpace V_star := isCompact_iff_compactSpace.mp hV_star
  let s_V : Set V_star := Subtype.val ⁻¹' V
  have hs_closed : IsClosed s_V := hV.isClosed.preimage continuous_subtype_val
  have hext_ex : ∀ j : ι, ∃ g : C(V_star, F),
      ∀ v : V, g ⟨v.1, Set.mem_union_left _ v.2⟩ = f j v := fun j ↦ by
    obtain ⟨g, hg, -⟩ := TopologicalSpace.dugundji_extension_space hs_closed
      (⟨fun v : s_V ↦ f j ⟨v.1.1, v.2⟩,
        (f j).continuous.comp
          ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)⟩ : C(s_V, F))
    exact ⟨g, fun v ↦ DFunLike.congr_fun hg ⟨⟨v.1, Set.mem_union_left _ v.2⟩, v.2⟩⟩
  choose g hg_eq using hext_ex
  have hδ_ex : ∀ j : ι, ∃ δj > 0, ∀ a b : V_star, dist a b < δj → ‖g j a - g j b‖ < tol :=
    fun j ↦ by
      simpa [dist_eq_norm] using Metric.uniformContinuous_iff.mp
        (CompactSpace.uniformContinuous_of_continuous (g j).continuous) tol htol
  choose δj hδj_pos hδj using hδ_ex
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  obtain ⟨k₀, hk₀⟩ := exists_nat_one_div_lt ((Finset.lt_inf'_iff ⟨j₀, Finset.mem_univ j₀⟩).mpr
    fun j _ ↦ hδj_pos j)
  let m : ℕ := n_seq k₀
  let sens : Fin m → Ω := sens_seq k₀
  let samp : V → EuclideanSpace ℝ (Fin m) := fun v ↦ WithLp.toLp 2 fun l ↦ v.1 (sens l)
  have hsamp : Continuous samp := (PiLp.continuous_toLp 2 _).comp <|
    continuous_pi fun l ↦ (continuous_eval_const (sens l)).comp continuous_subtype_val
  have hmem_star : ∀ z ∈ Set.range samp,
      basisCombo (hatBasis (hη k₀) sens (hnet k₀)) z ∈ V_star := by
    rintro _ ⟨v, rfl⟩
    exact Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨k₀, ⟨v.1, v.2, by rw [netApproxOp_def]; rfl⟩⟩)
  let lift : C(Set.range samp, V_star) :=
    ⟨fun z ↦ ⟨basisCombo (hatBasis (hη k₀) sens (hnet k₀)) z.1, hmem_star z.1 z.2⟩,
      ((continuous_basisCombo _).comp continuous_subtype_val).subtype_mk _⟩
  refine ⟨m, sens, isCompact_range hsamp, fun j ↦ (g j).comp lift, fun j v ↦ ?_⟩
  rw [← hg_eq j v]
  refine hδj j _ _ (lt_of_lt_of_le ?_ (Finset.inf'_le δj (Finset.mem_univ j)))
  change dist v.1 (lift ⟨samp v, ⟨v, rfl⟩⟩).1 < _
  rw [show (lift ⟨samp v, ⟨v, rfl⟩⟩).1 = netApproxOp (hη k₀) sens (hnet k₀) v.1 by
    simp [lift, basisCombo, samp, netApproxOp_def], dist_eq_norm]
  exact (happrox k₀ v.1 v.2).trans (by simpa [one_div] using hk₀)

private lemma exists_monet_uniform_approx_half {σ : ℝ → ℝ} (hσ : Real.IsTauberWiener σ)
    {E_W : Type*} [MetricSpace E_W]
    {Ω_W : Set E_W} (hΩ_W : IsCompact Ω_W) {W : Set C(Ω_W, ℝ)} (hW : IsCompact W)
    {E_U : Type*} [MetricSpace E_U]
    {Ω_U : Set E_U} (hΩ_U : IsCompact Ω_U) {U : Set C(Ω_U, ℝ)} (hU : IsCompact U)
    {d : ℕ} {Ω_V : Set (EuclideanSpace ℝ (Fin d))} (hΩ_V : IsCompact Ω_V)
    {G : W → C(U, C(Ω_V, ℝ))} (hG : Continuous G) {ε : ℝ} (hε : 0 < ε) :
    ∃ net : MONet Ω_W Ω_U d,
      0 < net.M ∧ 0 < net.N ∧ 0 < net.P ∧
      ∀ (α : W) (u : U) (x : Ω_V),
        |G α u x - net.eval σ α.1 u.1 (x : EuclideanSpace ℝ (Fin d))| < ε := by
  classical
  by_cases hNonempty : Nonempty W ∧ Nonempty U ∧ Nonempty Ω_V
  · rcases hNonempty with ⟨⟨α₀⟩, ⟨u₀⟩, ⟨x₀⟩⟩
    have : CompactSpace Ω_W := isCompact_iff_compactSpace.mp hΩ_W
    have : CompactSpace W := isCompact_iff_compactSpace.mp hW
    have : CompactSpace Ω_U := isCompact_iff_compactSpace.mp hΩ_U
    have : CompactSpace U := isCompact_iff_compactSpace.mp hU
    have : CompactSpace Ω_V := isCompact_iff_compactSpace.mp hΩ_V
    -- Stage 1: Spatial hat-basis + ridge approximation on `F_V = G(W × U)`
    obtain ⟨n_V, vSens, M_V, a_V, ζ_V, ω_V, hn_V_fun, hM_V, hV_approx, hV_bdd⟩ :=
      exists_grouped_ridge_approx hσ hΩ_V
        (isCompact_range ((hG.comp continuous_fst).eval continuous_snd)) (div_pos hε three_pos)
    have hn_V : 0 < n_V := hn_V_fun ⟨x₀.1, x₀.2⟩
    have : Nonempty (Fin n_V) := ⟨⟨0, hn_V⟩⟩
    let trApprox (j : Fin n_V) (x : Ω_V) : ℝ :=
      ∑ m : Fin (M_V j), a_V j m *
        σ (inner ℝ (ω_V j m) (x : EuclideanSpace ℝ (Fin d)) + ζ_V j m)
    -- Stage 2: Lemma 2.5 + Dugundji extension on `U^*` + ridge on `K_U`
    let Φ : Fin n_V → C(U, C(W, ℝ)) := fun j ↦ ContinuousMap.curry
      ⟨fun p : U × W ↦ G p.2 p.1 (vSens j),
        (continuous_eval_const (vSens j)).comp ((hG.comp continuous_snd).eval continuous_fst)⟩
    let tol_U : ℝ := (ε / 6) / (2 * (n_V : ℝ))
    have htol_U : 0 < tol_U := div_pos (div_pos hε (by norm_num)) (by positivity)
    obtain ⟨mSens, xSens, hK_U, Φ_ext, hΦ_ext⟩ := exists_dugundji_net_approx hU Φ htol_U
    let K_U : Set (EuclideanSpace ℝ (Fin mSens)) :=
      Set.range fun u : U ↦ WithLp.toLp 2 fun l ↦ u.1 (xSens l)
    let sampU (u : U) : K_U := ⟨WithLp.toLp 2 fun l ↦ u.1 (xSens l), ⟨u, rfl⟩⟩
    let Ψ_W (j : Fin n_V) : C(W, C(K_U, ℝ)) := ContinuousMap.curry
      ⟨fun p : W × K_U ↦ (Φ_ext j p.2) p.1,
        ((Φ_ext j).continuous.comp continuous_snd).eval continuous_fst⟩
    obtain ⟨n_U, zPts, M_U, d_U, θ_U, ξ_U, hn_U_fun, hM_U, hU_approx, hU_bdd⟩ :=
      exists_grouped_ridge_approx hσ hK_U
        (isCompact_iUnion fun j ↦ isCompact_range (Ψ_W j).continuous) htol_U
    have hn_U : 0 < n_U := hn_U_fun ⟨(sampU u₀).1, (sampU u₀).2⟩
    have : Nonempty (Fin n_U) := ⟨⟨0, hn_U⟩⟩
    let brApprox (s : Fin n_U) (z : K_U) : ℝ :=
      ∑ i : Fin (M_U s), d_U s i * σ (inner ℝ (ξ_U s i) z.1 + θ_U s i)
    -- Stage 3: Lemma 2.5 + Dugundji extension on `W^*` + ridge on `K_W`
    let h_W : Fin n_V × Fin n_U → C(W, ℝ) := fun js ↦
      ⟨fun α ↦ (Ψ_W js.1 α) (zPts js.2),
        (continuous_eval_const (zPts js.2)).comp (Ψ_W js.1).continuous⟩
    let tol_W : ℝ := (ε / 6) / (4 * (n_V : ℝ) * (n_U : ℝ))
    have htol_W : 0 < tol_W := div_pos (div_pos hε (by norm_num)) (by positivity)
    obtain ⟨pSens, zSens, hK_W, h_ext, hh_ext⟩ := exists_dugundji_net_approx hW h_W htol_W
    let K_W : Set (EuclideanSpace ℝ (Fin pSens)) :=
      Set.range fun α : W ↦ WithLp.toLp 2 fun h ↦ α.1 (zSens h)
    let sampW (α : W) : K_W := ⟨WithLp.toLp 2 fun h ↦ α.1 (zSens h), ⟨α, rfl⟩⟩
    have hW_ridge_ex : ∀ js : Fin n_V × Fin n_U, ∃ (P_js : ℕ) (_ : 0 < P_js)
        (b_js ρ_js : Fin P_js → ℝ) (φ_js : Fin P_js → EuclideanSpace ℝ (Fin pSens)),
        ∀ w : K_W, |h_ext js w - ∑ r : Fin P_js, b_js r * σ (inner ℝ (φ_js r) w.1 + ρ_js r)| <
          tol_W := fun js ↦ by
      obtain ⟨P_js, hP_js, b_js, ρ_js, φ_js, hpt, -, -⟩ :=
        hσ.exists_euclidean_ridge_approx hK_W (h_ext js) htol_W
      exact ⟨P_js, hP_js, b_js, ρ_js, φ_js, hpt⟩
    choose P_W hP_W b_W ρ_W φ_W hW_ridge using hW_ridge_ex
    -- Package into `MONet`
    let IdxN := Σ j : Fin n_V, Fin (M_V j); let N : ℕ := Fintype.card IdxN
    let eN : Fin N ≃ IdxN := (Fintype.equivFin IdxN).symm
    let IdxM := Σ s : Fin n_U, Fin (M_U s); let M : ℕ := Fintype.card IdxM
    let eM : Fin M ≃ IdxM := (Fintype.equivFin IdxM).symm
    let P : ℕ := Finset.univ.sup' Finset.univ_nonempty P_W
    have hP_le : ∀ js, P_W js ≤ P := fun js ↦ Finset.le_sup' P_W (Finset.mem_univ js)
    let net : MONet Ω_W Ω_U d :=
      { M := M, N := N, P := P, m := mSens, p := pSens
        c := fun k i r ↦ if hr : r.1 < P_W ((eN k).1, (eM i).1) then
          a_V (eN k).1 (eN k).2 * d_U (eM i).1 (eM i).2 *
            b_W ((eN k).1, (eM i).1) ⟨r.1, hr⟩ else 0
        ζ := fun k ↦ ζ_V (eN k).1 (eN k).2, ξ := fun k i l ↦ (ξ_U (eM i).1 (eM i).2).ofLp l
        φ := fun k i r h ↦ if hr : r.1 < P_W ((eN k).1, (eM i).1) then
          (φ_W ((eN k).1, (eM i).1) ⟨r.1, hr⟩).ofLp h else 0
        ρ := fun k i r ↦ if hr : r.1 < P_W ((eN k).1, (eM i).1) then
          ρ_W ((eN k).1, (eM i).1) ⟨r.1, hr⟩ else 0
        θ := fun k i ↦ θ_U (eM i).1 (eM i).2, ω := fun k ↦ ω_V (eN k).1 (eN k).2
        sensorU := xSens, sensorW := zSens }
    refine ⟨net, Fintype.card_pos_iff.mpr ⟨⟨⟨0, hn_U⟩, ⟨0, hM_U ⟨0, hn_U⟩⟩⟩⟩,
      Fintype.card_pos_iff.mpr ⟨⟨⟨0, hn_V⟩, ⟨0, hM_V ⟨0, hn_V⟩⟩⟩⟩,
      lt_of_lt_of_le (hP_W (⟨0, hn_V⟩, ⟨0, hn_U⟩)) (hP_le _), fun α u x ↦ ?_⟩
    let paramApprox (js : Fin n_V × Fin n_U) (w : K_W) : ℝ :=
      ∑ r : Fin (P_W js), b_W js r * σ (inner ℝ (φ_W js r) w.1 + ρ_W js r)
    have hnet_eq : net.eval σ α.1 u.1 (x : EuclideanSpace ℝ (Fin d)) =
        ∑ j : Fin n_V, trApprox j x * ∑ s : Fin n_U,
          brApprox s (sampU u) * paramApprox (j, s) (sampW α) := by
      rw [MONet.eval_apply]
      have hpar : ∀ k i, net.paramEval σ k i α.1 =
          a_V (eN k).1 (eN k).2 * d_U (eM i).1 (eM i).2 *
            paramApprox ((eN k).1, (eM i).1) (sampW α) := fun k i ↦ by
        rw [MONet.paramEval_apply, ← Finset.sum_subset (Finset.subset_univ
            (Finset.univ.map (Fin.castLEEmb (hP_le ((eN k).1, (eM i).1))))) fun r _ hr ↦ by
          have hge : ¬ r.1 < P_W ((eN k).1, (eM i).1) := fun hlt ↦
            hr (Finset.mem_map.mpr ⟨⟨r.1, hlt⟩, Finset.mem_univ _, rfl⟩)
          simp [net, hge], Finset.sum_map, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hinn : (∑ h : Fin pSens, (φ_W ((eN k).1, (eM i).1) r).ofLp h * α.1 (zSens h)) =
            inner ℝ (φ_W ((eN k).1, (eM i).1) r) (sampW α).1 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
          exact Finset.sum_congr rfl fun h _ ↦ by simp [sampW, mul_comm]
        dsimp only [net]; split_ifs with hr
        · have hfin : (⟨((Fin.castLEEmb (hP_le ((eN k).1, (eM i).1))) r).1, hr⟩ :
              Fin (P_W ((eN k).1, (eM i).1))) = r := Fin.ext rfl
          rw [hfin, hinn]; ring
        · exact absurd r.2 hr
      have hbr : ∀ k i, net.branchEval σ k i u.1 =
          σ (inner ℝ (ξ_U (eM i).1 (eM i).2) (sampU u).1 + θ_U (eM i).1 (eM i).2) := fun k i ↦ by
        rw [MONet.branchEval_apply]; congr 1
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]; congr 1
        exact Finset.sum_congr rfl fun l _ ↦ by simp [net, sampU, mul_comm]
      let fN (qN : IdxN) : ℝ := a_V qN.1 qN.2 *
        σ (inner ℝ (ω_V qN.1 qN.2) (x : EuclideanSpace ℝ (Fin d)) + ζ_V qN.1 qN.2)
      let fM (qM : IdxM) : ℝ := d_U qM.1 qM.2 *
        σ (inner ℝ (ξ_U qM.1 qM.2) (sampU u).1 + θ_U qM.1 qM.2)
      rw [Fintype.sum_equiv eN _ (fun qN ↦ ∑ qM : IdxM,
          fN qN * (fM qM * paramApprox (qN.1, qM.1) (sampW α))) fun k ↦
          Fintype.sum_equiv eM _ (fun qM ↦
            fN (eN k) * (fM qM * paramApprox ((eN k).1, qM.1) (sampW α))) fun i ↦ by
            rw [MONet.trunkEval_apply, hbr k i, hpar k i]; dsimp [fN, fM, net]; ring,
        Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hinner : ∀ m : Fin (M_V j), (∑ qM : IdxM,
            fN ⟨j, m⟩ * (fM qM * paramApprox (j, qM.1) (sampW α))) =
          fN ⟨j, m⟩ * ∑ s : Fin n_U, brApprox s (sampU u) * paramApprox (j, s) (sampW α) :=
        fun m ↦ by
          rw [← Finset.mul_sum, Fintype.sum_sigma]; congr 1
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          dsimp only; rw [← Finset.sum_mul]
      simp_rw [hinner, ← Finset.sum_mul]; rfl
    rw [hnet_eq]
    let S1 : ℝ := ∑ j : Fin n_V, G α u (vSens j) * trApprox j x
    let S2a : ℝ := ∑ j : Fin n_V, (Φ_ext j (sampU u)) α * trApprox j x
    let S2b : ℝ := ∑ j : Fin n_V,
      (∑ s : Fin n_U, (Ψ_W j α) (zPts s) * brApprox s (sampU u)) * trApprox j x
    let S3 : ℝ := ∑ j : Fin n_V, trApprox j x *
      ∑ s : Fin n_U, brApprox s (sampU u) * paramApprox (j, s) (sampW α)
    have hcalcU : (n_V : ℝ) * (tol_U * 2) = ε / 6 := by dsimp [tol_U]; field_simp
    have herr1 : |G α u x - S1| < ε / 3 := hV_approx (G α u) ⟨(α, u), rfl⟩ x
    have herr2a : |S1 - S2a| < ε / 6 := by
      simpa [S1, S2a, hcalcU] using abs_sum_mul_sub_lt (a := fun j ↦ G α u (vSens j))
        (b := fun j ↦ (Φ_ext j (sampU u)) α) (w := fun j ↦ trApprox j x) (δ := tol_U) two_pos
        (fun j ↦ (by simpa [Real.norm_eq_abs] using
          ContinuousMap.norm_coe_le_norm (Φ j u - Φ_ext j (sampU u)) α :
          |(Φ j u - Φ_ext j (sampU u)) α| ≤ _).trans_lt (hΦ_ext j u)) (fun j ↦ hV_bdd j x)
    have herr2b : |S2a - S2b| < ε / 6 := by
      simpa [S2a, S2b, Ψ_W, hcalcU] using abs_sum_mul_sub_lt (a := fun j ↦ (Φ_ext j (sampU u)) α)
        (b := fun j ↦ ∑ s : Fin n_U, (Ψ_W j α) (zPts s) * brApprox s (sampU u))
        (w := fun j ↦ trApprox j x) (δ := tol_U) two_pos
        (fun j ↦ hU_approx (Ψ_W j α) (Set.mem_iUnion.mpr ⟨j, α, rfl⟩) (sampU u))
        (fun j ↦ hV_bdd j x)
    have herr3 : |S2b - S3| < ε / 3 := by
      rw [show S3 = ∑ j : Fin n_V, (∑ s : Fin n_U,
          paramApprox (j, s) (sampW α) * brApprox s (sampU u)) * trApprox j x from
        Finset.sum_congr rfl fun j _ ↦ by
          rw [mul_comm]; congr 1; exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _]
      have hcalcW : (n_V : ℝ) * ((n_U : ℝ) * (2 * tol_W * 2) * 2) = ε / 3 := by
        dsimp [tol_W]; field_simp; norm_num
      simpa [S2b, hcalcW] using abs_sum_mul_sub_lt
        (a := fun j ↦ ∑ s : Fin n_U, (Ψ_W j α) (zPts s) * brApprox s (sampU u))
        (b := fun j ↦ ∑ s : Fin n_U, paramApprox (j, s) (sampW α) * brApprox s (sampU u))
        (w := fun j ↦ trApprox j x) (δ := (n_U : ℝ) * ((2 * tol_W) * 2)) two_pos
        (fun j ↦ by
          simpa [Fintype.card_fin] using abs_sum_mul_sub_lt (a := fun s ↦ (Ψ_W j α) (zPts s))
            (b := fun s ↦ paramApprox (j, s) (sampW α))
            (w := fun s ↦ brApprox s (sampU u)) (δ := 2 * tol_W) two_pos
            (fun s ↦ by
              have h1 : |(Ψ_W j α) (zPts s) - h_ext (j, s) (sampW α)| < tol_W := by
                simpa [Real.norm_eq_abs, h_W] using hh_ext (j, s) α
              linarith [hW_ridge (j, s) (sampW α),
                abs_sub_le ((Ψ_W j α) (zPts s)) (h_ext (j, s) (sampW α))
                  (paramApprox (j, s) (sampW α))])
            (fun s ↦ hU_bdd s (sampU u)))
        (fun j ↦ hV_bdd j x)
    linarith [abs_sub_le (G α u x) S1 S3, abs_sub_le S1 S2a S3, abs_sub_le S2a S2b S3]
  · exact ⟨⟨1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, Fin.elim0, Fin.elim0⟩,
      one_pos, one_pos, one_pos, fun α u x ↦ False.elim (hNonempty ⟨⟨α⟩, ⟨u⟩, ⟨x⟩⟩)⟩

/-- **Theorem 3.4** (`Universal Approximation Theorem for Multiple Operators in L^∞`, `MONet`):
under Assumptions `A.1`, `S.1`, `S.2`, `S.3`, `O.1`, and `O.2`, for any `ε > 0` there exists a
`MONet` uniformly approximating `G` within `ε` (both pointwise and in `sSup`). -/
theorem exists_monet_uniform_approx {σ : ℝ → ℝ} (hσ : Real.IsTauberWiener σ)
    {E_W : Type*} [MetricSpace E_W]
    {Ω_W : Set E_W} (hΩ_W : IsCompact Ω_W) {W : Set C(Ω_W, ℝ)} (hW : IsCompact W)
    {E_U : Type*} [MetricSpace E_U]
    {Ω_U : Set E_U} (hΩ_U : IsCompact Ω_U) {U : Set C(Ω_U, ℝ)} (hU : IsCompact U)
    {d : ℕ} {Ω_V : Set (EuclideanSpace ℝ (Fin d))} (hΩ_V : IsCompact Ω_V)
    {G : W → C(U, C(Ω_V, ℝ))} (hG : Continuous G) {ε : ℝ} (hε : 0 < ε) :
    ∃ net : MONet Ω_W Ω_U d,
      0 < net.M ∧ 0 < net.N ∧ 0 < net.P ∧
      (∀ (α : W) (u : U) (x : Ω_V),
        |G α u x - net.eval σ α.1 u.1 (x : EuclideanSpace ℝ (Fin d))| < ε) ∧
      BddAbove (Set.range fun q : W × U × Ω_V ↦
        |G q.1 q.2.1 q.2.2 - net.eval σ q.1.1 q.2.1.1 (q.2.2 : EuclideanSpace ℝ (Fin d))|) ∧
      sSup (Set.range fun q : W × U × Ω_V ↦
        |G q.1 q.2.1 q.2.2 - net.eval σ q.1.1 q.2.1.1 (q.2.2 : EuclideanSpace ℝ (Fin d))|) < ε := by
  obtain ⟨net, hM, hN, hP, hhalf⟩ :=
    exists_monet_uniform_approx_half hσ hΩ_W hW hΩ_U hU hΩ_V hG (half_pos hε)
  obtain ⟨hpt, hbdd, hsup⟩ := Real.forall_lt_and_sSup_range_lt_of_forall_lt_half hε
    fun q : W × U × Ω_V ↦ hhalf q.1 q.2.1 q.2.2
  exact ⟨net, hM, hN, hP, fun α u x ↦ hpt (α, u, x), hbdd, hsup⟩

/-- **Theorem 3.4** (`Universal Approximation Theorem for Multiple Operators in L^∞`, `ShallowMNO`
form): re-indexing `MONet` as a `ShallowMNO` with `0 < net.P`, `H p = 1`, and
`γNet p = ANN.idRelu₁` yields universal `L^∞` approximation by `ShallowMNO` networks. -/
theorem exists_shallowMNO_uniform_approx {σ : ℝ → ℝ} (hσ : Real.IsTauberWiener σ)
    {E_W : Type*} [MetricSpace E_W]
    {Ω_W : Set E_W} (hΩ_W : IsCompact Ω_W) {W : Set C(Ω_W, ℝ)} (hW : IsCompact W)
    {E_U : Type*} [MetricSpace E_U]
    {Ω_U : Set E_U} (hΩ_U : IsCompact Ω_U) {U : Set C(Ω_U, ℝ)} (hU : IsCompact U)
    {d : ℕ} {Ω_V : Set (EuclideanSpace ℝ (Fin d))} (hΩ_V : IsCompact Ω_V)
    {G : W → C(U, C(Ω_V, ℝ))} (hG : Continuous G) {ε : ℝ} (hε : 0 < ε) :
    ∃ net : ShallowMNO Ω_W Ω_U d,
      0 < net.P ∧ (∀ p, 0 < net.H p) ∧ (∀ p, net.γNet p = NeuralNetwork.ANN.idRelu₁) ∧
      (∀ (α : W) (u : U) (x : Ω_V),
        |G α u x - net.eval σ α.1 u.1 (x : EuclideanSpace ℝ (Fin d))| < ε) ∧
      BddAbove (Set.range fun q : W × U × Ω_V ↦
        |G q.1 q.2.1 q.2.2 - net.eval σ q.1.1 q.2.1.1 (q.2.2 : EuclideanSpace ℝ (Fin d))|) ∧
      sSup (Set.range fun q : W × U × Ω_V ↦
        |G q.1 q.2.1 q.2.2 - net.eval σ q.1.1 q.2.1.1 (q.2.2 : EuclideanSpace ℝ (Fin d))|) < ε := by
  obtain ⟨mnet, hM, hN, -, hpt, hbdd, hsup⟩ :=
    exists_monet_uniform_approx hσ hΩ_W hW hΩ_U hU hΩ_V hG hε
  let net : ShallowMNO Ω_W Ω_U d :=
    { P := mnet.N * mnet.M
      H := fun _ ↦ 1
      m := mnet.m
      pSens := mnet.p
      qWidth := fun _ ↦ mnet.P
      c := fun p ↦ mnet.c (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
      φ := fun p ↦ mnet.φ (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
      ρ := fun p ↦ mnet.ρ (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
      γNet := fun _ ↦ NeuralNetwork.ANN.idRelu₁
      hin := fun _ ↦ NeuralNetwork.ANN.inDim_idRelu₁
      hout := fun _ ↦ NeuralNetwork.ANN.outDim_idRelu₁
      ξ := fun p _ ↦ mnet.ξ (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
      θ := fun p _ ↦ mnet.θ (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
      ω := fun p _ ↦ mnet.ω (finProdFinEquiv.symm p).1
      ζ := fun p _ ↦ mnet.ζ (finProdFinEquiv.symm p).1
      sensorU := mnet.sensorU
      sensorW := mnet.sensorW }
  have hid : ∀ r : ℝ,
      NeuralNetwork.ANN.idRelu₁.realizeAt NeuralNetwork.relu
        NeuralNetwork.ANN.inDim_idRelu₁ NeuralNetwork.ANN.outDim_idRelu₁ ![r] 0 = r :=
    fun r ↦ by
      rw [NeuralNetwork.ANN.realizeAt_apply]
      exact congrFun (NeuralNetwork.ANN.realize_idRelu₁
        (NeuralNetwork.castVec NeuralNetwork.ANN.inDim_idRelu₁ ![r]))
        (Fin.cast NeuralNetwork.ANN.outDim_idRelu₁.symm 0)
  have heval : ∀ (α : Ω_W → ℝ) (u : Ω_U → ℝ) (x : EuclideanSpace ℝ (Fin d)),
      net.eval σ α u x = mnet.eval σ α u x := fun α u x ↦ by
    rw [ShallowMNO.eval_apply, MONet.eval_apply]
    dsimp only [net]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.sum_univ_one]
    simp only [Equiv.symm_apply_apply, MONet.trunkEval_apply, MONet.branchEval_apply,
      MONet.paramEval_apply]
    rw [hid]
    ring
  refine ⟨net, Nat.mul_pos hN hM, fun _ ↦ one_pos, fun _ ↦ rfl, ?_⟩
  simp_rw [heval]
  exact ⟨hpt, hbdd, hsup⟩

/-- **Corollary 4.1** (`\label{theory_4c}`, Remark 3.2 `MONetVect`): for compact finite-dimensional
parameter domain `Ω_W ⊆ EuclideanSpace ℝ (Fin p)`, `MONetVect` uniformly approximates every
continuous multi-operator `G : Ω_W → C(U, C(Ω_V, ℝ))` within `ε` (pointwise and in `sSup`). -/
theorem exists_monetVect_uniform_approx {σ : ℝ → ℝ} (hσ : Real.IsTauberWiener σ)
    {p : ℕ} {Ω_W : Set (EuclideanSpace ℝ (Fin p))} (hΩ_W : IsCompact Ω_W)
    {E_U : Type*} [MetricSpace E_U]
    {Ω_U : Set E_U} (hΩ_U : IsCompact Ω_U) {U : Set C(Ω_U, ℝ)} (hU : IsCompact U)
    {d : ℕ} {Ω_V : Set (EuclideanSpace ℝ (Fin d))} (hΩ_V : IsCompact Ω_V)
    {G : Ω_W → C(U, C(Ω_V, ℝ))} (hG : Continuous G) {ε : ℝ} (hε : 0 < ε) :
    ∃ net : MONetVect Ω_U p d,
      0 < net.M ∧ 0 < net.N ∧ 0 < net.P ∧
      (∀ (α : Ω_W) (u : U) (x : Ω_V),
        |G α u x - net.eval σ α.1 u.1 (x : EuclideanSpace ℝ (Fin d))| < ε) ∧
      BddAbove (Set.range fun q : Ω_W × U × Ω_V ↦
        |G q.1 q.2.1 q.2.2 - net.eval σ q.1.1 q.2.1.1 (q.2.2 : EuclideanSpace ℝ (Fin d))|) ∧
      sSup (Set.range fun q : Ω_W × U × Ω_V ↦
        |G q.1 q.2.1 q.2.2 - net.eval σ q.1.1 q.2.1.1 (q.2.2 : EuclideanSpace ℝ (Fin d))|) < ε := by
  classical
  let e : Fin p → EuclideanSpace ℝ (Fin p) := fun h ↦ EuclideanSpace.single h (1 : ℝ)
  let Ω_W' : Set (EuclideanSpace ℝ (Fin p)) := Set.range e
  let toC : C(EuclideanSpace ℝ (Fin p), C(Ω_W', ℝ)) := ContinuousMap.curry
    ⟨fun q : EuclideanSpace ℝ (Fin p) × Ω_W' ↦ inner ℝ q.1 q.2.1,
      continuous_fst.inner (continuous_subtype_val.comp continuous_snd)⟩
  let fromC : C(Ω_W', ℝ) → EuclideanSpace ℝ (Fin p) :=
    fun f ↦ WithLp.toLp 2 fun h : Fin p ↦ f ⟨e h, ⟨h, rfl⟩⟩
  have hfromC_cont : Continuous fromC := (PiLp.continuous_toLp 2 _).comp <|
    continuous_pi fun h ↦ continuous_eval_const (⟨e h, ⟨h, rfl⟩⟩ : Ω_W')
  have hleft : ∀ α, fromC (toC α) = α := fun α ↦ by
    ext h; change inner ℝ α (EuclideanSpace.single h (1 : ℝ)) = α.ofLp h
    rw [EuclideanSpace.inner_single_right]; simp
  let W' : Set C(Ω_W', ℝ) := toC '' Ω_W
  have hmem : ∀ w : W', fromC w.1 ∈ Ω_W := fun w ↦ by
    obtain ⟨α, hα, hwa⟩ := w.2; simpa [← hwa, hleft α] using hα
  let G' : W' → C(U, C(Ω_V, ℝ)) := fun w ↦ G ⟨fromC w.1, hmem w⟩
  obtain ⟨mnet, hM, hN, hP, hpt⟩ := exists_monet_uniform_approx_half hσ
    (Set.finite_range e).isCompact (hΩ_W.image toC.continuous) hΩ_U hU hΩ_V
    (hG.comp ((hfromC_cont.comp continuous_subtype_val).subtype_mk hmem)) (half_pos hε)
  choose idx hidx using fun q : Fin mnet.p ↦ (mnet.sensorW q).2
  let net : MONetVect Ω_U p d :=
    { M := mnet.M, N := mnet.N, P := mnet.P, m := mnet.m,
      c := mnet.c, ζ := mnet.ζ, ξ := mnet.ξ,
      φ := fun k i j h ↦ ∑ q ∈ Finset.univ.filter (fun q ↦ idx q = h), mnet.φ k i j q,
      ρ := mnet.ρ, θ := mnet.θ, ω := mnet.ω, sensorU := mnet.sensorU }
  have heval_eq : ∀ (α : Ω_W) (u : U) (x : Ω_V),
      net.eval σ α.1 u.1 (x : EuclideanSpace ℝ (Fin d)) =
        mnet.eval σ (toC α.1) u.1 (x : EuclideanSpace ℝ (Fin d)) := fun α u x ↦ by
    rw [MONetVect.eval_apply, MONet.eval_apply]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MONet.paramEval_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hfib : (∑ h : Fin p, net.φ k i j h * α.1.ofLp h) =
        ∑ q : Fin mnet.p, mnet.φ k i j q * (toC α.1) (mnet.sensorW q) := by
      calc (∑ h : Fin p, net.φ k i j h * α.1.ofLp h)
          = ∑ h : Fin p, ∑ q ∈ Finset.univ.filter (idx · = h),
              mnet.φ k i j q * α.1.ofLp (idx q) := Finset.sum_congr rfl fun h _ ↦ by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun q hq ↦ by
              rw [(Finset.mem_filter.mp hq).2]
        _ = ∑ q : Fin mnet.p, mnet.φ k i j q * (toC α.1) (mnet.sensorW q) := by
          rw [Finset.sum_fiberwise]; refine Finset.sum_congr rfl fun q _ ↦ ?_
          change mnet.φ k i j q * α.1.ofLp (idx q) =
            mnet.φ k i j q * inner ℝ α.1 (mnet.sensorW q).1
          rw [← hidx q, EuclideanSpace.inner_single_right]; simp
    rw [hfib, MONet.trunkEval_apply, MONet.branchEval_apply]; dsimp [net]; ring
  obtain ⟨hpt', hbdd, hsup⟩ := Real.forall_lt_and_sSup_range_lt_of_forall_lt_half hε
    fun q : Ω_W × U × Ω_V ↦ show
      |G q.1 q.2.1 q.2.2 - net.eval σ q.1.1 q.2.1.1 (q.2.2 : EuclideanSpace ℝ (Fin d))| < ε / 2 by
      rw [heval_eq, show G q.1 = G' ⟨toC q.1.1, ⟨q.1.1, q.1.2, rfl⟩⟩ from by
        dsimp [G']; congr 1; exact Subtype.ext (hleft q.1.1).symm]
      exact hpt ⟨toC q.1.1, ⟨q.1.1, q.1.2, rfl⟩⟩ q.2.1 q.2.2
  exact ⟨net, hM, hN, hP, fun α u x ↦ hpt' (α, u, x), hbdd, hsup⟩

end Papers.arxiv_2510_25379
