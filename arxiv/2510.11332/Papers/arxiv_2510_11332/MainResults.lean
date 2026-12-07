module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geivison Ribeiro, "Operator Ranges and
   Spaceability: Extending a Result of Kitson and Timoney", arXiv:2510.11332 (v2),
   https://arxiv.org/abs/2510.11332v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.Lineability.Basic
public import PaperLib.Analysis.LocallyConvex.Completion
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecificLimits.RCLike
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Papers.arxiv_2510_11332.OperatorSumSpace
import Papers.arxiv_2510_11332.Preliminaries
import TauCeti.Analysis.LocallyConvex.Bipolar
import TauCeti.Analysis.Normed.Module.Dual.ClosedRangeCounterexample

/-!
# Spaceability of Complements of Operator Ranges in Fréchet Spaces

This module formalizes the main theorems of Geivison Ribeiro, *Operator Ranges and Spaceability:
Extending a Result of Kitson and Timoney* (`arXiv:2510.11332v2`), under standard Lean axioms:

1. Countable families of continuous linear operators between Fréchet spaces (`Section 3`):
   `isSpaceable_compl_span_iUnion_range_nat` and `isSpaceable_compl_span_iUnion_range_of_countable`.
2. Drewnowski's theorem for a single continuous linear operator between Fréchet spaces
   (`Section 2`): `isSpaceable_compl_range_of_not_isClosed` and
   `exists_closed_inf_dim_subspace_compl_range`.
3. Arbitrary (possibly uncountable) families of continuous linear operators (`Section 4`),
   comprising the unconditional countable-subfamily theorem
   `exists_countable_subset_not_isClosed_and_isSpaceable_compl`, the sharp repaired theorems
   `isSpaceable_compl_span_iUnion_range_of_exists_closed_countable` and
   `isSpaceable_compl_span_iUnion_range_of_exists_countable_span`, and a counterexample
   `exists_uncountable_not_isClosed_not_isSpaceable_compl` showing that the unmodified uncountable
   statement does not hold without a countable-generation hypothesis.
4. Non-normable Fréchet witnesses instantiating the single-operator, countable-family, and
   uncountable-family theorems: `nonbanach_frechet_single_operator_witness`,
   `nonbanach_frechet_countable_family_witness`, and
   `nonbanach_frechet_uncountable_family_witness`.

## Main declarations

- `Papers.arxiv_2510_11332.isSpaceable_compl_span_iUnion_range_nat`: for a sequence of Fréchet
  spaces `Z n` and continuous linear maps `T n : Z n →L[𝕜] X` into a Fréchet space `X`, if the
  linear span of `⋃ n, Set.range (T n)` is not closed, its complement is spaceable.
- `Papers.arxiv_2510_11332.isSpaceable_compl_range_of_not_isClosed`,
  `Papers.arxiv_2510_11332.exists_closed_inf_dim_subspace_compl_range`: Drewnowski's spaceability
  theorem for a single continuous linear operator between Fréchet spaces with non-closed range.
- `Papers.arxiv_2510_11332.isSpaceable_compl_span_iUnion_range_of_countable`: extension to an
  arbitrary countable index type `[Countable I]`.
- `Papers.arxiv_2510_11332.exists_countable_subset_not_isClosed_and_isSpaceable_compl`: for any
  index type `I`, if `span (⋃ i, range (T i))` is not closed, there exists a nonempty countable
  subset `I₀ ⊆ I` whose restricted span `Y₀` is not closed and has spaceable complement.
- `Papers.arxiv_2510_11332.isSpaceable_compl_span_iUnion_range_of_exists_closed_countable`,
  `Papers.arxiv_2510_11332.isSpaceable_compl_span_iUnion_range_of_exists_countable_span`:
  repaired spaceability criteria for arbitrary (possibly uncountable) index families `I`.
- `Papers.arxiv_2510_11332.exists_uncountable_not_isClosed_not_isSpaceable_compl`: genuine
  non-Banach Fréchet counterexample with injective operators over an uncountable index set where
  `Y = span (⋃ i, range (T i))` is dense and non-closed of codimension `1`, so `X \ Y` is not
  even `2`-lineable (hence not spaceable).
- `Papers.arxiv_2510_11332.nonbanach_frechet_single_operator_witness`,
  `Papers.arxiv_2510_11332.nonbanach_frechet_countable_family_witness`,
  `Papers.arxiv_2510_11332.nonbanach_frechet_uncountable_family_witness`: concrete non-normable
  Fréchet witnesses for all three regimes.

## Source correspondence

- `Kitson_open_problem.tex`:
  - Theorem 2.4 (`\label{thm:drewnowski}`, `Kitson_open_problem.tex:208-212`):
    `isSpaceable_compl_range_of_not_isClosed`, `exists_closed_inf_dim_subspace_compl_range`.
  - Theorem 3.1 (`\label{thm:Frechet-KT}`, `Kitson_open_problem.tex:225-232`):
    `isSpaceable_compl_span_iUnion_range_nat`.
  - Section 4, Remark 4.1 (`\label{sec:uncountable}`, `Kitson_open_problem.tex:335-394`):
    `isSpaceable_compl_span_iUnion_range_of_countable`,
    `exists_countable_subset_not_isClosed_and_isSpaceable_compl`,
    `isSpaceable_compl_span_iUnion_range_of_exists_closed_countable`,
    `isSpaceable_compl_span_iUnion_range_of_exists_countable_span`,
    `exists_uncountable_not_isClosed_not_isSpaceable_compl`.

## Formalization notes

In `arXiv:2510.11332v2`, Section 4, Remark 4.1 (`Kitson_open_problem.tex:335-394`), the proof
constructs a countable subset $I_0 \subset I$ from a single sequence $(y_j) \subset Y$ converging
to $x_* \in \overline{Y} \setminus Y$, sets $Y_0 := \mathrm{span}(\bigcup_{i \in I_0} T_i(Z_i))$,
and passes to $\widetilde{X} := \overline{\mathrm{span}}\{x_*, y_1, y_2, \dots\}$ and
$\widetilde{Y}_0 := Y_0 \cap \widetilde{X}$. In lines 385–391, from the inclusion
$\widetilde{X} \setminus \widetilde{Y}_0 \supset \widetilde{X} \cap (X \setminus Y)$ the text
writes $F \setminus \{0\} \subset \widetilde{X} \setminus \widetilde{Y}_0 \subset X \setminus Y$,
reversing the direction of the set inclusion. Because any dense codimension-$1$ subspace $Y$ of an
infinite-dimensional Fréchet space can be expressed as the span of uncountably many continuous
linear images (even of injective operators from $\mathbb{K}^{\mathbb{N}}$), the unmodified
statement does not hold for arbitrary uncountable index sets
(`exists_uncountable_not_isClosed_not_isSpaceable_compl`); adding the local countable-generation
condition $Y \cap X_0 \subseteq Y_0$ on a closed subspace $X_0 \le X$ where $Y \cap X_0$ is not
closed restores $\widetilde{X} \setminus \widetilde{Y}_0 = \widetilde{X} \setminus (Y \cap
\widetilde{X})$ and yields `isSpaceable_compl_span_iUnion_range_of_exists_closed_countable` and
`isSpaceable_compl_span_iUnion_range_of_exists_countable_span`.
-/

public section

namespace Papers.arxiv_2510_11332

open Filter Set Topology
open scoped Cardinal ENNReal NNReal Pointwise

/-- Compatibility alias for `PaperLib.Set.IsSpaceable` in `_root_.Set`. -/
abbrev _root_.Set.IsSpaceable (𝕜 : Type*) [DivisionRing 𝕜] {V : Type*} [AddCommGroup V]
    [Module 𝕜 V] [TopologicalSpace V] (A : Set V) : Prop :=
  PaperLib.Set.IsSpaceable 𝕜 A

/-! ### Private analytic and topological helpers -/

private theorem seminorm_finset_sum_le
    {𝕜 F₀ ι : Type*} [SeminormedRing 𝕜] [AddCommGroup F₀] [Module 𝕜 F₀]
    (q : Seminorm 𝕜 F₀) (t : Finset ι) (g : ι → F₀) :
    q (∑ m ∈ t, g m) ≤ ∑ m ∈ t, q (g m) := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (map_add_le_add q (g a) (∑ m ∈ s, g m)).trans (add_le_add_right ih _)

private theorem summable_of_monotone_seminorms
    {𝕜 U : Type*} [RCLike 𝕜] [AddCommGroup U] [Module 𝕜 U] [UniformSpace U]
    [IsUniformAddGroup U] [CompleteSpace U]
    {q : ℕ → Seminorm 𝕜 U} (hq_mono : Monotone q) (hq : WithSeminorms q)
    {g : ℕ → U} {w : ℕ → ℝ} (hw : Summable w)
    (hg : ∀ k m : ℕ, k ≤ m → q k (g m) ≤ w m) :
    Summable g := by
  rw [summable_iff_vanishing]
  intro V hV
  obtain ⟨⟨S, r⟩, hr, hSr⟩ := hq.hasBasis_zero_ball.mem_iff.mp hV
  let K : ℕ := S.sup id
  have hK : ∀ i ∈ S, i ≤ K := fun i hi ↦ Finset.le_sup (f := id) hi
  obtain ⟨A, hA⟩ := cauchySeq_finset_iff_sum_vanishing.mp hw.hasSum.cauchySeq
    (Metric.ball (0 : ℝ) r) (Metric.ball_mem_nhds 0 hr)
  refine ⟨A ∪ Finset.range K, fun t ht ↦ hSr ?_⟩
  rw [Seminorm.mem_ball_zero]
  refine Seminorm.finset_sup_apply_lt hr fun i hi ↦ ?_
  have htA : Disjoint t A := Disjoint.mono_right Finset.subset_union_left ht
  have htK : ∀ m ∈ t, K ≤ m := by
    intro m hm
    by_contra hlt
    exact Finset.disjoint_left.mp (Disjoint.mono_right Finset.subset_union_right ht)
      hm (Finset.mem_range.mpr (Nat.lt_of_not_ge hlt))
  have hsum_le : q i (∑ m ∈ t, g m) ≤ ∑ m ∈ t, w m := by
    calc
      q i (∑ m ∈ t, g m) ≤ ∑ m ∈ t, q i (g m) := seminorm_finset_sum_le (q i) t g
      _ ≤ ∑ m ∈ t, q K (g m) := Finset.sum_le_sum fun m _ ↦ hq_mono (hK i hi) (g m)
      _ ≤ ∑ m ∈ t, w m := Finset.sum_le_sum fun m hm ↦ hg K m (htK m hm)
  have hw_nonneg : 0 ≤ ∑ m ∈ t, w m := Finset.sum_nonneg fun m hm ↦
    (apply_nonneg (q K) (g m)).trans (hg K m (htK m hm))
  have hw_lt : ∑ m ∈ t, w m < r := by
    have hball := hA t htA
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hw_nonneg] at hball
    exact hball
  exact hsum_le.trans_lt hw_lt

private theorem separableSpace_of_closure_span
    {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [UniformSpace X]
    [hX : IsFrechetSpace 𝕜 X] (xStar : X) (y : ℕ → X)
    {Xsub : Submodule 𝕜 X}
    (hXsub : (Xsub : Set X) = closure (Submodule.span 𝕜 (insert xStar (Set.range y)) : Set X)) :
    TopologicalSpace.SeparableSpace Xsub := by
  have := hX.isUniformAddGroup
  let V : Submodule 𝕜 X := Submodule.span 𝕜 (insert xStar (Set.range y))
  have hV_le : V ≤ Xsub := fun v hv ↦ by
    rw [← SetLike.mem_coe, hXsub]
    exact subset_closure hv
  have : Nonempty 𝕜 := ⟨0⟩
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq 𝕜
  let gen : ℕ → Xsub := fun m ↦
    Nat.casesOn m
      ⟨xStar, hV_le (Submodule.subset_span (Set.mem_insert xStar _))⟩
      fun j ↦ ⟨y j, hV_le (Submodule.subset_span (Set.mem_insert_of_mem xStar ⟨j, rfl⟩))⟩
  let enum : List (ℕ × ℕ) → Xsub := fun L ↦ (L.map fun p ↦ d p.1 • gen p.2).sum
  let R : Set Xsub := Set.range enum
  refine ⟨⟨R, Set.countable_range enum, ?_⟩⟩
  have hZero : (0 : Xsub) ∈ closure R := subset_closure ⟨[], rfl⟩
  have hAddR : ∀ {a b : Xsub}, a ∈ R → b ∈ R → a + b ∈ R := by
    rintro _ _ ⟨L₁, rfl⟩ ⟨L₂, rfl⟩
    exact ⟨L₁ ++ L₂, by simp [enum, List.map_append, List.sum_append]⟩
  have hAdd : ∀ {a b : Xsub}, a ∈ closure R → b ∈ closure R → a + b ∈ closure R := by
    intro a b ha hb
    have hcont : Continuous fun p : Xsub × Xsub ↦ p.1 + p.2 := continuous_add
    have hab : (a, b) ∈ closure (R ×ˢ R) := by
      rw [closure_prod_eq]
      exact ⟨ha, hb⟩
    refine closure_minimal ?_ isClosed_closure
      (image_closure_subset_closure_image hcont
        (Set.mem_image_of_mem (fun p : Xsub × Xsub ↦ p.1 + p.2) hab))
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    exact subset_closure (hAddR hu hv)
  have hSmulGen : ∀ (c : 𝕜) (m : ℕ), c • gen m ∈ closure R := by
    intro c m
    have hcont : Continuous fun t : 𝕜 ↦ t • gen m := continuous_id.smul continuous_const
    refine closure_minimal ?_ isClosed_closure
      (image_closure_subset_closure_image hcont
        (Set.mem_image_of_mem (fun t : 𝕜 ↦ t • gen m) (hd c)))
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact subset_closure ⟨[(i, m)], by simp [enum]⟩
  have hSumMem : ∀ (s : Finset ℕ) (f : ℕ → Xsub),
      (∀ i ∈ s, f i ∈ closure R) → (∑ i ∈ s, f i) ∈ closure R := by
    intro s f hf
    induction s using Finset.induction with
    | empty => simpa using hZero
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact hAdd (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
  have hSpanSub : (Submodule.span 𝕜 (Set.range gen) : Set Xsub) ⊆ closure R := by
    intro w hw
    rcases Finsupp.mem_span_range_iff_exists_finsupp.mp hw with ⟨c, rfl⟩
    rw [Finsupp.sum]
    exact hSumMem c.support (fun m ↦ c m • gen m) fun m _ ↦ hSmulGen (c m) m
  intro z
  have hz_cl : (z : X) ∈ closure (V : Set X) := by
    have hz_mem : (z : X) ∈ (Xsub : Set X) := z.2
    rwa [hXsub] at hz_mem
  have hV_sub : (V : Set X) ⊆ Subtype.val '' (Submodule.span 𝕜 (Set.range gen) : Set Xsub) := by
    intro v hv
    refine Submodule.span_induction ?_
      ⟨0, Submodule.zero_mem _, rfl⟩
      (fun a₁ a₂ _ _ ⟨u₁, hu₁, h₁⟩ ⟨u₂, hu₂, h₂⟩ ↦
        ⟨u₁ + u₂, Submodule.add_mem _ hu₁ hu₂, by simp [h₁, h₂]⟩)
      (fun c a _ ⟨u, hu, h⟩ ↦
        ⟨c • u, Submodule.smul_mem _ c hu, by simp [h]⟩) hv
    rintro v (rfl | ⟨j, rfl⟩)
    · exact ⟨gen 0, Submodule.subset_span ⟨0, rfl⟩, rfl⟩
    · exact ⟨gen (j + 1), Submodule.subset_span ⟨j + 1, rfl⟩, rfl⟩
  have hz_img : (z : X) ∈ closure (Subtype.val '' (Submodule.span 𝕜 (Set.range gen) : Set Xsub)) :=
    closure_mono hV_sub hz_cl
  have hz_span : z ∈ closure (Submodule.span 𝕜 (Set.range gen) : Set Xsub) := by
    rwa [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
  exact closure_minimal hSpanSub isClosed_closure hz_span

/-- Open-mapping seminorm-ball approximation lemma for continuous linear maps between Fréchet
spaces: if `LinearMap.range Φ ≠ ⊤`, at least one generating seminorm unit ball has image whose
closure is not a neighborhood of `0`. -/
private theorem exists_seminorm_image_closedBall_not_mem_nhds
    {𝕜 U F₀ : Type*} [RCLike 𝕜]
    [AddCommGroup U] [Module 𝕜 U] [UniformSpace U] [hU : IsFrechetSpace 𝕜 U]
    [AddCommGroup F₀] [Module 𝕜 F₀] [UniformSpace F₀] [hF : IsFrechetSpace 𝕜 F₀]
    (Φ : U →L[𝕜] F₀) (hΦ : LinearMap.range Φ.toLinearMap ≠ ⊤)
    {q : ℕ → Seminorm 𝕜 U} (hq_mono : Monotone q) (hq : WithSeminorms q) :
    ∃ m₀ : ℕ, closure (Φ '' ((q m₀).closedBall 0 1)) ∉ 𝓝 (0 : F₀) := by
  by_contra! hAll
  have := hU.isUniformAddGroup
  have := hU.completeSpace
  have := hF.isUniformAddGroup
  have := hF.t2Space
  obtain ⟨p, hp_mono, hp⟩ := IsFrechetSpace.exists_monotone_nat (𝕜 := 𝕜) (E := F₀)
  let D : ℕ → ℝ → Set F₀ := fun m r ↦ closure (Φ '' ((q m).closedBall 0 r))
  have hD_nhds : ∀ (m : ℕ) {r : ℝ}, 0 < r → D m r ∈ 𝓝 (0 : F₀) := by
    intro m r hr
    let c : 𝕜 := (r : 𝕜)
    have hc : c ≠ 0 := RCLike.ofReal_ne_zero.mpr hr.ne'
    have hc_norm : ‖c‖ = r := by rw [RCLike.norm_ofReal, abs_of_pos hr]
    have hpre : (fun y : F₀ ↦ c⁻¹ • y) ⁻¹' D m 1 ∈ 𝓝 (0 : F₀) :=
      (continuous_const_smul c⁻¹).continuousAt.preimage_mem_nhds (by simpa using hAll m)
    refine Filter.mem_of_superset hpre fun y hy ↦ ?_
    have hy1 : c⁻¹ • y ∈ D m 1 := hy
    have himg := image_closure_subset_closure_image (continuous_const_smul c)
      (Set.mem_image_of_mem (fun w : F₀ ↦ c • w) hy1)
    rw [smul_inv_smul₀ hc] at himg
    refine closure_mono ?_ himg
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨c • u, ?_, map_smul Φ c u⟩
    rw [(q m).mem_closedBall_zero] at hu ⊢
    rw [map_smul_eq_mul, hc_norm]
    exact mul_le_of_le_one_right hr.le hu
  let r : ℕ → ℝ := fun j ↦ (1 / 2 : ℝ) ^ (j + 1)
  have hr_pos : ∀ j : ℕ, 0 < r j := fun j ↦ pow_pos (by norm_num) (j + 1)
  have hStep : ∀ (j : ℕ) (y : F₀), y ∈ D j (r j) →
      ∃ u : U, q j u ≤ r j ∧ y - Φ u ∈ D (j + 1) (r (j + 1)) ∧ p j (y - Φ u) < r j := by
    intro j y hy
    let V : Set F₀ := D (j + 1) (r (j + 1)) ∩ (p j).ball 0 (r j)
    have hV : V ∈ 𝓝 (0 : F₀) := Filter.inter_mem (hD_nhds (j + 1) (hr_pos (j + 1)))
      ((p j).ball_mem_nhds (hp.continuous_seminorm j) (hr_pos j))
    have hSubCont : Continuous fun z : F₀ ↦ y - z := continuous_const.sub continuous_id
    have hPre : {z : F₀ | y - z ∈ V} ∈ 𝓝 y :=
      hSubCont.continuousAt.preimage_mem_nhds (by simpa [V] using hV)
    obtain ⟨z, hzPre, u, huBall, rfl⟩ := mem_closure_iff_nhds.mp hy _ hPre
    rw [(q j).mem_closedBall_zero] at huBall
    have hzBall : p j (y - Φ u) < r j := by
      have hmem := hzPre.2
      rwa [Seminorm.mem_ball_zero] at hmem
    exact ⟨u, huBall, hzPre.1, hzBall⟩
  have hSubRange : D 0 (r 0) ⊆ (LinearMap.range Φ.toLinearMap : Set F₀) := by
    classical
    intro x hx
    let State (j : ℕ) := {y : F₀ // y ∈ D j (r j)}
    let nextU : ∀ (j : ℕ) (st : State j), U := fun j st ↦ (hStep j st.1 st.2).choose
    let nextState : ∀ (j : ℕ), State j → State (j + 1) := fun j st ↦
      ⟨st.1 - Φ (nextU j st), (hStep j st.1 st.2).choose_spec.2.1⟩
    let stSeq : ∀ j : ℕ, State j := Nat.rec ⟨x, hx⟩ nextState
    let rem : ℕ → F₀ := fun j ↦ (stSeq j).1
    let u : ℕ → U := fun j ↦ nextU j (stSeq j)
    have hrem_zero : rem 0 = x := rfl
    have hrem_succ : ∀ j : ℕ, rem (j + 1) = rem j - Φ (u j) := fun _ ↦ rfl
    have hu_le : ∀ j : ℕ, q j (u j) ≤ r j :=
      fun j ↦ (hStep j (stSeq j).1 (stSeq j).2).choose_spec.1
    have hrem_lt : ∀ j : ℕ, p j (rem (j + 1)) < r j :=
      fun j ↦ (hStep j (stSeq j).1 (stSeq j).2).choose_spec.2.2
    have hr_sum : Summable r := by
      have hgeom : Summable fun j : ℕ ↦ (1 / 2 : ℝ) ^ j :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      simpa [r, pow_succ'] using hgeom.mul_left (1 / 2 : ℝ)
    have hu_sum : Summable u :=
      summable_of_monotone_seminorms hq_mono hq hr_sum fun k j hkj ↦
        (hq_mono hkj (u j)).trans (hu_le j)
    let uTot : U := ∑' j : ℕ, u j
    have hΦ_tend : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n, Φ (u j)) atTop (𝓝 (Φ uTot)) :=
      (Φ.hasSum hu_sum.hasSum).tendsto_sum_nat
    have htele : ∀ n : ℕ, (∑ j ∈ Finset.range n, Φ (u j)) = x - rem n := by
      intro n
      induction n with
      | zero => simp [hrem_zero]
      | succ n ih =>
        rw [Finset.sum_range_succ, ih, hrem_succ]
        abel
    have hrem_tend : Tendsto rem atTop (𝓝 (0 : F₀)) := by
      rw [hp.tendsto_nhds]
      intro i ε hε
      have hr_tend : Tendsto r atTop (𝓝 (0 : ℝ)) := by
        have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
          (by norm_num) (by norm_num)
        exact h0.comp (tendsto_add_atTop_nat 1)
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hr_tend.eventually (gt_mem_nhds hε))
      refine eventually_atTop.mpr ⟨max i N + 1, fun n hn ↦ ?_⟩
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel (by omega)).symm⟩
      have hm_max : max i N ≤ m := Nat.le_of_succ_le_succ hn
      rw [sub_zero]
      exact (hp_mono ((le_max_left i N).trans hm_max) (rem (m + 1))).trans_lt
        ((hrem_lt m).trans (hN m ((le_max_right i N).trans hm_max)))
    have hsub_tend : Tendsto (fun n : ℕ ↦ x - rem n) atTop (𝓝 x) := by
      simpa using tendsto_const_nhds.sub hrem_tend
    simp_rw [htele] at hΦ_tend
    exact ⟨uTot, tendsto_nhds_unique hΦ_tend hsub_tend⟩
  apply hΦ
  rw [eq_top_iff]
  intro z _
  have hscale_tend : Tendsto (fun n : ℕ ↦ (((1 / 2 : ℝ) ^ n : ℝ) : 𝕜) • z) atTop (𝓝 (0 : F₀)) := by
    have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 (0 : ℝ)) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h𝕜 : Tendsto (fun n : ℕ ↦ (((1 / 2 : ℝ) ^ n : ℝ) : 𝕜)) atTop (𝓝 (((0 : ℝ) : 𝕜))) :=
      RCLike.continuous_ofReal.continuousAt.tendsto.comp hpow
    simpa only [RCLike.ofReal_zero, zero_smul] using h𝕜.smul_const z
  obtain ⟨n, hn⟩ := (hscale_tend.eventually (hD_nhds 0 (hr_pos 0))).exists
  have hmem := hSubRange hn
  have hpow_pos : 0 < (1 / 2 : ℝ) ^ n := pow_pos (by norm_num) n
  have hc_ne : (((1 / 2 : ℝ) ^ n : ℝ) : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hpow_pos.ne'
  have hz_eq : z = (((1 / 2 : ℝ) ^ n : ℝ) : 𝕜)⁻¹ • ((((1 / 2 : ℝ) ^ n : ℝ) : 𝕜) • z) := by
    rw [inv_smul_smul₀ hc_ne]
  rw [hz_eq]
  exact (LinearMap.range Φ.toLinearMap).smul_mem _ hmem

/-! ### Core separable-subspace synthesis for countable operator families -/

private theorem isUnboundedDualSet_polar_image_closedBall
    {𝕜 U F₀ : Type*} [RCLike 𝕜]
    [AddCommGroup U] [Module 𝕜 U] [UniformSpace U] [hU : IsFrechetSpace 𝕜 U]
    [AddCommGroup F₀] [Module 𝕜 F₀] [UniformSpace F₀] [hF : IsFrechetSpace 𝕜 F₀]
    (Φ : U →L[𝕜] F₀) (q : Seminorm 𝕜 U)
    (hNotNhds : closure (Φ '' (q.closedBall 0 1)) ∉ 𝓝 (0 : F₀)) :
    IsUnboundedDualSet 𝕜 (StrongDual.polar 𝕜 (Φ '' (q.closedBall 0 1))) ∧
      ∀ y ∈ LinearMap.range Φ.toLinearMap, ∃ C : ℝ,
        ∀ f ∈ StrongDual.polar 𝕜 (Φ '' (q.closedBall 0 1)), ‖f y‖ ≤ C := by
  open ComplexOrder in
  have := hU.isUniformAddGroup
  have := hF.isUniformAddGroup
  let : Module ℝ U := Module.compHom U (algebraMap ℝ 𝕜)
  have : IsScalarTower ℝ 𝕜 U := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let : Module ℝ F₀ := Module.compHom F₀ (algebraMap ℝ 𝕜)
  have : IsScalarTower ℝ 𝕜 F₀ := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : LocallyConvexSpace ℝ F₀ := IsFrechetSpace.locallyConvexSpace (𝕜 := 𝕜) (E := F₀)
  let s : Set F₀ := Φ '' (q.closedBall 0 1)
  have hs_bal : Balanced 𝕜 s := by
    rw [balanced_iff_smul_mem]
    rintro c hc _ ⟨u, hu, rfl⟩
    exact ⟨c • u, (q.balanced_closedBall_zero 1).smul_mem hc hu, map_smul Φ c u⟩
  have hs_conv : Convex 𝕜 s := by
    rw [convex_RCLike_iff_convex_real]
    exact (q.convex_closedBall 0 1).linear_image (Φ.toLinearMap.restrictScalars ℝ)
  have hs_abs : AbsConvex 𝕜 s := ⟨hs_bal, hs_conv⟩
  have hs_ne : s.Nonempty := ⟨0, 0, q.mem_closedBall_self zero_le_one, map_zero Φ⟩
  let Eset : Set (F₀ →L[𝕜] 𝕜) := StrongDual.polar 𝕜 s
  have hPolAbs : AbsConvex 𝕜 Eset := LinearMap.polar_AbsConvex s
  have hZero : (0 : F₀ →L[𝕜] 𝕜) ∈ Eset := by simp [Eset, StrongDual.mem_polar_iff]
  refine ⟨⟨hPolAbs.1, convex_RCLike_iff_convex_real.mp hPolAbs.2, hZero, ?_⟩, ?_⟩
  · rintro ⟨qF, hqF_cont, hqF_bdd⟩
    have hBallNhds : qF.closedBall 0 (1 / 2) ∈ 𝓝 (0 : F₀) :=
      Filter.mem_of_superset (qF.ball_mem_nhds hqF_cont (by norm_num))
        (Seminorm.ball_subset_closedBall _ _ _)
    have hNotSub : ¬ qF.closedBall 0 (1 / 2) ⊆ closure s :=
      fun hsub ↦ hNotNhds (Filter.mem_of_superset hBallNhds hsub)
    rw [Set.not_subset] at hNotSub
    obtain ⟨x₀, hx₀_ball, hx₀_nmem⟩ := hNotSub
    rw [qF.mem_closedBall_zero] at hx₀_ball
    obtain ⟨f, hf_pol, hf_gt⟩ := hs_abs.exists_mem_polar_norm_apply_gt_one hs_ne hx₀_nmem
    have hle : ‖f x₀‖ ≤ 1 / 2 := (hqF_bdd f hf_pol x₀).trans hx₀_ball
    linarith
  · rintro y ⟨u, rfl⟩
    let C : ℝ := q u + 1
    have hC_pos : 0 < C := add_pos_of_nonneg_of_pos (apply_nonneg q u) zero_lt_one
    refine ⟨C, fun f hf ↦ ?_⟩
    rw [StrongDual.mem_polar_iff] at hf
    let c : 𝕜 := ((C : ℝ) : 𝕜)⁻¹
    have hc_mem : Φ (c • u) ∈ s := by
      refine ⟨c • u, ?_, rfl⟩
      rw [q.mem_closedBall_zero, map_smul_eq_mul, norm_inv, RCLike.norm_ofReal,
        abs_of_pos hC_pos]
      have hle : q u ≤ C := le_add_of_nonneg_right zero_le_one
      exact (inv_mul_le_iff₀ hC_pos).mpr (by linarith)
    have hbound := hf (Φ (c • u)) hc_mem
    rw [map_smul, map_smul, smul_eq_mul, norm_mul, norm_inv, RCLike.norm_ofReal,
      abs_of_pos hC_pos] at hbound
    simpa using (inv_mul_le_iff₀ hC_pos).mp hbound

private theorem exists_closed_inf_dim_le_span_closure_compl
    {𝕜 X : Type*} [RCLike 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [UniformSpace X] [hX : IsFrechetSpace 𝕜 X]
    {Z : ℕ → Type*} [∀ n, AddCommGroup (Z n)] [∀ n, Module 𝕜 (Z n)]
    [∀ n, UniformSpace (Z n)] [hZ : ∀ n, IsFrechetSpace 𝕜 (Z n)]
    (T : ∀ n, Z n →L[𝕜] X)
    {xStar : X} {y : ℕ → X}
    (hxStar : xStar ∉ Submodule.span 𝕜 (⋃ n : ℕ, Set.range (T n)))
    (hy : ∀ j, y j ∈ Submodule.span 𝕜 (⋃ n : ℕ, Set.range (T n)))
    (hy_tend : Tendsto y atTop (𝓝 xStar)) :
    ∃ M : Submodule 𝕜 X,
      (M : Set X) ⊆ closure (Submodule.span 𝕜 (insert xStar (Set.range y)) : Set X) ∧
      IsClosed (M : Set X) ∧
      ℵ₀ ≤ Module.rank 𝕜 M ∧
      (M : Set X) ⊆
        ((Submodule.span 𝕜 (⋃ n : ℕ, Set.range (T n)) : Submodule 𝕜 X) : Set X)ᶜ ∪ {0} := by
  classical
  open ComplexOrder in
  have := hX.isUniformAddGroup
  have := hX.t2Space
  have : ∀ n, IsUniformAddGroup (Z n) := fun n ↦ (hZ n).isUniformAddGroup
  let Y : Submodule 𝕜 X := Submodule.span 𝕜 (⋃ n : ℕ, Set.range (T n))
  let V : Submodule 𝕜 X := Submodule.span 𝕜 (insert xStar (Set.range y))
  let Xsub : Submodule 𝕜 X := V.topologicalClosure
  have hXsub_closed : IsClosed (Xsub : Set X) := V.isClosed_topologicalClosure
  have hXsub_coe : (Xsub : Set X) = closure (V : Set X) := V.topologicalClosure_coe
  have : IsFrechetSpace 𝕜 Xsub := IsFrechetSpace.submodule_of_isClosed hXsub_closed
  have : TopologicalSpace.SeparableSpace Xsub :=
    separableSpace_of_closure_span xStar y hXsub_coe
  have := IsFrechetSpace.isUniformAddGroup (𝕜 := 𝕜) (E := Xsub)
  have := IsFrechetSpace.t2Space (𝕜 := 𝕜) (E := Xsub)
  let Ysub : Submodule 𝕜 Xsub := Y.comap Xsub.subtype
  obtain ⟨pX, _, hpX⟩ := IsFrechetSpace.exists_monotone_nat (𝕜 := 𝕜) (E := X)
  choose pZ _ hpZ using fun n ↦ IsFrechetSpace.exists_monotone_nat (𝕜 := 𝕜) (E := Z n)
  have hE_frechet : IsFrechetSpace 𝕜 (OperatorSumSpace pX pZ T) :=
    OperatorSumSpace.isFrechetSpace hpX hpZ
  have := hE_frechet.isUniformAddGroup
  let S : ∀ N : ℕ, OperatorSumSpace pX pZ T →L[𝕜] X :=
    fun N ↦ OperatorSumSpace.partialSumOp (pX := pX) (T := T) hpZ N
  let U : ∀ N : ℕ, Submodule 𝕜 (OperatorSumSpace pX pZ T) :=
    fun N ↦ Xsub.comap (S N).toLinearMap
  have hU_closed : ∀ N : ℕ, IsClosed (U N : Set (OperatorSumSpace pX pZ T)) :=
    fun N ↦ hXsub_closed.preimage (S N).continuous
  have hU_frechet : ∀ N : ℕ, IsFrechetSpace 𝕜 (U N) :=
    fun N ↦ IsFrechetSpace.submodule_of_isClosed (hU_closed N)
  let Φ : ∀ N : ℕ, U N →L[𝕜] Xsub :=
    fun N ↦ ((S N).comp (U N).subtypeL).codRestrict Xsub fun u ↦ u.2
  have hΦ_coe : ∀ (N : ℕ) (u : U N), (((Φ N).toLinearMap u : Xsub) : X) = S N u.1 :=
    fun _ _ ↦ rfl
  let R : ℕ → Submodule 𝕜 Xsub := fun N ↦ LinearMap.range (Φ N).toLinearMap
  have hS_ext : ∀ {N M : ℕ} (hNM : N ≤ M) (z : OperatorSumSpace pX pZ T),
      ∃ z' : OperatorSumSpace pX pZ T, S M z' = S N z := by
    intro N M hNM z
    let z' : OperatorSumSpace pX pZ T :=
      ∑ n ∈ Finset.range (N + 1), OperatorSumSpace.single (T := T) hpX hpZ n (z n)
    refine ⟨z', ?_⟩
    simp only [S, OperatorSumSpace.partialSumOp_apply]
    rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hNM))]
    · refine Finset.sum_congr rfl fun k hk ↦ congr_arg (T k) ?_
      rw [OperatorSumSpace.coe_sum, Finset.sum_eq_single k]
      · exact OperatorSumSpace.single_apply_self hpX hpZ k (z k)
      · intro j _ hjk; exact OperatorSumSpace.single_apply_of_ne hpX hpZ hjk.symm (z j)
      · intro hk'; exact (hk' hk).elim
    · intro k _ hkN
      have h0 : z' k = 0 := by
        rw [OperatorSumSpace.coe_sum]
        refine Finset.sum_eq_zero fun j hj ↦
          OperatorSumSpace.single_apply_of_ne hpX hpZ ?_ (z j)
        intro hkj; exact hkN (hkj ▸ hj)
      rw [h0, map_zero]
  have hR_mono : Monotone R := by
    rintro N M hNM _ ⟨u, rfl⟩
    obtain ⟨z', hz'⟩ := hS_ext hNM u.1
    exact ⟨⟨z', by change S M z' ∈ Xsub; rw [hz']; exact u.2⟩,
      Subtype.ext (by rw [hΦ_coe, hz', ← hΦ_coe])⟩
  have hR_union : (⋃ N : ℕ, (R N : Set Xsub)) = (Ysub : Set Xsub) := by
    ext w
    simp only [Set.mem_iUnion, SetLike.mem_coe, Ysub, Y, Submodule.mem_comap,
      Submodule.subtype_apply]
    rw [← SetLike.mem_coe, ← OperatorSumSpace.iUnion_range_partialSumOp hpX hpZ, Set.mem_iUnion]
    refine ⟨fun ⟨N, u, hu⟩ ↦ ⟨N, u.1, congr_arg Subtype.val hu⟩, fun ⟨N, z, hz⟩ ↦ ?_⟩
    exact ⟨N, ⟨z, by change S N z ∈ Xsub; rw [hz]; exact w.2⟩, Subtype.ext hz⟩
  have hR_le_Ysub : ∀ N : ℕ, R N ≤ Ysub := by
    intro N w hw
    have hwU : w ∈ (⋃ k : ℕ, (R k : Set Xsub)) := Set.mem_iUnion.mpr ⟨N, hw⟩
    rwa [hR_union] at hwU
  let xStar' : Xsub := ⟨xStar, V.le_topologicalClosure
    (Submodule.subset_span (Set.mem_insert xStar _))⟩
  let y' : ℕ → Xsub := fun j ↦ ⟨y j, V.le_topologicalClosure
    (Submodule.subset_span (Set.mem_insert_of_mem xStar ⟨j, rfl⟩))⟩
  have hy'_mem : ∀ j : ℕ, y' j ∈ Ysub := fun j ↦ hy j
  have hy'_tend : Tendsto y' atTop (𝓝 xStar') :=
    Topology.IsInducing.subtypeVal.tendsto_nhds_iff.mpr hy_tend
  have hYsub_dense : Dense (Ysub : Set Xsub) := by
    have hxStar'_cl : xStar' ∈ Ysub.topologicalClosure := by
      rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
      exact mem_closure_of_tendsto hy'_tend (Eventually.of_forall fun j ↦ hy'_mem j)
    let K : Submodule 𝕜 X := Ysub.topologicalClosure.map Xsub.subtype
    have hK_closed : IsClosed (K : Set X) := by
      rw [Submodule.map_coe]
      exact hXsub_closed.isClosedEmbedding_subtypeVal.isClosedMap _
        Ysub.isClosed_topologicalClosure
    have hGenK : insert xStar (Set.range y) ⊆ (K : Set X) := by
      rintro v (rfl | ⟨j, rfl⟩)
      · exact ⟨xStar', hxStar'_cl, rfl⟩
      · exact ⟨y' j, Ysub.le_topologicalClosure (hy'_mem j), rfl⟩
    have hXsubK : (Xsub : Set X) ⊆ (K : Set X) := by
      rw [hXsub_coe]
      exact closure_minimal (Submodule.span_le.mpr hGenK) hK_closed
    intro w
    rw [← Submodule.topologicalClosure_coe]
    obtain ⟨u, hu, hu_eq⟩ := hXsubK w.2
    rwa [← Subtype.ext hu_eq]
  have hR_ne_top : ∀ N : ℕ, R N ≠ ⊤ := by
    intro N hTop
    have hx_in : xStar' ∈ R N := hTop ▸ Submodule.mem_top
    exact hxStar (hR_le_Ysub N hx_in)
  have hM_in_Xsub : ∃ M : Submodule 𝕜 Xsub, IsClosed (M : Set Xsub) ∧ ℵ₀ ≤ Module.rank 𝕜 M ∧
      (M : Set Xsub) ⊆ (Ysub : Set Xsub)ᶜ ∪ {0} := by
    by_cases hExDense : ∃ N₀ : ℕ, Dense (R N₀ : Set Xsub)
    · obtain ⟨N₀, hDense₀⟩ := hExDense
      let R' : ℕ → Submodule 𝕜 Xsub := fun n ↦ R (N₀ + n)
      have hDR' : ∀ n : ℕ, R N₀ ≤ R' n := fun n ↦ hR_mono (Nat.le_add_right N₀ n)
      have hUnion' : (⋃ n : ℕ, (R' n : Set Xsub)) = (Ysub : Set Xsub) := by
        refine Set.Subset.antisymm ?_ ?_
        · rw [← hR_union]
          rintro w ⟨_, ⟨n, rfl⟩, hw⟩
          exact Set.mem_iUnion.mpr ⟨N₀ + n, hw⟩
        · rw [← hR_union]
          rintro w ⟨_, ⟨N, rfl⟩, hw⟩
          exact Set.mem_iUnion.mpr ⟨N, hR_mono (Nat.le_add_left N N₀) hw⟩
      have hChooseℰ : ∀ n : ℕ, ∃ Eset : Set (Xsub →L[𝕜] 𝕜),
          IsUnboundedDualSet 𝕜 Eset ∧ ∀ w ∈ R' n, ∃ C : ℝ, ∀ f ∈ Eset, ‖f w‖ ≤ C := by
        intro n
        have : IsFrechetSpace 𝕜 (U (N₀ + n)) := hU_frechet (N₀ + n)
        obtain ⟨q_n, hqn_mono, hqn⟩ :=
          IsFrechetSpace.exists_monotone_nat (𝕜 := 𝕜) (E := U (N₀ + n))
        obtain ⟨m₀, hm₀⟩ := exists_seminorm_image_closedBall_not_mem_nhds
          (Φ (N₀ + n)) (hR_ne_top (N₀ + n)) hqn_mono hqn
        exact ⟨StrongDual.polar 𝕜 ((Φ (N₀ + n)) '' ((q_n m₀).closedBall 0 1)),
          isUnboundedDualSet_polar_image_closedBall (Φ (N₀ + n)) (q_n m₀) hm₀⟩
      choose ℰ hℰ_spec using hChooseℰ
      obtain ⟨M, hM_cl, hM_rk, hM_sub⟩ :=
        exists_closed_inf_dim_disjoint_iUnion_of_isUnboundedDualSet
          (R N₀) hDense₀ R' hDR' ℰ (fun n ↦ (hℰ_spec n).1) (fun n ↦ (hℰ_spec n).2)
      rw [hUnion'] at hM_sub
      exact ⟨M, hM_cl, hM_rk, hM_sub⟩
    · push Not at hExDense
      let : Module ℝ Xsub := Module.compHom Xsub (algebraMap ℝ 𝕜)
      have : IsScalarTower ℝ 𝕜 Xsub := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
      have : LocallyConvexSpace ℝ Xsub := IsFrechetSpace.locallyConvexSpace (𝕜 := 𝕜) (E := Xsub)
      obtain ⟨p, hp_mono, hp⟩ := IsFrechetSpace.exists_monotone_nat (𝕜 := 𝕜) (E := Xsub)
      have hChooseFG : ∀ N : ℕ, ∃ (w : Xsub) (g : Xsub →L[𝕜] 𝕜),
          p N w < (1 / 2 : ℝ) ^ N ∧ (∀ u ∈ R N, g u = 0) ∧ ((N + 1 : ℕ) : ℝ) < ‖g w‖ := by
        intro N
        let K_N : Submodule 𝕜 Xsub := (R N).topologicalClosure
        have hKN_ne_top : (K_N : Set Xsub) ≠ Set.univ := by
          intro hUniv
          apply hExDense N
          rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe]
          exact hUniv
        obtain ⟨z_N, hz_N⟩ := Set.nonempty_compl.mpr hKN_ne_top
        rw [Set.mem_compl_iff, SetLike.mem_coe] at hz_N
        let scale : ℝ := (2 : ℝ) ^ (N + 1) * (p N z_N + 1)
        have hscale_pos : 0 < scale :=
          mul_pos (pow_pos zero_lt_two (N + 1)) (add_pos_of_nonneg_of_pos (apply_nonneg _ _)
            zero_lt_one)
        let c : 𝕜 := (scale : 𝕜)⁻¹
        have hc_ne : (scale : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hscale_pos.ne'
        let w_N : Xsub := c • z_N
        have hw_not_mem : w_N ∉ closure (K_N : Set Xsub) := by
          rw [(R N).isClosed_topologicalClosure.closure_eq, SetLike.mem_coe]
          intro hw_in
          apply hz_N
          have heq : z_N = (scale : 𝕜) • w_N := by
            dsimp [w_N, c]
            rw [smul_inv_smul₀ hc_ne]
          rw [heq]
          exact K_N.smul_mem _ hw_in
        have hw_lt : p N w_N < (1 / 2 : ℝ) ^ N := by
          have hp_eval : p N w_N = scale⁻¹ * p N z_N := by
            rw [map_smul_eq_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos hscale_pos]
          rw [hp_eval]
          have h2 : scale⁻¹ * p N z_N < scale⁻¹ * (p N z_N + 1) :=
            mul_lt_mul_of_pos_left (lt_add_one _) (inv_pos.mpr hscale_pos)
          have h3 : scale⁻¹ * (p N z_N + 1) = (1 / 2 : ℝ) ^ (N + 1) := by
            dsimp [scale]
            have hp1_ne : p N z_N + 1 ≠ 0 := by positivity
            field_simp [hp1_ne]
            rw [← mul_pow]
            norm_num
          have h4 : (1 / 2 : ℝ) ^ (N + 1) ≤ (1 / 2 : ℝ) ^ N :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ N)
          linarith
        have hKN_abs : AbsConvex 𝕜 (K_N : Set Xsub) := by
          refine ⟨?_, K_N.convex⟩
          rw [balanced_iff_smul_mem]
          intro a _ u hu
          exact K_N.smul_mem a hu
        obtain ⟨f_N, hf_pol, hf_gt⟩ :=
          hKN_abs.exists_mem_polar_norm_apply_gt_one ⟨0, K_N.zero_mem⟩ hw_not_mem
        have hf_vanish : ∀ u ∈ R N, f_N u = 0 := by
          intro u hu
          have huK : u ∈ K_N := (R N).le_topologicalClosure hu
          by_contra hne
          have hpos : 0 < ‖f_N u‖ := norm_pos_iff.mpr hne
          let a : 𝕜 := ((2 / ‖f_N u‖ : ℝ) : 𝕜)
          rw [StrongDual.mem_polar_iff] at hf_pol
          have hle := hf_pol (a • u) (K_N.smul_mem a huK)
          rw [map_smul, smul_eq_mul, norm_mul, RCLike.norm_ofReal,
            abs_of_pos (div_pos zero_lt_two hpos), div_mul_cancel₀ _ hpos.ne'] at hle
          linarith
        let g_N : Xsub →L[𝕜] 𝕜 := ((N + 1 : ℕ) : 𝕜) • f_N
        refine ⟨w_N, g_N, hw_lt, fun u hu ↦ by simp [g_N, hf_vanish u hu], ?_⟩
        rw [smul_apply, smul_eq_mul, norm_mul, RCLike.norm_natCast]
        have hN_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
        simpa using mul_lt_mul_of_pos_left hf_gt hN_pos
      choose wSeq gSeq hwg using hChooseFG
      let Eset : Set (Xsub →L[𝕜] 𝕜) := absConvexHull 𝕜 (Set.range gSeq)
      have hE_abs : AbsConvex 𝕜 Eset := absConvex_absConvexHull
      have hE_ne : Eset.Nonempty := ⟨gSeq 0, subset_absConvexHull (Set.mem_range_self 0)⟩
      have hE_unb : IsUnboundedDualSet 𝕜 Eset := by
        refine ⟨hE_abs.1, convex_RCLike_iff_convex_real.mp hE_abs.2,
          hE_abs.1.zero_mem hE_ne, ?_⟩
        rintro ⟨qF, hqF_cont, hqF_bdd⟩
        have hw_tend : Tendsto wSeq atTop (𝓝 (0 : Xsub)) := by
          rw [hp.tendsto_nhds]
          intro i ε hε
          have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 (0 : ℝ)) :=
            tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
          obtain ⟨K, hK⟩ := eventually_atTop.mp (hpow.eventually (gt_mem_nhds hε))
          refine eventually_atTop.mpr ⟨max i K, fun n hn ↦ ?_⟩
          rw [sub_zero]
          exact (hp_mono ((le_max_left i K).trans hn) (wSeq n)).trans_lt
            (((hwg n).1).trans (hK n ((le_max_right i K).trans hn)))
        have hqF_tend : Tendsto (fun n : ℕ ↦ qF (wSeq n)) atTop (𝓝 (0 : ℝ)) := by
          simpa only [Function.comp_def, map_zero] using
            hqF_cont.continuousAt.tendsto.comp hw_tend
        obtain ⟨N, hN_lt⟩ := (hqF_tend.eventually (gt_mem_nhds zero_lt_one)).exists
        have hg_mem : gSeq N ∈ Eset := subset_absConvexHull (Set.mem_range_self N)
        have hle := hqF_bdd (gSeq N) hg_mem (wSeq N)
        have hgt := (hwg N).2.2
        have hN1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
        linarith
      have hE_bdd : ∀ u ∈ Ysub, ∃ C : ℝ, ∀ f ∈ Eset, ‖f u‖ ≤ C := by
        intro u hu
        have huU : u ∈ (⋃ N : ℕ, (R N : Set Xsub)) := by rwa [hR_union]
        rcases Set.mem_iUnion.mp huU with ⟨N₀, huN₀⟩
        let C : ℝ := ∑ n ∈ Finset.range N₀, ‖gSeq n u‖
        have hC_nn : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
        let B : Set (Xsub →L[𝕜] 𝕜) := {f | ‖f u‖ ≤ C}
        have hB_abs : AbsConvex 𝕜 B := by
          refine ⟨?_, ?_⟩
          · rw [balanced_iff_smul_mem]
            intro a ha f hf
            change ‖(a • f) u‖ ≤ C
            rw [smul_apply, smul_eq_mul, norm_mul]
            exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans hf
          · rw [convex_RCLike_iff_convex_real]
            intro f₁ hf₁ f₂ hf₂ a b ha hb hab
            change ‖(a • f₁ + b • f₂) u‖ ≤ C
            rw [add_apply, smul_apply, smul_apply]
            calc
              ‖a • f₁ u + b • f₂ u‖ ≤ ‖a • f₁ u‖ + ‖b • f₂ u‖ := norm_add_le _ _
              _ = a * ‖f₁ u‖ + b * ‖f₂ u‖ := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
              _ ≤ a * C + b * C := add_le_add
                (mul_le_mul_of_nonneg_left hf₁ ha) (mul_le_mul_of_nonneg_left hf₂ hb)
              _ = (a + b) * C := (add_mul a b C).symm
              _ = C := by rw [hab, one_mul]
        have hSubB : Eset ⊆ B := by
          refine absConvexHull_min ?_ hB_abs
          rintro _ ⟨n, rfl⟩
          change ‖gSeq n u‖ ≤ C
          by_cases hlt : n < N₀
          · exact Finset.single_le_sum (fun m _ ↦ norm_nonneg (gSeq m u))
              (Finset.mem_range.mpr hlt)
          · rw [(hwg n).2.1 u (hR_mono (Nat.le_of_not_lt hlt) huN₀), norm_zero]
            exact hC_nn
        exact ⟨C, fun f hf ↦ hSubB hf⟩
      obtain ⟨M, hM_cl, hM_rk, hM_sub⟩ :=
        exists_closed_inf_dim_disjoint_iUnion_of_isUnboundedDualSet
          Ysub hYsub_dense (fun _ ↦ Ysub) (fun _ ↦ le_rfl) (fun _ ↦ Eset)
          (fun _ ↦ hE_unb) (fun _ ↦ hE_bdd)
      rw [Set.iUnion_const] at hM_sub
      exact ⟨M, hM_cl, hM_rk, hM_sub⟩
  obtain ⟨M, hM_closed, hM_rank, hM_sub⟩ := hM_in_Xsub
  let M' : Submodule 𝕜 X := M.map Xsub.subtype
  refine ⟨M', ?_, ?_, ?_, ?_⟩
  · rw [← hXsub_coe]
    rintro _ ⟨u, _, rfl⟩
    exact u.2
  · rw [Submodule.map_coe]
    exact hXsub_closed.isClosedEmbedding_subtypeVal.isClosedMap _ hM_closed
  · rwa [← (M.equivMapOfInjective Xsub.subtype Subtype.val_injective).rank_eq]
  · rintro _ ⟨u, huM, rfl⟩
    rcases hM_sub huM with huNotY | huZero
    · exact Or.inl huNotY
    · rw [Set.mem_singleton_iff] at huZero
      exact Or.inr (congr_arg Subtype.val huZero)

/-! ### Countable families of Fréchet spaces and Drewnowski's theorem -/

/-- Spaceability of the complement of the span of ranges of a countable sequence of continuous
linear operators between Fréchet spaces when that span is not closed. -/
theorem isSpaceable_compl_span_iUnion_range_nat
    {𝕜 X : Type*} [RCLike 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [UniformSpace X] [hX : IsFrechetSpace 𝕜 X]
    {Z : ℕ → Type*} [∀ n, AddCommGroup (Z n)] [∀ n, Module 𝕜 (Z n)]
    [∀ n, UniformSpace (Z n)] [∀ n, IsFrechetSpace 𝕜 (Z n)]
    (T : ∀ n, Z n →L[𝕜] X)
    (hY : ¬ IsClosed ((Submodule.span 𝕜 (⋃ n : ℕ, Set.range (T n)) : Submodule 𝕜 X) : Set X)) :
    ((Submodule.span 𝕜 (⋃ n : ℕ, Set.range (T n)) : Submodule 𝕜 X) : Set X)ᶜ.IsSpaceable 𝕜 := by
  have := hX.firstCountableTopology
  let Y : Submodule 𝕜 X := Submodule.span 𝕜 (⋃ n : ℕ, Set.range (T n))
  have hNotSub : ¬ closure (Y : Set X) ⊆ (Y : Set X) :=
    fun hsub ↦ hY (closure_subset_iff_isClosed.mp hsub)
  rw [Set.not_subset] at hNotSub
  obtain ⟨xStar, hxCl, hxNotY⟩ := hNotSub
  obtain ⟨y, hy_mem, hy_tend⟩ := mem_closure_iff_seq_limit.mp hxCl
  obtain ⟨M, _, hM_cl, hM_rk, hM_sub⟩ :=
    exists_closed_inf_dim_le_span_closure_compl T hxNotY hy_mem hy_tend
  exact PaperLib.Set.isSpaceable_iff.mpr ⟨M, hM_cl, hM_rk, hM_sub⟩

/-- Drewnowski's spaceability theorem for a single continuous linear operator between Fréchet
spaces: if the range of `T` is not closed, then `(Set.range T)ᶜ` is spaceable. -/
theorem isSpaceable_compl_range_of_not_isClosed
    {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsFrechetSpace 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] [UniformSpace F] [IsFrechetSpace 𝕜 F]
    (T : E →L[𝕜] F) (hT : ¬ IsClosed (Set.range T)) :
    (Set.range T)ᶜ.IsSpaceable 𝕜 := by
  have hEq : ((Submodule.span 𝕜 (⋃ _ : ℕ, Set.range T) : Submodule 𝕜 F) : Set F) =
      Set.range T := by
    rw [Set.iUnion_const]
    change ((Submodule.span 𝕜 (LinearMap.range T.toLinearMap : Set F) : Submodule 𝕜 F) : Set F) =
      Set.range T
    rw [Submodule.span_eq]
    rfl
  rw [← hEq] at hT ⊢
  exact isSpaceable_compl_span_iUnion_range_nat (fun _ : ℕ ↦ T) hT

/-- Explicit closed infinite-dimensional subspace form of Drewnowski's theorem: if a continuous
linear operator `T : E →L[𝕜] F` between Fréchet spaces does not have closed range, then `F`
contains a closed infinite-dimensional subspace `M` with `(M : Set F) \ {0} ⊆ (Set.range T)ᶜ`. -/
theorem exists_closed_inf_dim_subspace_compl_range
    {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsFrechetSpace 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] [UniformSpace F] [IsFrechetSpace 𝕜 F]
    (T : E →L[𝕜] F) (hT : ¬ IsClosed (Set.range T)) :
    ∃ M : Submodule 𝕜 F, IsClosed (M : Set F) ∧ ℵ₀ ≤ Module.rank 𝕜 M ∧
      (M : Set F) \ {0} ⊆ (Set.range T)ᶜ := by
  obtain ⟨M, hcl, hrk, hsub⟩ :=
    PaperLib.Set.isSpaceable_iff.mp (isSpaceable_compl_range_of_not_isClosed T hT)
  exact ⟨M, hcl, hrk, fun x ⟨hxM, hx0⟩ ↦ (hsub hxM).resolve_right hx0⟩

/-- Spaceability of the complement of the span of ranges of continuous linear operators indexed by
an arbitrary countable type `[Countable I]` between Fréchet spaces. -/
theorem isSpaceable_compl_span_iUnion_range_of_countable
    {𝕜 I X : Type*} [RCLike 𝕜] [Countable I]
    [AddCommGroup X] [Module 𝕜 X] [UniformSpace X] [hX : IsFrechetSpace 𝕜 X]
    {Z : I → Type*} [∀ i, AddCommGroup (Z i)] [∀ i, Module 𝕜 (Z i)]
    [∀ i, UniformSpace (Z i)] [∀ i, IsFrechetSpace 𝕜 (Z i)]
    (T : ∀ i, Z i →L[𝕜] X)
    (hY : ¬ IsClosed ((Submodule.span 𝕜 (⋃ i : I, Set.range (T i)) : Submodule 𝕜 X) : Set X)) :
    ((Submodule.span 𝕜 (⋃ i : I, Set.range (T i)) : Submodule 𝕜 X) : Set X)ᶜ.IsSpaceable 𝕜 := by
  have := hX.t2Space
  rcases isEmpty_or_nonempty I with hEmpty | hNe
  · exfalso
    apply hY
    have hBot : (Submodule.span 𝕜 (⋃ i : I, Set.range (T i)) : Submodule 𝕜 X) = ⊥ := by
      simp [Set.iUnion_of_empty]
    rw [hBot, Submodule.bot_coe]
    exact isClosed_singleton
  · obtain ⟨σ, hσ⟩ := exists_surjective_nat I
    have hUnion : (⋃ n : ℕ, Set.range (T (σ n))) = ⋃ i : I, Set.range (T i) :=
      hσ.iUnion_comp fun i ↦ Set.range (T i)
    rw [← hUnion] at hY ⊢
    exact isSpaceable_compl_span_iUnion_range_nat (fun n ↦ T (σ n)) hY

/-! ### Arbitrary (possibly uncountable) families: reduction, repaired theorems, counterexample -/

/-- For an arbitrary (possibly uncountable) family of continuous linear operators `(T i)_{i : I}`
between Fréchet spaces whose range span `Y` is not closed, there exists a nonempty countable subset
`I₀ ⊆ I` whose restricted range span `Y₀ = span (⋃ i ∈ I₀, range (T i))` is already not closed and
has spaceable complement `X \ Y₀`. -/
theorem exists_countable_subset_not_isClosed_and_isSpaceable_compl
    {𝕜 I X : Type*} [RCLike 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [UniformSpace X] [hX : IsFrechetSpace 𝕜 X]
    {Z : I → Type*} [∀ i, AddCommGroup (Z i)] [∀ i, Module 𝕜 (Z i)]
    [∀ i, UniformSpace (Z i)] [∀ i, IsFrechetSpace 𝕜 (Z i)]
    (T : ∀ i, Z i →L[𝕜] X)
    (hY : ¬ IsClosed ((Submodule.span 𝕜 (⋃ i : I, Set.range (T i)) : Submodule 𝕜 X) : Set X)) :
    ∃ I₀ : Set I, I₀.Nonempty ∧ I₀.Countable ∧
      ¬ IsClosed ((Submodule.span 𝕜 (⋃ i ∈ I₀, Set.range (T i)) : Submodule 𝕜 X) : Set X) ∧
      ((Submodule.span 𝕜 (⋃ i ∈ I₀, Set.range (T i)) : Submodule 𝕜 X) : Set X)ᶜ.IsSpaceable 𝕜 := by
  classical
  have := hX.firstCountableTopology
  have := hX.t2Space
  let Y : Submodule 𝕜 X := Submodule.span 𝕜 (⋃ i : I, Set.range (T i))
  have hNotSub : ¬ closure (Y : Set X) ⊆ (Y : Set X) :=
    fun hsub ↦ hY (closure_subset_iff_isClosed.mp hsub)
  rw [Set.not_subset] at hNotSub
  obtain ⟨xStar, hxCl, hxNotY⟩ := hNotSub
  obtain ⟨y, hy_mem, hy_tend⟩ := mem_closure_iff_seq_limit.mp hxCl
  have hFinset : ∀ j : ℕ, ∃ s : Finset I,
      y j ∈ Submodule.span 𝕜 (⋃ i ∈ (s : Set I), Set.range (T i)) := by
    intro j
    refine Submodule.span_induction ?_
      ⟨∅, by simp⟩
      (fun a₁ a₂ _ _ ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ ↦ by
        refine ⟨s₁ ∪ s₂, Submodule.add_mem _ (Submodule.span_mono ?_ hs₁)
          (Submodule.span_mono ?_ hs₂)⟩
        · exact Set.biUnion_subset_biUnion_left (Finset.coe_subset.mpr Finset.subset_union_left)
        · exact Set.biUnion_subset_biUnion_left (Finset.coe_subset.mpr Finset.subset_union_right))
      (fun c a _ ⟨s, hs⟩ ↦ ⟨s, Submodule.smul_mem _ c hs⟩) (hy_mem j)
    intro v hv
    rcases Set.mem_iUnion.mp hv with ⟨i₀, hi₀⟩
    exact ⟨{i₀}, Submodule.subset_span (by simpa using hi₀)⟩
  choose s hs using hFinset
  let I₀ : Set I := ⋃ j : ℕ, (s j : Set I)
  have hI₀_count : I₀.Countable := Set.countable_iUnion fun j ↦ (s j).countable_toSet
  let Y₀ : Submodule 𝕜 X := Submodule.span 𝕜 (⋃ i ∈ I₀, Set.range (T i))
  have hY₀_le : Y₀ ≤ Y :=
    Submodule.span_mono (Set.iUnion₂_subset fun i _ ↦ Set.subset_iUnion (fun j ↦ Set.range (T j)) i)
  have hy_Y₀ : ∀ j : ℕ, y j ∈ Y₀ := fun j ↦
    Submodule.span_mono (Set.biUnion_subset_biUnion_left
      (Set.subset_iUnion (fun k ↦ (s k : Set I)) j)) (hs j)
  have hx_clY₀ : xStar ∈ closure (Y₀ : Set X) :=
    mem_closure_of_tendsto hy_tend (Eventually.of_forall fun j ↦ hy_Y₀ j)
  have hx_notY₀ : xStar ∉ Y₀ := fun hx ↦ hxNotY (hY₀_le hx)
  have hY₀_not_closed : ¬ IsClosed (Y₀ : Set X) :=
    fun hcl ↦ hx_notY₀ (by rwa [hcl.closure_eq] at hx_clY₀)
  have hI₀_ne : I₀.Nonempty := by
    by_contra hEmpty
    rw [Set.not_nonempty_iff_eq_empty] at hEmpty
    apply hY₀_not_closed
    have hBot : Y₀ = ⊥ := by simp [Y₀, hEmpty]
    rw [hBot, Submodule.bot_coe]
    exact isClosed_singleton
  obtain ⟨σ, hσ⟩ := hI₀_count.exists_eq_range hI₀_ne
  have hUnion : (⋃ n : ℕ, Set.range (T (σ n))) = ⋃ i ∈ I₀, Set.range (T i) := by
    rw [hσ]
    ext x
    simp
  refine ⟨I₀, hI₀_ne, hI₀_count, hY₀_not_closed, ?_⟩
  change (Y₀ : Set X)ᶜ.IsSpaceable 𝕜
  have hEq : (Y₀ : Set X) =
      ((Submodule.span 𝕜 (⋃ n : ℕ, Set.range (T (σ n))) : Submodule 𝕜 X) : Set X) := by
    simp [Y₀, hUnion]
  rw [hEq]
  rw [hEq] at hY₀_not_closed
  exact isSpaceable_compl_span_iUnion_range_nat (fun n ↦ T (σ n)) hY₀_not_closed

/-- Sharp repaired spaceability theorem for an arbitrary (possibly uncountable) family of
continuous linear operators `(T i : Z i →L[𝕜] X)_{i : I}` between Fréchet spaces: if there exist a
closed subspace `X₀ ≤ X` and a countable index subset `I₀ ⊆ I` such that `Y ∩ X₀` is not closed in
`X₀` and `Y ⊓ X₀ ≤ span (⋃ i ∈ I₀, range (T i))`, then `X \ Y` is spaceable. -/
theorem isSpaceable_compl_span_iUnion_range_of_exists_closed_countable
    {𝕜 I X : Type*} [RCLike 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [UniformSpace X] [hX : IsFrechetSpace 𝕜 X]
    {Z : I → Type*} [∀ i, AddCommGroup (Z i)] [∀ i, Module 𝕜 (Z i)]
    [∀ i, UniformSpace (Z i)] [∀ i, IsFrechetSpace 𝕜 (Z i)]
    (T : ∀ i, Z i →L[𝕜] X)
    {X₀ : Submodule 𝕜 X} (hX₀ : IsClosed (X₀ : Set X))
    {I₀ : Set I} (hI₀ : I₀.Countable)
    (hNotClosed : ¬ IsClosed
      ((((Submodule.span 𝕜 (⋃ i : I, Set.range (T i))).comap X₀.subtype :
        Submodule 𝕜 X₀) : Set X₀)))
    (hSub : Submodule.span 𝕜 (⋃ i : I, Set.range (T i)) ⊓ X₀ ≤
      Submodule.span 𝕜 (⋃ i ∈ I₀, Set.range (T i))) :
    ((Submodule.span 𝕜 (⋃ i : I, Set.range (T i)) : Submodule 𝕜 X) : Set X)ᶜ.IsSpaceable 𝕜 := by
  have := hX.isUniformAddGroup
  have := hX.t2Space
  have : IsFrechetSpace 𝕜 X₀ := IsFrechetSpace.submodule_of_isClosed hX₀
  have := IsFrechetSpace.firstCountableTopology (𝕜 := 𝕜) (E := X₀)
  have := IsFrechetSpace.t2Space (𝕜 := 𝕜) (E := X₀)
  let Y : Submodule 𝕜 X := Submodule.span 𝕜 (⋃ i : I, Set.range (T i))
  let Y_X₀ : Submodule 𝕜 X₀ := Y.comap X₀.subtype
  have hI₀_ne : I₀.Nonempty := by
    by_contra hEmpty
    rw [Set.not_nonempty_iff_eq_empty] at hEmpty
    apply hNotClosed
    have hBot : Y_X₀ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      have hxInf : (x : X) ∈ Y ⊓ X₀ := ⟨hx, x.2⟩
      have hxSpan := hSub hxInf
      rw [hEmpty, Set.biUnion_empty, Submodule.span_empty, Submodule.mem_bot] at hxSpan
      exact Subtype.ext hxSpan
    change IsClosed (Y_X₀ : Set X₀)
    rw [hBot, Submodule.bot_coe]
    exact isClosed_singleton
  obtain ⟨σ, hσ⟩ := hI₀.exists_eq_range hI₀_ne
  let Y₀ : Submodule 𝕜 X := Submodule.span 𝕜 (⋃ n : ℕ, Set.range (T (σ n)))
  have hUnion : (⋃ n : ℕ, Set.range (T (σ n))) = ⋃ i ∈ I₀, Set.range (T i) := by
    rw [hσ]
    ext x
    simp
  have hSub₀ : Y ⊓ X₀ ≤ Y₀ := by
    simpa [Y₀, hUnion] using hSub
  have hY₀_le_Y : Y₀ ≤ Y := by
    rw [show Y₀ = Submodule.span 𝕜 (⋃ i ∈ I₀, Set.range (T i)) by simp [Y₀, hUnion]]
    exact Submodule.span_mono
      (Set.iUnion₂_subset fun i _ ↦ Set.subset_iUnion (fun j ↦ Set.range (T j)) i)
  have hNotSubCl : ¬ closure (Y_X₀ : Set X₀) ⊆ (Y_X₀ : Set X₀) :=
    fun hcl ↦ hNotClosed (closure_subset_iff_isClosed.mp hcl)
  rw [Set.not_subset] at hNotSubCl
  obtain ⟨x₀, hx₀_cl, hx₀_not⟩ := hNotSubCl
  obtain ⟨y₀, hy₀_mem, hy₀_tend⟩ := mem_closure_iff_seq_limit.mp hx₀_cl
  have hx₀_notY₀ : (x₀ : X) ∉ Y₀ := fun hx ↦ hx₀_not (hY₀_le_Y hx)
  have hy₀_Y₀ : ∀ j : ℕ, (y₀ j : X) ∈ Y₀ := fun j ↦ hSub₀ ⟨hy₀_mem j, (y₀ j).2⟩
  have hy₀_tendX : Tendsto (fun j : ℕ ↦ (y₀ j : X)) atTop (𝓝 (x₀ : X)) :=
    continuous_subtype_val.continuousAt.tendsto.comp hy₀_tend
  obtain ⟨M, hM_le, hM_cl, hM_rk, hM_sub⟩ :=
    exists_closed_inf_dim_le_span_closure_compl (fun n ↦ T (σ n)) hx₀_notY₀ hy₀_Y₀ hy₀_tendX
  have hClosure_le_X₀ :
      closure (Submodule.span 𝕜 (insert (x₀ : X) (Set.range fun j : ℕ ↦ (y₀ j : X))) : Set X) ⊆
        (X₀ : Set X) := by
    refine closure_minimal ?_ hX₀
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    rintro _ (rfl | ⟨j, rfl⟩)
    · exact x₀.2
    · exact (y₀ j).2
  have hM_le_X₀ : M ≤ X₀ := hM_le.trans hClosure_le_X₀
  refine PaperLib.Set.isSpaceable_iff.mpr ⟨M, hM_cl, hM_rk, fun m hm ↦ ?_⟩
  by_cases hm0 : m = 0
  · exact Or.inr hm0
  · refine Or.inl fun hmY ↦ ?_
    have hmY₀ : m ∈ Y₀ := hSub₀ ⟨hmY, hM_le_X₀ hm⟩
    rcases hM_sub hm with hNotY₀ | hZero
    · exact hNotY₀ hmY₀
    · exact hm0 hZero

/-- Specialization of `isSpaceable_compl_span_iUnion_range_of_exists_closed_countable` to `X₀ = ⊤`:
if an arbitrary (possibly uncountable) family of continuous linear operators `(T i)_{i : I}` between
Fréchet spaces has non-closed range span `Y` and a countable subfamily `I₀ ⊆ I` already spans `Y`,
then `X \ Y` is spaceable. -/
theorem isSpaceable_compl_span_iUnion_range_of_exists_countable_span
    {𝕜 I X : Type*} [RCLike 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [UniformSpace X] [IsFrechetSpace 𝕜 X]
    {Z : I → Type*} [∀ i, AddCommGroup (Z i)] [∀ i, Module 𝕜 (Z i)]
    [∀ i, UniformSpace (Z i)] [∀ i, IsFrechetSpace 𝕜 (Z i)]
    (T : ∀ i, Z i →L[𝕜] X)
    (hY : ¬ IsClosed ((Submodule.span 𝕜 (⋃ i : I, Set.range (T i)) : Submodule 𝕜 X) : Set X))
    (hCount : ∃ I₀ : Set I, I₀.Countable ∧
      Submodule.span 𝕜 (⋃ i : I, Set.range (T i)) ≤
        Submodule.span 𝕜 (⋃ i ∈ I₀, Set.range (T i))) :
    ((Submodule.span 𝕜 (⋃ i : I, Set.range (T i)) : Submodule 𝕜 X) : Set X)ᶜ.IsSpaceable 𝕜 := by
  obtain ⟨I₀, hI₀, hLe⟩ := hCount
  let Y : Submodule 𝕜 X := Submodule.span 𝕜 (⋃ i : I, Set.range (T i))
  refine isSpaceable_compl_span_iUnion_range_of_exists_closed_countable T
    (X₀ := ⊤) isClosed_univ hI₀ ?_ (inf_le_left.trans hLe)
  intro hClosedTop
  apply hY
  have hHomeo : IsClosed (((⊤ : Submodule 𝕜 X).subtype ''
      ((Y.comap (⊤ : Submodule 𝕜 X).subtype : Submodule 𝕜 (⊤ : Submodule 𝕜 X)) : Set _))) :=
    isClosed_univ.isClosedEmbedding_subtypeVal.isClosedMap _ hClosedTop
  have hImgEq : ((⊤ : Submodule 𝕜 X).subtype ''
      ((Y.comap (⊤ : Submodule 𝕜 X).subtype : Submodule 𝕜 (⊤ : Submodule 𝕜 X)) : Set _)) =
      (Y : Set X) := by
    ext x
    simp
  rwa [hImgEq] at hHomeo

/-! ### Non-normable Fréchet counterexample and concrete witnesses -/

private theorem isFrechetSpace_nat_arrow (𝕜 : Type*) [RCLike 𝕜] :
    IsFrechetSpace 𝕜 (ℕ → 𝕜) :=
  @IsFrechetSpace.pi 𝕜 ℕ _ inferInstance (fun _ ↦ 𝕜) _ _ _ fun _ ↦ IsFrechetSpace.of_normed

private theorem isFrechetSpace_nat_arrow_prod_lp (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞)
    [Fact (1 ≤ p)] :
    IsFrechetSpace 𝕜 ((ℕ → 𝕜) × lp (fun _ : ℕ ↦ 𝕜) p) := by
  have := isFrechetSpace_nat_arrow 𝕜
  have : IsFrechetSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p) := IsFrechetSpace.of_normed
  exact IsFrechetSpace.prod

private noncomputable def geometricVecL2 (𝕜 : Type*) [RCLike 𝕜] : lp (fun _ : ℕ ↦ 𝕜) 2 :=
  ⟨fun n ↦ ((2 : 𝕜)⁻¹) ^ n, by
    apply Memℓp.of_exponent_ge (q := 1) _ (by norm_num)
    apply memℓp_gen
    simpa [norm_pow, norm_inv] using summable_geometric_two⟩

private theorem geometricVecL2_not_mem_finiteSupportL2 (𝕜 : Type*) [RCLike 𝕜] :
    geometricVecL2 𝕜 ∉ TauCeti.finiteSupportL2 𝕜 := by
  rw [TauCeti.mem_finiteSupportL2_iff]
  simpa [Function.support, geometricVecL2] using (Set.infinite_univ (α := ℕ))

private theorem single_zero_mem_finiteSupportL2 (𝕜 : Type*) [RCLike 𝕜] :
    lp.single (E := fun _ : ℕ ↦ 𝕜) 2 0 (1 : 𝕜) ∈ TauCeti.finiteSupportL2 𝕜 ∧
      lp.single (E := fun _ : ℕ ↦ 𝕜) 2 0 (1 : 𝕜) ≠ 0 := by
  refine ⟨?_, ?_⟩
  · rw [TauCeti.mem_finiteSupportL2_iff]
    refine (Set.finite_singleton (0 : ℕ)).subset fun n hn ↦ ?_
    by_contra hne
    have hne0 : n ≠ 0 := by simpa using hne
    exact hn (by simp [lp.single_apply, Pi.single_eq_of_ne hne0])
  · intro h0
    have hval := congr_arg (fun z : lp (fun _ : ℕ ↦ 𝕜) 2 ↦ z 0) h0
    simp at hval

/-- Every continuous `𝕜`-seminorm on `(ℕ → 𝕜) × E` vanishes on a nonzero vector, certifying that
`(ℕ → 𝕜) × E` admits no continuous norm inducing its topology. -/
private theorem exists_ne_zero_seminorm_eq_zero_prod_nat_pi
    (𝕜 : Type*) [RCLike 𝕜] {E : Type*} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    (q : Seminorm 𝕜 ((ℕ → 𝕜) × E)) (hq : Continuous q) :
    ∃ x : (ℕ → 𝕜) × E, x ≠ 0 ∧ q x = 0 := by
  have hNhds : q.ball 0 1 ∈ 𝓝 (0 : (ℕ → 𝕜) × E) := q.ball_mem_nhds hq zero_lt_one
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hNhds
  obtain ⟨U₁, hU₁, U₂, hU₂, hSub⟩ := hNhds
  rw [nhds_pi, Filter.mem_pi] at hU₁
  obtain ⟨S, hS_fin, t, ht, hPiSub⟩ := hU₁
  let m : ℕ := hS_fin.toFinset.sup id + 1
  have hm_not : m ∉ S := by
    intro hm
    have hle : m ≤ hS_fin.toFinset.sup id := Finset.le_sup (f := id) (hS_fin.mem_toFinset.mpr hm)
    omega
  let e_m : ℕ → 𝕜 := Pi.single m 1
  let x : (ℕ → 𝕜) × E := (e_m, 0)
  have hx_ne : x ≠ 0 := by
    intro h0
    have hm1 : e_m m = 0 := congr_fun (congr_arg Prod.fst h0) m
    simp [e_m] at hm1
  refine ⟨x, hx_ne, ?_⟩
  by_contra hq_ne
  have hq_pos : 0 < q x := lt_of_le_of_ne (apply_nonneg q x) (Ne.symm hq_ne)
  let R : ℝ := (q x)⁻¹ + 1
  have hR_pos : 0 < R := add_pos (inv_pos.mpr hq_pos) zero_lt_one
  let c : 𝕜 := (R : 𝕜)
  have hcU₁ : c • e_m ∈ U₁ := by
    apply hPiSub
    intro i hi
    have him : i ≠ m := fun h ↦ hm_not (h ▸ hi)
    have hval : (c • e_m) i = 0 := by simp [e_m, Pi.single_eq_of_ne him]
    rw [hval]
    exact mem_of_mem_nhds (ht i)
  have hcU₂ : (0 : E) ∈ U₂ := mem_of_mem_nhds hU₂
  have hcBall : c • x ∈ q.ball 0 1 := hSub ⟨hcU₁, by simpa [x] using hcU₂⟩
  rw [Seminorm.mem_ball_zero, map_smul_eq_mul, RCLike.norm_ofReal, abs_of_pos hR_pos] at hcBall
  have hge : 1 < R * q x := by
    dsimp [R]
    rw [add_mul, inv_mul_cancel₀ hq_pos.ne', one_mul]
    linarith
  linarith

/-- Every continuous `𝕜`-seminorm on `ℕ → 𝕜` vanishes on a nonzero sequence, certifying that
`ℕ → 𝕜` is not normable. -/
private theorem exists_ne_zero_seminorm_eq_zero_nat_pi
    (𝕜 : Type*) [RCLike 𝕜] (q : Seminorm 𝕜 (ℕ → 𝕜)) (hq : Continuous q) :
    ∃ u : ℕ → 𝕜, u ≠ 0 ∧ q u = 0 := by
  let q' : Seminorm 𝕜 ((ℕ → 𝕜) × PUnit.{1}) :=
    q.comp (ContinuousLinearMap.fst 𝕜 (ℕ → 𝕜) PUnit.{1}).toLinearMap
  have hq' : Continuous q' := hq.comp continuous_fst
  obtain ⟨⟨u, _⟩, hx_ne, hq_zero⟩ := exists_ne_zero_seminorm_eq_zero_prod_nat_pi 𝕜 q' hq'
  exact ⟨u, fun hu0 ↦ hx_ne (Prod.ext hu0 (Subsingleton.elim _ _)), hq_zero⟩

/-- Genuine non-Banach Fréchet counterexample to the unmodified uncountable form of the operator
range spaceability statement: over any `[RCLike 𝕜]`, on the non-normable Fréchet space
`X = (ℕ → 𝕜) × lp (fun _ : ℕ ↦ 𝕜) 2`, there exist an uncountable index type `I`, non-normable
Fréchet domain spaces `Z i = (ℕ → 𝕜)`, and injective continuous linear operators
`T i : Z i →L[𝕜] X` whose range span `Y` is dense and non-closed in `X`, yet every submodule
`M ≤ X` avoiding `Y \ {0}` has dimension at most `1` (so `X \ Y` is not spaceable). -/
theorem exists_uncountable_not_isClosed_not_isSpaceable_compl.{u}
    (𝕜 : Type u) [RCLike 𝕜] :
    let X := (ℕ → 𝕜) × lp (fun _ : ℕ ↦ 𝕜) 2
    IsFrechetSpace 𝕜 X ∧
    (∀ q : Seminorm 𝕜 X, Continuous q → ∃ x ≠ 0, q x = 0) ∧
    ∃ (I : Type u) (_ : Uncountable I) (T : I → (ℕ → 𝕜) →L[𝕜] X),
      IsFrechetSpace 𝕜 (ℕ → 𝕜) ∧
      (∀ q : Seminorm 𝕜 (ℕ → 𝕜), Continuous q → ∃ u ≠ 0, q u = 0) ∧
      (∀ i : I, Function.Injective (T i)) ∧
      Dense ((Submodule.span 𝕜 (⋃ i : I, Set.range (T i)) : Submodule 𝕜 X) : Set X) ∧
      ¬ IsClosed ((Submodule.span 𝕜 (⋃ i : I, Set.range (T i)) : Submodule 𝕜 X) : Set X) ∧
      (∀ M : Submodule 𝕜 X,
        (M : Set X) ⊆ ((Submodule.span 𝕜 (⋃ i : I, Set.range (T i)) : Submodule 𝕜 X) : Set X)ᶜ ∪
          {0} → Module.rank 𝕜 M ≤ 1) ∧
      ¬ (((Submodule.span 𝕜 (⋃ i : I, Set.range (T i)) : Submodule 𝕜 X) : Set X)ᶜ).IsSpaceable
        𝕜 := by
  classical
  intro X
  let E2 := lp (fun _ : ℕ ↦ 𝕜) 2
  let Fsub : Submodule 𝕜 E2 := TauCeti.finiteSupportL2 𝕜
  let g₀ : E2 := geometricVecL2 𝕜
  have hg₀_not : g₀ ∉ Fsub := geometricVecL2_not_mem_finiteSupportL2 𝕜
  let q₀ : E2 ⧸ Fsub := Fsub.mkQ g₀
  have hq₀_ne : q₀ ≠ 0 := fun h0 ↦ hg₀_not ((Submodule.Quotient.mk_eq_zero Fsub).mp h0)
  let L₀ : Submodule 𝕜 (E2 ⧸ Fsub) := 𝕜 ∙ q₀
  obtain ⟨K, hCompl⟩ := Submodule.exists_isCompl L₀
  let H : Submodule 𝕜 E2 := K.comap Fsub.mkQ
  have hFsub_le_H : Fsub ≤ H := fun w hw ↦ by
    change Fsub.mkQ w ∈ K
    have hw0 : Fsub.mkQ w = 0 := by
      rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
      exact hw
    rw [hw0]
    exact K.zero_mem
  have hg₀_not_H : g₀ ∉ H := fun hgH ↦ hq₀_ne <| by
    have hmem : q₀ ∈ L₀ ⊓ K := ⟨Submodule.mem_span_singleton_self q₀, hgH⟩
    rwa [hCompl.inf_eq_bot, Submodule.mem_bot] at hmem
  have hDecomp : ∀ z : E2, ∃ c : 𝕜, z - c • g₀ ∈ H := fun z ↦ by
    rcases Submodule.mem_sup.mp (hCompl.sup_eq_top ▸ Submodule.mem_top : Fsub.mkQ z ∈ L₀ ⊔ K) with
      ⟨_, hl, k, hk, hlk⟩
    rcases Submodule.mem_span_singleton.mp hl with ⟨c, rfl⟩
    refine ⟨c, ?_⟩
    change Fsub.mkQ (z - c • g₀) ∈ K
    rwa [map_sub, map_smul, ← hlk, add_sub_cancel_left]
  obtain ⟨he0_F, he0_ne⟩ := single_zero_mem_finiteSupportL2 𝕜
  let e0 : E2 := lp.single 2 0 (1 : 𝕜)
  have he0_H : e0 ∈ H := hFsub_le_H he0_F
  let I_type : Type u := {h : E2 // h ∈ H ∧ h ≠ 0} × ULift.{u} ℝ
  have : Uncountable I_type :=
    Function.Injective.uncountable
      (f := fun t : ℝ ↦ (⟨e0, he0_H, he0_ne⟩, ULift.up t))
      fun _ _ h ↦ ULift.up.inj (Prod.mk.inj h).2
  let shiftCLM : (ℕ → 𝕜) →L[𝕜] (ℕ → 𝕜) :=
    ContinuousLinearMap.pi fun n : ℕ ↦ ContinuousLinearMap.proj (R := 𝕜) (n + 1)
  let eval0CLM : (ℕ → 𝕜) →L[𝕜] 𝕜 := ContinuousLinearMap.proj (R := 𝕜) (0 : ℕ)
  let T : I_type → (ℕ → 𝕜) →L[𝕜] X := fun i ↦ shiftCLM.prod (eval0CLM.smulRight i.1.1)
  have hT_inj : ∀ i : I_type, Function.Injective (T i) := fun i u₁ u₂ hEq ↦ by
    ext n
    cases n with
    | zero =>
      have hEq2 : u₁ 0 • i.1.1 = u₂ 0 • i.1.1 := congr_arg Prod.snd hEq
      have hsub : (u₁ 0 - u₂ 0) • i.1.1 = 0 := by rw [sub_smul, sub_eq_zero]; exact hEq2
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right i.1.2.2)
    | succ m => exact congr_fun (congr_arg Prod.fst hEq) m
  let Y : Submodule 𝕜 X := Submodule.span 𝕜 (⋃ i : I_type, Set.range (T i))
  let Y_target : Submodule 𝕜 X := (⊤ : Submodule 𝕜 (ℕ → 𝕜)).prod H
  have hY_eq : Y = Y_target := by
    refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨_, ⟨i, rfl⟩, u, rfl⟩
      exact ⟨trivial, H.smul_mem (u 0) i.1.2.1⟩
    · rintro ⟨v, w⟩ ⟨-, hwH⟩
      let i0 : I_type := (⟨e0, he0_H, he0_ne⟩, ULift.up 0)
      let u₁ : ℕ → 𝕜 := fun n ↦ Nat.casesOn n 0 v
      have hv0_mem : (v, (0 : E2)) ∈ Y := Submodule.subset_span <|
        Set.mem_iUnion.mpr ⟨i0, u₁, Prod.ext rfl (zero_smul 𝕜 e0)⟩
      by_cases hw0 : w = 0
      · exact hw0 ▸ hv0_mem
      · let iw : I_type := (⟨w, hwH, hw0⟩, ULift.up 0)
        let u₂ : ℕ → 𝕜 := fun n ↦ Nat.casesOn n 1 fun _ ↦ 0
        have h0w_mem : ((0 : ℕ → 𝕜), w) ∈ Y := Submodule.subset_span <|
          Set.mem_iUnion.mpr ⟨iw, u₂, Prod.ext rfl (one_smul 𝕜 w)⟩
        have hsum : (v, w) = (v, (0 : E2)) + ((0 : ℕ → 𝕜), w) := by ext <;> simp
        exact hsum ▸ Y.add_mem hv0_mem h0w_mem
  have hY_dense : Dense (Y : Set X) := by
    rw [hY_eq]
    exact dense_univ.prod ((TauCeti.dense_finiteSupportL2 𝕜).mono hFsub_le_H)
  have hY_not_closed : ¬ IsClosed (Y : Set X) := fun hcl ↦ by
    have hx_mem : ((0 : ℕ → 𝕜), g₀) ∈ closure (Y : Set X) := hY_dense ((0 : ℕ → 𝕜), g₀)
    rw [hcl.closure_eq, hY_eq] at hx_mem
    exact hg₀_not_H hx_mem.2
  have hRankLe : ∀ M : Submodule 𝕜 X, (M : Set X) ⊆ (Y : Set X)ᶜ ∪ {0} → Module.rank 𝕜 M ≤ 1 := by
    intro M hM
    by_cases hM_bot : M = ⊥
    · rw [hM_bot, rank_bot]
      exact zero_le
    · obtain ⟨m₀, hm₀M, hm₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM_bot
      obtain ⟨c₀, hc₀⟩ := hDecomp m₀.2
      have hc₀_ne : c₀ ≠ 0 := fun hc0 ↦ hm₀_ne <| (hM hm₀M).resolve_left <| not_not.mpr <| by
        rw [hY_eq]; subst hc0; exact ⟨trivial, by simpa using hc₀⟩
      have hSpan : M ≤ 𝕜 ∙ m₀ := fun m hmM ↦ by
        obtain ⟨c, hc⟩ := hDecomp m.2
        have hcomb_Y : c₀ • m - c • m₀ ∈ Y := by
          rw [hY_eq]
          refine ⟨trivial, ?_⟩
          have heq : (c₀ • m - c • m₀).2 = c₀ • (m.2 - c • g₀) - c • (m₀.2 - c₀ • g₀) := by
            change c₀ • m.2 - c • m₀.2 = c₀ • (m.2 - c • g₀) - c • (m₀.2 - c₀ • g₀)
            rw [smul_sub, smul_sub, smul_smul, smul_smul, mul_comm c₀ c]
            abel
          exact heq ▸ H.sub_mem (H.smul_mem c₀ hc) (H.smul_mem c hc₀)
        have hcomb_zero : c₀ • m - c • m₀ = 0 :=
          (hM (M.sub_mem (M.smul_mem c₀ hmM) (M.smul_mem c hm₀M))).resolve_left
            (not_not.mpr hcomb_Y)
        have hm_eq : m = (c₀⁻¹ * c) • m₀ := by
          rw [mul_smul, ← sub_eq_zero.mp hcomb_zero, inv_smul_smul₀ hc₀_ne]
        exact hm_eq ▸ Submodule.mem_span_singleton.mpr ⟨c₀⁻¹ * c, rfl⟩
      exact (rank_submodule_le_one_iff M).mpr ⟨m₀, hm₀M, hSpan⟩
  have hNotSpaceable : ¬ ((Y : Set X)ᶜ).IsSpaceable 𝕜 := by
    change ¬ PaperLib.Set.IsSpaceable 𝕜 (Y : Set X)ᶜ
    rw [PaperLib.Set.isSpaceable_iff]
    rintro ⟨M, -, hrk, hsub⟩
    exact (hrk.trans (hRankLe M hsub)).not_gt Cardinal.one_lt_aleph0
  exact ⟨isFrechetSpace_nat_arrow_prod_lp 𝕜 2, exists_ne_zero_seminorm_eq_zero_prod_nat_pi 𝕜,
    I_type, inferInstance, T, isFrechetSpace_nat_arrow 𝕜,
    exists_ne_zero_seminorm_eq_zero_nat_pi 𝕜, hT_inj, hY_dense, hY_not_closed,
    hRankLe, hNotSpaceable⟩

/-! ### Concrete non-Banach Fréchet witnesses for all three regimes -/

private theorem finset_sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, f i ^ (2 : ℝ)) ≤ (∑ i ∈ s, f i) ^ (2 : ℝ) := by
  classical
  simp_rw [Real.rpow_two]
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg fun i hi ↦
      hf i (Finset.mem_insert_of_mem hi)
    have hih := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    nlinarith

private noncomputable def lpOneToTwoCLM (𝕜 : Type*) [RCLike 𝕜] :
    lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2 :=
  (lp.linearMapOfLE 𝕜 (fun _ : ℕ ↦ 𝕜) (by norm_num : (1 : ℝ≥0∞) ≤ 2)).mkContinuous 1 fun f ↦ by
    rw [one_mul]
    refine lp.norm_le_of_forall_sum_le (by norm_num) (lp.norm_nonneg' f) fun s ↦ ?_
    have h1 := finset_sum_sq_le_sq_sum s (fun i ↦ ‖f i‖) fun i _ ↦ norm_nonneg _
    have h2 : ∑ i ∈ s, ‖f i‖ ≤ ‖f‖ := by
      simpa using lp.sum_rpow_le_norm_rpow (p := 1) (by norm_num) f s
    have h3 : (∑ i ∈ s, ‖f i‖) ^ (2 : ℝ) ≤ ‖f‖ ^ (2 : ℝ) :=
      Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) h2 (by norm_num)
    simpa using h1.trans h3

/-- Single-operator non-Banach Fréchet witness instantiating
`isSpaceable_compl_range_of_not_isClosed`:
`T : ((ℕ → 𝕜) × ℓ¹(ℕ, 𝕜)) →L[𝕜] ((ℕ → 𝕜) × ℓ²(ℕ, 𝕜))` given by `T (u, a) = (u, a)` acts between
genuinely non-normable Fréchet spaces, is injective with dense non-closed range, and has spaceable
complement. -/
theorem nonbanach_frechet_single_operator_witness (𝕜 : Type*) [RCLike 𝕜] :
    let E := (ℕ → 𝕜) × lp (fun _ : ℕ ↦ 𝕜) 1
    let F := (ℕ → 𝕜) × lp (fun _ : ℕ ↦ 𝕜) 2
    IsFrechetSpace 𝕜 E ∧ IsFrechetSpace 𝕜 F ∧
    (∀ q : Seminorm 𝕜 E, Continuous q → ∃ x ≠ 0, q x = 0) ∧
    (∀ q : Seminorm 𝕜 F, Continuous q → ∃ y ≠ 0, q y = 0) ∧
    ∃ T : E →L[𝕜] F,
      Function.Injective T ∧ Dense (Set.range T) ∧ ¬ IsClosed (Set.range T) ∧
      (Set.range T)ᶜ.IsSpaceable 𝕜 := by
  intro E F
  have hE : IsFrechetSpace 𝕜 E := isFrechetSpace_nat_arrow_prod_lp 𝕜 1
  have hF : IsFrechetSpace 𝕜 F := isFrechetSpace_nat_arrow_prod_lp 𝕜 2
  let T : E →L[𝕜] F := (ContinuousLinearMap.id 𝕜 (ℕ → 𝕜)).prodMap (lpOneToTwoCLM 𝕜)
  have hInj : Function.Injective T := by
    rintro ⟨u₁, a₁⟩ ⟨u₂, a₂⟩ hEq
    have hu : u₁ = u₂ := congr_arg Prod.fst hEq
    have ha := congr_arg Prod.snd hEq
    refine Prod.ext hu ?_
    ext n
    exact congr_arg (fun w : lp (fun _ : ℕ ↦ 𝕜) 2 ↦ w n) ha
  have hDense : Dense (Set.range T) := by
    have hSub : (Set.univ : Set (ℕ → 𝕜)) ×ˢ (TauCeti.finiteSupportL2 𝕜 : Set _) ⊆ Set.range T := by
      rintro ⟨u, w⟩ ⟨-, hw⟩
      change w ∈ TauCeti.finiteSupportL2 𝕜 at hw
      rw [TauCeti.mem_finiteSupportL2_iff] at hw
      have hw1 : Memℓp (w : ℕ → 𝕜) 1 := (memℓp_zero hw).of_exponent_ge zero_le_one
      exact ⟨(u, ⟨w, hw1⟩), Prod.ext rfl (by ext; rfl)⟩
    exact (dense_univ.prod (TauCeti.dense_finiteSupportL2 𝕜)).mono hSub
  have hNotClosed : ¬ IsClosed (Set.range T) := by
    intro hcl
    have hHarm2 : Memℓp (fun n : ℕ ↦ (((n + 1 : ℕ) : 𝕜)⁻¹)) 2 := by
      apply memℓp_gen
      simp only [ENNReal.toReal_ofNat]
      have hsq : (fun n : ℕ ↦ ‖(((n + 1 : ℕ) : 𝕜)⁻¹)‖ ^ (2 : ℝ)) =
          fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
        ext n
        rw [norm_inv, RCLike.norm_natCast, Real.rpow_two, inv_pow]
      rw [hsq]
      have hsum : Summable fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹ := by simp
      have hsum' : Summable fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
        exact_mod_cast (summable_nat_add_iff (f := fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) 1).mpr hsum
      exact hsum'
    let w : lp (fun _ : ℕ ↦ 𝕜) 2 := ⟨fun n : ℕ ↦ (((n + 1 : ℕ) : 𝕜)⁻¹), hHarm2⟩
    have hw_cl : ((0 : ℕ → 𝕜), w) ∈ closure (Set.range T) := hDense ((0 : ℕ → 𝕜), w)
    rw [hcl.closure_eq] at hw_cl
    rcases hw_cl with ⟨⟨_, a⟩, haEq⟩
    have ha_coe : (a : ℕ → 𝕜) = fun n : ℕ ↦ (((n + 1 : ℕ) : 𝕜)⁻¹) := by
      ext n
      exact congr_arg (fun z : lp (fun _ : ℕ ↦ 𝕜) 2 ↦ z n) (congr_arg Prod.snd haEq)
    have ha_sum : Summable fun n : ℕ ↦ ‖a n‖ := by
      simpa using (lp.memℓp a).summable (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)
    rw [ha_coe] at ha_sum
    have hHarm1 : Summable fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ)⁻¹) := by
      refine ha_sum.congr fun n ↦ ?_
      rw [norm_inv, RCLike.norm_natCast]
    have hShift : Summable fun n : ℕ ↦ 1 / (n : ℝ) ^ 1 := by
      simpa [one_div] using (summable_nat_add_iff 1).mp (by simpa using hHarm1)
    exact (lt_irrefl 1) ((Real.summable_one_div_nat_pow (p := 1)).mp hShift)
  exact ⟨hE, hF, exists_ne_zero_seminorm_eq_zero_prod_nat_pi 𝕜,
    exists_ne_zero_seminorm_eq_zero_prod_nat_pi 𝕜, T, hInj, hDense, hNotClosed,
    isSpaceable_compl_range_of_not_isClosed T hNotClosed⟩

/-- Countable-family non-Banach Fréchet witness instantiating
`isSpaceable_compl_span_iUnion_range_nat`: every domain `Z n = (ℕ → 𝕜)` and codomain
`X = (ℕ → 𝕜) × ℓ¹(ℕ, 𝕜)` is a non-normable Fréchet space, `T 0` is injective, the span of ranges
equals `(ℕ → 𝕜) × c_{00}` (dense and not closed in `X`), and its complement is spaceable. -/
theorem nonbanach_frechet_countable_family_witness (𝕜 : Type*) [RCLike 𝕜] :
    let X := (ℕ → 𝕜) × lp (fun _ : ℕ ↦ 𝕜) 1
    IsFrechetSpace 𝕜 X ∧ IsFrechetSpace 𝕜 (ℕ → 𝕜) ∧
    (∀ q : Seminorm 𝕜 X, Continuous q → ∃ x ≠ 0, q x = 0) ∧
    (∀ q : Seminorm 𝕜 (ℕ → 𝕜), Continuous q → ∃ u ≠ 0, q u = 0) ∧
    ∃ T : ℕ → ((ℕ → 𝕜) →L[𝕜] X),
      Function.Injective (T 0) ∧
      ¬ IsClosed ((Submodule.span 𝕜 (⋃ n : ℕ, Set.range (T n)) : Submodule 𝕜 X) : Set X) ∧
      ((Submodule.span 𝕜 (⋃ n : ℕ, Set.range (T n)) : Submodule 𝕜 X) : Set X)ᶜ.IsSpaceable 𝕜 := by
  intro X
  have hPi : IsFrechetSpace 𝕜 (ℕ → 𝕜) := isFrechetSpace_nat_arrow 𝕜
  have hX : IsFrechetSpace 𝕜 X := isFrechetSpace_nat_arrow_prod_lp 𝕜 1
  let eval0 : (ℕ → 𝕜) →L[𝕜] 𝕜 := ContinuousLinearMap.proj (R := 𝕜) (0 : ℕ)
  let T : ℕ → ((ℕ → 𝕜) →L[𝕜] X) := fun n ↦
    Nat.casesOn n
      ((ContinuousLinearMap.id 𝕜 (ℕ → 𝕜)).prod 0)
      fun m ↦ (0 : (ℕ → 𝕜) →L[𝕜] (ℕ → 𝕜)).prod
        ((lp.singleContinuousLinearMap 𝕜 (fun _ : ℕ ↦ 𝕜) 1 m).comp eval0)
  have hT0_inj : Function.Injective (T 0) := fun _ _ h ↦ congr_arg Prod.fst h
  let Y : Submodule 𝕜 X := Submodule.span 𝕜 (⋃ n : ℕ, Set.range (T n))
  have hNotClosed : ¬ IsClosed (Y : Set X) := by
    intro hcl
    have hGeom1 : Memℓp (fun m : ℕ ↦ ((2 : 𝕜)⁻¹) ^ m) 1 := by
      apply memℓp_gen
      simpa [norm_pow, norm_inv] using summable_geometric_two
    let g1 : lp (fun _ : ℕ ↦ 𝕜) 1 := ⟨fun m : ℕ ↦ ((2 : 𝕜)⁻¹) ^ m, hGeom1⟩
    have hSingleMem : ∀ (m : ℕ) (c : 𝕜), ((0 : ℕ → 𝕜), lp.single 1 m c) ∈ Y := by
      intro m c
      refine Submodule.subset_span (Set.mem_iUnion.mpr ⟨m + 1, fun _ ↦ c, ?_⟩)
      exact Prod.ext rfl rfl
    have hg1_cl : ((0 : ℕ → 𝕜), g1) ∈ closure (Y : Set X) := by
      have hhas := (lp.hasSum_single (p := 1) (by norm_num) g1).tendsto_sum_nat
      have hprod : Tendsto
          (fun N : ℕ ↦ ((0 : ℕ → 𝕜), ∑ m ∈ Finset.range N, lp.single 1 m (g1 m)))
          atTop (𝓝 ((0 : ℕ → 𝕜), g1)) :=
        tendsto_const_nhds.prodMk_nhds hhas
      refine mem_closure_of_tendsto hprod (Eventually.of_forall fun N ↦ ?_)
      have hEq : ((0 : ℕ → 𝕜), ∑ m ∈ Finset.range N, lp.single 1 m (g1 m)) =
          ∑ m ∈ Finset.range N, ((0 : ℕ → 𝕜), lp.single 1 m (g1 m)) := by
        refine Prod.ext ?_ ?_
        · rw [Prod.fst_sum]
          simp
        · rw [Prod.snd_sum]
      rw [hEq]
      exact Submodule.sum_mem Y fun m _ ↦ hSingleMem m (g1 m)
    rw [hcl.closure_eq] at hg1_cl
    let φ : ℕ → X →ₗ[𝕜] 𝕜 := fun k ↦
      (lp.evalₗ (fun _ : ℕ ↦ 𝕜) 1 k).comp (LinearMap.snd 𝕜 (ℕ → 𝕜) (lp (fun _ : ℕ ↦ 𝕜) 1))
    have hY_fin : ∀ x ∈ Y, (Function.support fun m : ℕ ↦ φ m x).Finite := by
      intro x hx
      refine Submodule.span_induction ?_
        (by simp)
        (fun a b _ _ ha hb ↦ (ha.union hb).subset fun m hm ↦ by
          by_contra hnot
          rw [Set.mem_union, not_or] at hnot
          have ha0 : φ m a = 0 := not_not.mp hnot.1
          have hb0 : φ m b = 0 := not_not.mp hnot.2
          exact hm (by simp [map_add, ha0, hb0]))
        (fun c a _ ha ↦ ha.subset fun m hm ha0 ↦ by
          have ha0' : φ m a = 0 := ha0
          exact hm (by simp [map_smul, ha0'])) hx
      rintro x ⟨_, ⟨n, rfl⟩, u, rfl⟩
      cases n with
      | zero =>
        change (Function.support fun _ : ℕ ↦ (0 : 𝕜)).Finite
        simp
      | succ m =>
        refine (Set.finite_singleton m).subset fun k hk ↦ ?_
        by_contra hne
        have hkm : k ≠ m := by simpa using hne
        have hval : φ k ((T (m + 1)) u) = lp.single (E := fun _ : ℕ ↦ 𝕜) 1 m (u 0) k := rfl
        have h0 : lp.single (E := fun _ : ℕ ↦ 𝕜) 1 m (u 0) k = 0 := by
          simp [lp.single_apply, Pi.single_eq_of_ne hkm]
        exact hk (hval.trans h0)
    have hFin := hY_fin _ hg1_cl
    have hInf : (Function.support fun m : ℕ ↦ φ m ((0 : ℕ → 𝕜), g1)).Infinite := by
      change (Function.support fun m : ℕ ↦ g1 m).Infinite
      simpa [Function.support, g1] using (Set.infinite_univ (α := ℕ))
    exact hInf hFin
  exact ⟨hX, hPi, exists_ne_zero_seminorm_eq_zero_prod_nat_pi 𝕜,
    exists_ne_zero_seminorm_eq_zero_nat_pi 𝕜, T, hT0_inj, hNotClosed,
    isSpaceable_compl_span_iUnion_range_nat T hNotClosed⟩

/-- Uncountable-family (`I = ℝ`) non-Banach Fréchet witness instantiating
`isSpaceable_compl_span_iUnion_range_of_exists_countable_span`: indexed by `ℝ` (`Uncountable ℝ`)
with non-normable Fréchet domains `Z t = (ℕ → 𝕜)` and codomain `X = (ℕ → 𝕜) × ℓ¹(ℕ, 𝕜)`, the
span of ranges is non-closed and its complement is spaceable. -/
theorem nonbanach_frechet_uncountable_family_witness (𝕜 : Type*) [RCLike 𝕜] :
    let X := (ℕ → 𝕜) × lp (fun _ : ℕ ↦ 𝕜) 1
    Uncountable ℝ ∧ IsFrechetSpace 𝕜 X ∧ IsFrechetSpace 𝕜 (ℕ → 𝕜) ∧
    (∀ q : Seminorm 𝕜 X, Continuous q → ∃ x ≠ 0, q x = 0) ∧
    (∀ q : Seminorm 𝕜 (ℕ → 𝕜), Continuous q → ∃ u ≠ 0, q u = 0) ∧
    ∃ T : ℝ → ((ℕ → 𝕜) →L[𝕜] X),
      ¬ IsClosed ((Submodule.span 𝕜 (⋃ t : ℝ, Set.range (T t)) : Submodule 𝕜 X) : Set X) ∧
      (∃ I₀ : Set ℝ, I₀.Countable ∧
        Submodule.span 𝕜 (⋃ t : ℝ, Set.range (T t)) ≤
          Submodule.span 𝕜 (⋃ t ∈ I₀, Set.range (T t))) ∧
      ((Submodule.span 𝕜 (⋃ t : ℝ, Set.range (T t)) : Submodule 𝕜 X) : Set X)ᶜ.IsSpaceable 𝕜 := by
  classical
  intro X
  obtain ⟨hX, hPi, hNonNormX, hNonNormPi, T_nat, _, hNotClosedNat, _⟩ :=
    nonbanach_frechet_countable_family_witness 𝕜
  have : IsFrechetSpace 𝕜 X := hX
  have : IsFrechetSpace 𝕜 (ℕ → 𝕜) := hPi
  let T : ℝ → ((ℕ → 𝕜) →L[𝕜] X) := fun t ↦
    if h : ∃ n : ℕ, t = (n : ℝ) then T_nat h.choose else T_nat 0
  let I₀ : Set ℝ := Set.range (fun n : ℕ ↦ (n : ℝ))
  have hI₀_count : I₀.Countable := Set.countable_range _
  have hT_nat : ∀ n : ℕ, T (n : ℝ) = T_nat n := by
    intro n
    dsimp only [T]
    split_ifs with h
    · exact congr_arg T_nat (Nat.cast_injective h.choose_spec.symm)
    · exact (h ⟨n, rfl⟩).elim
  have hUnionI₀ : (⋃ t ∈ I₀, Set.range (T t)) = ⋃ n : ℕ, Set.range (T_nat n) := by
    ext x
    simp [I₀, hT_nat]
  have hUnionAll : (⋃ t : ℝ, Set.range (T t)) = ⋃ n : ℕ, Set.range (T_nat n) := by
    ext x
    simp only [Set.mem_iUnion]
    refine ⟨?_, fun ⟨n, hx⟩ ↦ ⟨(n : ℝ), by rwa [hT_nat]⟩⟩
    rintro ⟨t, hx⟩
    by_cases h : ∃ n : ℕ, t = (n : ℝ)
    · exact ⟨h.choose, by simpa [T, h] using hx⟩
    · exact ⟨0, by simpa [T, h] using hx⟩
  have hNotClosed : ¬ IsClosed
      ((Submodule.span 𝕜 (⋃ t : ℝ, Set.range (T t)) : Submodule 𝕜 X) : Set X) := by
    rwa [hUnionAll]
  have hSpanLe : Submodule.span 𝕜 (⋃ t : ℝ, Set.range (T t)) ≤
      Submodule.span 𝕜 (⋃ t ∈ I₀, Set.range (T t)) := by
    rw [hUnionAll, hUnionI₀]
  exact ⟨inferInstance, hX, hPi, hNonNormX, hNonNormPi, T, hNotClosed,
    ⟨I₀, hI₀_count, hSpanLe⟩,
    isSpaceable_compl_span_iUnion_range_of_exists_countable_span T hNotClosed
      ⟨I₀, hI₀_count, hSpanLe⟩⟩

end Papers.arxiv_2510_11332
