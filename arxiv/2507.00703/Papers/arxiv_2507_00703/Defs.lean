module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongxuan Yang, "Variational principles for
   BS dimension under amenable group actions", arXiv:2507.00703,
   https://arxiv.org/abs/2507.00703v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Dynamics.TopologicalEntropy.GroupAction
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.ContinuousMap.Algebra

import Mathlib.Algebra.Group.Action.Pointwise.Finset
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.UniformSpace.Compact

/-!
# Foundational Definitions for BS Dimensions and Topological Pressures under Amenable Actions

Defines Følner sequences, closed Bowen balls, orbit potential sums, Pesin–Pitskel topological
pressure, packing topological pressure, BS and center-evaluated BS dimensions, BS packing
dimensions, weighted BS dimensions, local measure-theoretic BS dimensions, Katok BS / BS packing
dimensions, and measure BS / BS packing dimensions under continuous group actions.

## Main declarations

- `IsFolnerSeq`, `IsFolnerSeq.tendsto_card`: Følner sequence predicate and unbounded cardinality
  growth for infinite groups.
- `actionBowenClosedBall`, `orbitPotentialSum`, `minPotential`, `potOsc`, `supOrbitPotentialSum`,
  `closedSupOrbitPotentialSum`: closed Bowen balls, orbit potential sums, oscillation bounds, and
  uniform-continuity decay.
- `pesinPitskelPremeasure`, `pesinPitskelMeasure`, `pesinPitskelScalePressure`,
  `pesinPitskelPressure`: Pesin–Pitskel topological pressure of subsets.
- `packingPremeasure`, `packingMeasure`, `packingOuterMeasure`, `packingScalePressure`,
  `packingPressure`: packing topological pressure.
- `bsPremeasure`, `bsMeasure`, `bsScaleDim`, `bsDim`, `altBSPremeasure`, `altBSMeasure`,
  `altBSScaleDim`, `altBSDim`: BS dimension and its center-evaluated form.
- `bsPackingPremeasure`, `bsPackingMeasure`, `bsPackingOuterMeasure`, `bsPackingScaleDim`,
  `bsPackingDim`, and `altBSPacking*`: BS packing dimension and its center-evaluated form.
- `localMeasureBSRatio`, `lowerLocalMeasureBSAtScale`, `lowerLocalMeasureBS`,
  `lowerMeasureBSDim`, `upperLocalMeasureBSAtScale`, `upperLocalMeasureBS`, `upperMeasureBSDim`:
  local measure-theoretic BS dimensions.
- `katokBSPremeasure`, `katokBSMeasure`, `katokBSScaleThreshold`, `katokBSScaleDim`,
  `katokBSDim`, `altKatokBS*`, `measureBSScaleDim`, `measureBSDim`: Katok and measure BS
  dimensions.
- `katokBSPackingPremeasure`, `katokBSPackingThreshold`, `katokBSPackingScaleDim`,
  `katokBSPackingDim`, `measureBSPackingScaleDim`, `measureBSPackingDim`: Katok and measure BS
  packing dimensions.
- `weightedBSPremeasure`, `weightedBSMeasure`, `weightedBSScaleDim`, `weightedBSDim`, and
  `altWeightedBS*`: weighted BS dimensions.

## Source correspondence

Corresponds to §§1–5 of Zhongxuan Yang, *Variational principles for BS dimension under amenable
group actions* (`1.tex`, `arXiv:2507.00703v2`).

## Formalization Notes

None in definitions; see `README.md#formalization-notes` for theorem-statement discrepancies.
-/

public section

open Dynamics ENNReal Filter MeasureTheory Set Topology
open scoped NNReal Pointwise symmDiff

namespace Papers.arxiv_2507_00703

section Folner

/-- A sequence `F : ℕ → Finset G` is a **Følner sequence** if each `F n` is nonempty and
`|(g • F n) ∆ F n| / |F n| → 0` as `n → ∞` for every `g : G`. -/
def IsFolnerSeq {G : Type*} [Group G] (F : ℕ → Finset G) : Prop :=
  (∀ n, (F n).Nonempty) ∧
    ∀ g : G, Tendsto
      (fun n ↦ (((g • (F n : Set G)) ∆ (F n : Set G)).ncard : ℝ) / ((F n).card : ℝ))
      atTop (𝓝 0)

/-- Definitional unfolding of `IsFolnerSeq`. -/
theorem isFolnerSeq_def {G : Type*} [Group G] (F : ℕ → Finset G) :
    IsFolnerSeq F = ((∀ n, (F n).Nonempty) ∧
      ∀ g : G, Tendsto
        (fun n ↦ (((g • (F n : Set G)) ∆ (F n : Set G)).ncard : ℝ) / ((F n).card : ℝ))
        atTop (𝓝 0)) := by rfl

/-- Characterization of `IsFolnerSeq`. -/
@[simp, grind =]
theorem isFolnerSeq_iff {G : Type*} [Group G] {F : ℕ → Finset G} :
    IsFolnerSeq F ↔ (∀ n, (F n).Nonempty) ∧
      ∀ g : G, Tendsto
        (fun n ↦ (((g • (F n : Set G)) ∆ (F n : Set G)).ncard : ℝ) / ((F n).card : ℝ))
        atTop (𝓝 0) := by rfl

/-- Every set in a Følner sequence is nonempty. -/
theorem IsFolnerSeq.nonempty {G : Type*} [Group G] {F : ℕ → Finset G} (hF : IsFolnerSeq F)
    (n : ℕ) : (F n).Nonempty := hF.1 n

/-- On an infinite group, the cardinalities of a Følner sequence tend to infinity. -/
theorem IsFolnerSeq.tendsto_card {G : Type*} [Group G] [Infinite G] {F : ℕ → Finset G}
    (hF : IsFolnerSeq F) : Tendsto (fun n ↦ (F n).card) atTop atTop := by
  classical
  rw [tendsto_atTop_atTop]
  intro M
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · exact ⟨0, fun _ _ ↦ Nat.zero_le _⟩
  obtain ⟨K, hK_card⟩ := Infinite.exists_subset_card_eq G M
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hK_ev : ∀ᶠ n in atTop, ∀ g ∈ K,
      (((g • (F n : Set G)) ∆ (F n : Set G)).ncard : ℝ) / ((F n).card : ℝ) < 1 / (2 * (M : ℝ)) :=
    (eventually_all_finset K).mpr fun g _ ↦ (hF.2 g).eventually (gt_mem_nhds (by positivity))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hK_ev
  refine ⟨N, fun n hn ↦ ?_⟩
  have hFn_pos : (0 : ℝ) < (F n).card := Nat.cast_pos.mpr (hF.nonempty n).card_pos
  have hsub : F n \ K.inf' (Finset.card_pos.mp (by omega)) (fun g ↦ g • F n) ⊆
      K.biUnion fun g ↦ (g • F n) ∆ F n := by
    intro x hx
    rw [Finset.mem_sdiff, Finset.mem_inf'] at hx
    push Not at hx
    obtain ⟨hxFn, g, hgK, hxg⟩ := hx
    exact Finset.mem_biUnion.mpr ⟨g, hgK, Finset.mem_symmDiff.mpr (Or.inr ⟨hxFn, hxg⟩)⟩
  have hncard_sdiff : (((F n : Set G) \ (⋂ g ∈ K, g • (F n : Set G))).ncard : ℝ) <
      (1 / 2 : ℝ) * ((F n).card : ℝ) := by
    have hcoe_inf : (⋂ g ∈ K, g • (F n : Set G)) =
        ((K.inf' (Finset.card_pos.mp (by omega)) (fun g ↦ g • F n) : Finset G) : Set G) := by
      ext x; simp [Finset.mem_smul_finset, Set.mem_smul_set]
    have hle1 : ((F n : Set G) \ (⋂ g ∈ K, g • (F n : Set G))).ncard ≤
        ∑ g ∈ K, ((g • (F n : Set G)) ∆ (F n : Set G)).ncard := by
      rw [hcoe_inf, ← Finset.coe_sdiff, Set.ncard_coe_finset]
      refine ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans_eq ?_
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [← Finset.coe_smul_finset, ← Finset.coe_symmDiff, Set.ncard_coe_finset]
    have hle2 : (((F n : Set G) \ (⋂ g ∈ K, g • (F n : Set G))).ncard : ℝ) ≤
        ∑ g ∈ K, (((g • (F n : Set G)) ∆ (F n : Set G)).ncard : ℝ) := by
      exact_mod_cast hle1
    have hlt_sum : ∑ g ∈ K, (((g • (F n : Set G)) ∆ (F n : Set G)).ncard : ℝ) <
        ∑ _g ∈ K, (1 / (2 * (M : ℝ)) * ((F n).card : ℝ)) := by
      refine Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega)) fun g hg ↦ ?_
      exact (div_lt_iff₀ hFn_pos).mp (hN n hn g hg)
    have hsum_eq : ∑ _g ∈ K, (1 / (2 * (M : ℝ)) * ((F n).card : ℝ)) =
        (1 / 2 : ℝ) * ((F n).card : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, hK_card]
      field_simp [hM_pos.ne']
    exact hle2.trans_lt (hlt_sum.trans_eq hsum_eq)
  have hinter_ne : ((F n : Set G) ∩ ⋂ g ∈ K, g • (F n : Set G)).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hdiff_eq : (F n : Set G) \ (⋂ g ∈ K, g • (F n : Set G)) = (F n : Set G) := by
      ext x; constructor <;> intro hx
      · exact hx.1
      · refine ⟨hx, fun hxi ↦ ?_⟩
        have : x ∈ (∅ : Set G) := hemp ▸ ⟨hx, hxi⟩
        exact this
    rw [hdiff_eq, Set.ncard_coe_finset] at hncard_sdiff
    linarith
  obtain ⟨x, _, hx_inter⟩ := hinter_ne
  have hK_inv : K.image (fun g ↦ g⁻¹ * x) ⊆ F n := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨g, hgK, rfl⟩
    have hxg := mem_iInter₂.mp hx_inter g hgK
    rw [Set.mem_smul_set_iff_inv_smul_mem] at hxg
    simpa [smul_eq_mul] using hxg
  have hinj : Function.Injective (fun g : G ↦ g⁻¹ * x) :=
    fun _ _ h ↦ inv_injective (mul_left_injective x h)
  rw [← hK_card, ← Finset.card_image_of_injective K hinj]
  exact Finset.card_le_card hK_inv

end Folner

section BowenAndPotential

variable {G X : Type*}

/-- Closed Bowen ball along `K : Set G` of radius `ε` centered at `x`. -/
def actionBowenClosedBall [PseudoMetricSpace X] [SMul G X] (K : Set G) (x : X) (ε : ℝ) :
    Set X :=
  {y : X | ∀ g ∈ K, dist (g • y) (g • x) ≤ ε}

/-- Definitional unfolding of `actionBowenClosedBall`. -/
theorem actionBowenClosedBall_def [PseudoMetricSpace X] [SMul G X] (K : Set G) (x : X) (ε : ℝ) :
    actionBowenClosedBall K x ε = {y : X | ∀ g ∈ K, dist (g • y) (g • x) ≤ ε} := by rfl

/-- Membership characterization of `actionBowenClosedBall`. -/
@[simp, grind =]
theorem mem_actionBowenClosedBall_iff [PseudoMetricSpace X] [SMul G X] {K : Set G} {x y : X}
    {ε : ℝ} : y ∈ actionBowenClosedBall K x ε ↔ ∀ g ∈ K, dist (g • y) (g • x) ≤ ε := by rfl

/-- Every open Bowen ball is contained in the corresponding closed Bowen ball. -/
theorem actionBowenBall_subset_actionBowenClosedBall [PseudoMetricSpace X] [SMul G X]
    (K : Set G) (x : X) (ε : ℝ) :
    actionBowenBall K x ε ⊆ actionBowenClosedBall K x ε :=
  fun _ hy g hg ↦ (mem_actionBowenBall_iff.mp hy g hg).le

/-- Monotonicity of `actionBowenBall` in radius `ε`. -/
theorem actionBowenBall_mono [PseudoMetricSpace X] [SMul G X] (K : Set G) (x : X)
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    actionBowenBall K x ε₁ ⊆ actionBowenBall K x ε₂ :=
  fun _ hy g hg ↦ (mem_actionBowenBall_iff.mp hy g hg).trans_le hε

/-- Monotonicity of `actionBowenClosedBall` in radius `ε`. -/
theorem actionBowenClosedBall_mono [PseudoMetricSpace X] [SMul G X] (K : Set G) (x : X)
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    actionBowenClosedBall K x ε₁ ⊆ actionBowenClosedBall K x ε₂ :=
  fun _ hy g hg ↦ (mem_actionBowenClosedBall_iff.mp hy g hg).trans hε

/-- Center membership in `actionBowenBall` for `0 < ε`. -/
theorem mem_actionBowenBall_self [PseudoMetricSpace X] [SMul G X] (K : Set G) (x : X)
    {ε : ℝ} (hε : 0 < ε) : x ∈ actionBowenBall K x ε :=
  fun _ _ ↦ by simpa using hε

/-- Center membership in `actionBowenClosedBall` for `0 ≤ ε`. -/
theorem mem_actionBowenClosedBall_self [PseudoMetricSpace X] [SMul G X] (K : Set G) (x : X)
    {ε : ℝ} (hε : 0 ≤ ε) : x ∈ actionBowenClosedBall K x ε :=
  fun _ _ ↦ by simpa using hε

/-- Openness of `actionBowenBall K x ε` for finite `K` under a continuous action. -/
theorem isOpen_actionBowenBall [PseudoMetricSpace X] [SMul G X] [ContinuousConstSMul G X]
    {K : Set G} (hK : K.Finite) (x : X) (ε : ℝ) : IsOpen (actionBowenBall K x ε) := by
  have heq : actionBowenBall K x ε =
      ⋂ g ∈ hK.toFinset, (fun y : X ↦ dist (g • y) (g • x)) ⁻¹' Set.Iio ε := by
    ext y; simp [mem_actionBowenBall_iff, hK.mem_toFinset]
  rw [heq]
  exact isOpen_biInter_finset fun g _ ↦
    isOpen_Iio.preimage ((continuous_const_smul g).dist continuous_const)

/-- Closedness of `actionBowenClosedBall K x ε` under a continuous action. -/
theorem isClosed_actionBowenClosedBall [PseudoMetricSpace X] [SMul G X] [ContinuousConstSMul G X]
    (K : Set G) (x : X) (ε : ℝ) : IsClosed (actionBowenClosedBall K x ε) := by
  have heq : actionBowenClosedBall K x ε =
      ⋂ g : K, (fun y : X ↦ dist ((g : G) • y) ((g : G) • x)) ⁻¹' Set.Iic ε := by
    ext y; simp [mem_actionBowenClosedBall_iff]
  rw [heq]
  exact isClosed_iInter fun g ↦
    isClosed_Iic.preimage ((continuous_const_smul (g : G)).dist continuous_const)

/-- Compactness of `actionBowenClosedBall K x ε` when `X` is compact. -/
theorem isCompact_actionBowenClosedBall [PseudoMetricSpace X] [CompactSpace X] [SMul G X]
    [ContinuousConstSMul G X] (K : Set G) (x : X) (ε : ℝ) :
    IsCompact (actionBowenClosedBall K x ε) :=
  (isClosed_actionBowenClosedBall K x ε).isCompact

/-- Triangle inclusion for open Bowen balls. -/
theorem actionBowenBall_subset_of_mem [PseudoMetricSpace X] [SMul G X] {K : Set G} {x y : X}
    {ε : ℝ} (hy : y ∈ actionBowenBall K x ε) :
    actionBowenBall K y ε ⊆ actionBowenBall K x (2 * ε) := by
  intro z hz g hg
  calc dist (g • z) (g • x) ≤ dist (g • z) (g • y) + dist (g • y) (g • x) := dist_triangle _ _ _
    _ < ε + ε := add_lt_add (hz g hg) (hy g hg)
    _ = 2 * ε := by ring

/-- Symmetric triangle inclusion for open Bowen balls. -/
theorem actionBowenBall_subset_of_inter [PseudoMetricSpace X] [SMul G X] {K : Set G}
    {x₁ x₂ z : X} {ε₁ ε₂ : ℝ} (h1 : z ∈ actionBowenBall K x₁ ε₁)
    (h2 : z ∈ actionBowenBall K x₂ ε₂) :
    actionBowenBall K x₁ ε₁ ⊆ actionBowenBall K x₂ (2 * ε₁ + ε₂) := by
  intro y hy g hg
  have h1' : dist (g • x₁) (g • z) < ε₁ := by rw [dist_comm]; exact h1 g hg
  linarith [dist_triangle (g • y) (g • x₁) (g • x₂), dist_triangle (g • x₁) (g • z) (g • x₂),
    hy g hg, h2 g hg]

/-- On a compact space, `actionBowenDist F` is continuous in each argument when `F` is finite. -/
theorem continuous_actionBowenDist_right [PseudoMetricSpace X] [SMul G X] [ContinuousConstSMul G X]
    {K : Set G} (hK : K.Finite) (x : X) : Continuous (fun y : X ↦ actionBowenDist K x y) := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simpa [actionBowenDist_empty] using continuous_const
  have heq : (fun y : X ↦ actionBowenDist K x y) =
      fun y ↦ sSup ((fun g : G ↦ dist (g • x) (g • y)) '' K) :=
    funext fun y ↦ actionBowenDist_of_bddAbove hKne (bddAbove_dist_smul_of_finite hK x y)
  rw [heq]
  have hfin : hK.toFinset.Nonempty := by simpa [hK.coe_toFinset] using hKne
  have heq2 : (fun y : X ↦ sSup ((fun g : G ↦ dist (g • x) (g • y)) '' K)) =
      fun y ↦ hK.toFinset.sup' hfin (fun g ↦ dist (g • x) (g • y)) := by
    ext y
    rw [hK.toFinset.sup'_eq_csSup_image hfin, hK.coe_toFinset]
  rw [heq2]
  exact Continuous.finset_sup'_apply hfin fun g _ ↦
    continuous_const.dist (continuous_const_smul g)

/-- Sum of potential values along the finite subset `F : Finset G` starting at `x`. -/
def orbitPotentialSum [TopologicalSpace X] [Monoid G] [MulAction G X] (F : Finset G)
    (Φ : C(X, ℝ)) (x : X) : ℝ :=
  ∑ g ∈ F, Φ (g • x)

/-- Definitional unfolding of `orbitPotentialSum`. -/
theorem orbitPotentialSum_def [TopologicalSpace X] [Monoid G] [MulAction G X] (F : Finset G)
    (Φ : C(X, ℝ)) (x : X) : orbitPotentialSum F Φ x = ∑ g ∈ F, Φ (g • x) := by rfl

/-- Evaluation of `orbitPotentialSum`. -/
@[simp, grind =]
theorem orbitPotentialSum_apply [TopologicalSpace X] [Monoid G] [MulAction G X] (F : Finset G)
    (Φ : C(X, ℝ)) (x : X) : orbitPotentialSum F Φ x = ∑ g ∈ F, Φ (g • x) := by rfl

/-- Scaling of `orbitPotentialSum` by a constant factor. -/
theorem orbitPotentialSum_smul [TopologicalSpace X] [Monoid G] [MulAction G X] (F : Finset G)
    (t : ℝ) (Φ : C(X, ℝ)) (x : X) :
    orbitPotentialSum F (t • Φ) x = t * orbitPotentialSum F Φ x := by
  simp [Finset.mul_sum]

/-- Negation scaling of `orbitPotentialSum`. -/
theorem orbitPotentialSum_neg [TopologicalSpace X] [Monoid G] [MulAction G X] (F : Finset G)
    (Φ : C(X, ℝ)) (x : X) : orbitPotentialSum F (-Φ) x = -orbitPotentialSum F Φ x := by
  simp

/-- Continuity of `x ↦ orbitPotentialSum F Φ x`. -/
theorem continuous_orbitPotentialSum [TopologicalSpace X] [Monoid G] [MulAction G X]
    [ContinuousConstSMul G X] (F : Finset G) (Φ : C(X, ℝ)) :
    Continuous (orbitPotentialSum F Φ) := by
  unfold orbitPotentialSum; fun_prop

/-- Minimum value of a continuous potential on `X`. -/
noncomputable def minPotential [TopologicalSpace X] (Φ : C(X, ℝ)) : ℝ :=
  sInf (Set.range Φ)

/-- Definitional unfolding of `minPotential`. -/
theorem minPotential_def [TopologicalSpace X] (Φ : C(X, ℝ)) :
    minPotential Φ = sInf (Set.range Φ) := by rfl

/-- On a nonempty compact space, `minPotential Φ ≤ Φ x` for every `x`. -/
theorem minPotential_le [TopologicalSpace X] [CompactSpace X] (Φ : C(X, ℝ)) (x : X) :
    minPotential Φ ≤ Φ x :=
  csInf_le (isCompact_range Φ.continuous).bddBelow (mem_range_self x)

/-- On a nonempty compact space, a positive continuous potential has `0 < minPotential Φ`. -/
theorem minPotential_pos [TopologicalSpace X] [CompactSpace X] [Nonempty X] {Φ : C(X, ℝ)}
    (hΦ : ∀ x : X, 0 < Φ x) : 0 < minPotential Φ := by
  obtain ⟨r₀, hr₀, hmin⟩ := (isCompact_range Φ.continuous).exists_isMinOn (range_nonempty Φ)
    continuousOn_id
  obtain ⟨x, rfl⟩ := hr₀
  have hle : Φ x ≤ minPotential Φ := le_csInf (range_nonempty Φ) fun r hr ↦ hmin hr
  exact (hΦ x).trans_le hle

/-- Lower bound `F.card * minPotential Φ ≤ orbitPotentialSum F Φ x` on compact `X`. -/
theorem card_mul_minPotential_le_orbitPotentialSum [TopologicalSpace X] [CompactSpace X]
    [Monoid G] [MulAction G X] (F : Finset G) (Φ : C(X, ℝ)) (x : X) :
    (F.card : ℝ) * minPotential Φ ≤ orbitPotentialSum F Φ x := by
  calc (F.card : ℝ) * minPotential Φ
      = ∑ _g ∈ F, minPotential Φ := by simp
    _ ≤ ∑ g ∈ F, Φ (g • x) := Finset.sum_le_sum fun g _ ↦ minPotential_le Φ (g • x)

/-- Positivity of `orbitPotentialSum F Φ x` when `F` is nonempty and `Φ` is positive. -/
theorem orbitPotentialSum_pos [TopologicalSpace X] [Monoid G] [MulAction G X] {F : Finset G}
    (hF : F.Nonempty) {Φ : C(X, ℝ)} (hΦ : ∀ y : X, 0 < Φ y) (x : X) :
    0 < orbitPotentialSum F Φ x :=
  Finset.sum_pos (fun g _ ↦ hΦ (g • x)) hF

/-- Modulus of oscillation of `Φ` at scale `2 * ε`. -/
noncomputable def potOsc [PseudoMetricSpace X] (Φ : C(X, ℝ)) (ε : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x y : X, dist x y < 2 * ε ∧ r = |Φ x - Φ y|}

/-- Definitional unfolding of `potOsc`. -/
theorem potOsc_def [PseudoMetricSpace X] (Φ : C(X, ℝ)) (ε : ℝ) :
    potOsc Φ ε = sSup {r : ℝ | ∃ x y : X, dist x y < 2 * ε ∧ r = |Φ x - Φ y|} := by rfl

/-- Nonnegativity of `potOsc Φ ε`. -/
theorem potOsc_nonneg [PseudoMetricSpace X] [CompactSpace X] (Φ : C(X, ℝ)) (ε : ℝ) :
    0 ≤ potOsc Φ ε := by
  rcases isEmpty_or_nonempty X with hX | hne
  · have : {r : ℝ | ∃ x y : X, dist x y < 2 * ε ∧ r = |Φ x - Φ y|} = ∅ := by ext; simp
    rw [potOsc_def, this, Real.sSup_empty]
  obtain ⟨x⟩ := hne
  rcases le_or_gt ε 0 with hε | hε
  · have : {r : ℝ | ∃ x y : X, dist x y < 2 * ε ∧ r = |Φ x - Φ y|} = ∅ := by
      ext r; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
      intro a b hlt _; linarith [dist_nonneg (x := a) (y := b)]
    rw [potOsc_def, this, Real.sSup_empty]
  · obtain ⟨M, hM⟩ := (isCompact_range Φ.continuous).isBounded.subset_closedBall (0 : ℝ)
    refine le_csSup ⟨2 * M, ?_⟩ ⟨x, x, by simpa using hε, by simp⟩
    rintro _ ⟨a, b, _, rfl⟩
    have ha : |Φ a| ≤ M := by simpa [Real.dist_eq] using hM (mem_range_self a)
    have hb : |Φ b| ≤ M := by simpa [Real.dist_eq] using hM (mem_range_self b)
    calc |Φ a - Φ b| ≤ |Φ a| + |Φ b| := abs_sub _ _
      _ ≤ M + M := add_le_add ha hb
      _ = 2 * M := by ring

/-- Pointwise oscillation bound `|Φ x - Φ y| ≤ potOsc Φ ε` when `dist x y < 2 * ε`
on compact `X`. -/
theorem abs_sub_le_potOsc [PseudoMetricSpace X] [CompactSpace X] (Φ : C(X, ℝ)) {ε : ℝ}
    {x y : X} (hxy : dist x y < 2 * ε) : |Φ x - Φ y| ≤ potOsc Φ ε := by
  obtain ⟨M, hM⟩ := (isCompact_range Φ.continuous).isBounded.subset_closedBall (0 : ℝ)
  refine le_csSup ⟨2 * M, ?_⟩ ⟨x, y, hxy, rfl⟩
  rintro _ ⟨a, b, _, rfl⟩
  have ha : |Φ a| ≤ M := by simpa [Real.dist_eq] using hM (mem_range_self a)
  have hb : |Φ b| ≤ M := by simpa [Real.dist_eq] using hM (mem_range_self b)
  calc |Φ a - Φ b| ≤ |Φ a| + |Φ b| := abs_sub _ _
    _ ≤ M + M := add_le_add ha hb
    _ = 2 * M := by ring

/-- Oscillation of `potOsc Φ ε` vanishes as `ε → 0⁺` on compact metric spaces. -/
theorem tendsto_potOsc_zero [PseudoMetricSpace X] [CompactSpace X] (Φ : C(X, ℝ)) :
    Tendsto (potOsc Φ) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro δ hδ
  have huc : UniformContinuous Φ := CompactSpace.uniformContinuous_of_continuous Φ.continuous
  obtain ⟨η, hη, hη_uc⟩ := Metric.uniformContinuous_iff.mp huc (δ / 2) (half_pos hδ)
  refine ⟨η / 2, half_pos hη, fun ε hε hε_dist ↦ ?_⟩
  have hε_pos : 0 < ε := hε
  have h2ε_lt : 2 * ε < η := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos] at hε_dist; linarith
  have hle : potOsc Φ ε ≤ δ / 2 := by
    rcases isEmpty_or_nonempty X with _ | hne
    · have : {r : ℝ | ∃ x y : X, dist x y < 2 * ε ∧ r = |Φ x - Φ y|} = ∅ := by ext; simp
      rw [potOsc_def, this, Real.sSup_empty]; linarith
    obtain ⟨x₀⟩ := hne
    refine csSup_le ⟨0, x₀, x₀, by simpa using hε_pos, by simp⟩ ?_
    rintro _ ⟨x, y, hxy, rfl⟩
    have := hη_uc (hxy.trans h2ε_lt)
    rw [Real.dist_eq] at this
    exact this.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (potOsc_nonneg Φ ε)]
  linarith

/-- Supremum of `orbitPotentialSum` over an open Bowen ball `actionBowenBall F x ε`. -/
noncomputable def supOrbitPotentialSum [PseudoMetricSpace X] [Monoid G] [MulAction G X]
    (F : Finset G) (Φ : C(X, ℝ)) (x : X) (ε : ℝ) : ℝ :=
  sSup ((fun y ↦ orbitPotentialSum F Φ y) '' actionBowenBall (F : Set G) x ε)

/-- Definitional unfolding of `supOrbitPotentialSum`. -/
theorem supOrbitPotentialSum_def [PseudoMetricSpace X] [Monoid G] [MulAction G X]
    (F : Finset G) (Φ : C(X, ℝ)) (x : X) (ε : ℝ) :
    supOrbitPotentialSum F Φ x ε =
      sSup ((fun y ↦ orbitPotentialSum F Φ y) '' actionBowenBall (F : Set G) x ε) := by rfl

/-- Supremum of `orbitPotentialSum` over a closed Bowen ball `actionBowenClosedBall F x ε`. -/
noncomputable def closedSupOrbitPotentialSum [PseudoMetricSpace X] [Monoid G] [MulAction G X]
    (F : Finset G) (Φ : C(X, ℝ)) (x : X) (ε : ℝ) : ℝ :=
  sSup ((fun y ↦ orbitPotentialSum F Φ y) '' actionBowenClosedBall (F : Set G) x ε)

/-- Definitional unfolding of `closedSupOrbitPotentialSum`. -/
theorem closedSupOrbitPotentialSum_def [PseudoMetricSpace X] [Monoid G] [MulAction G X]
    (F : Finset G) (Φ : C(X, ℝ)) (x : X) (ε : ℝ) :
    closedSupOrbitPotentialSum F Φ x ε =
      sSup ((fun y ↦ orbitPotentialSum F Φ y) '' actionBowenClosedBall (F : Set G) x ε) := by rfl

/-- Lower bound `orbitPotentialSum F Φ y ≤ supOrbitPotentialSum F Φ x ε` on compact `X`. -/
theorem orbitPotentialSum_le_supOrbitPotentialSum [PseudoMetricSpace X] [CompactSpace X]
    [Monoid G] [MulAction G X] [ContinuousConstSMul G X] (F : Finset G) (Φ : C(X, ℝ))
    {x y : X} {ε : ℝ} (hy : y ∈ actionBowenBall (F : Set G) x ε) :
    orbitPotentialSum F Φ y ≤ supOrbitPotentialSum F Φ x ε :=
  le_csSup ((isCompact_range (continuous_orbitPotentialSum F Φ)).bddAbove.mono
    (Set.image_subset_range _ _)) (mem_image_of_mem _ hy)

/-- Lower bound `orbitPotentialSum F Φ y ≤ closedSupOrbitPotentialSum F Φ x ε` on compact `X`. -/
theorem orbitPotentialSum_le_closedSupOrbitPotentialSum [PseudoMetricSpace X] [CompactSpace X]
    [Monoid G] [MulAction G X] [ContinuousConstSMul G X] (F : Finset G) (Φ : C(X, ℝ))
    {x y : X} {ε : ℝ} (hy : y ∈ actionBowenClosedBall (F : Set G) x ε) :
    orbitPotentialSum F Φ y ≤ closedSupOrbitPotentialSum F Φ x ε :=
  le_csSup ((isCompact_range (continuous_orbitPotentialSum F Φ)).bddAbove.mono
    (Set.image_subset_range _ _)) (mem_image_of_mem _ hy)

/-- Center lower bound `orbitPotentialSum F Φ x ≤ supOrbitPotentialSum F Φ x ε` for `0 < ε`. -/
theorem orbitPotentialSum_le_supOrbitPotentialSum_self [PseudoMetricSpace X] [CompactSpace X]
    [Monoid G] [MulAction G X] [ContinuousConstSMul G X] (F : Finset G) (Φ : C(X, ℝ))
    (x : X) {ε : ℝ} (hε : 0 < ε) :
    orbitPotentialSum F Φ x ≤ supOrbitPotentialSum F Φ x ε :=
  orbitPotentialSum_le_supOrbitPotentialSum F Φ (mem_actionBowenBall_self (F : Set G) x hε)

/-- Center lower bound `orbitPotentialSum F Φ x ≤ closedSupOrbitPotentialSum F Φ x ε`
for `0 ≤ ε`. -/
theorem orbitPotentialSum_le_closedSupOrbitPotentialSum_self [PseudoMetricSpace X] [CompactSpace X]
    [Monoid G] [MulAction G X] [ContinuousConstSMul G X] (F : Finset G) (Φ : C(X, ℝ))
    (x : X) {ε : ℝ} (hε : 0 ≤ ε) :
    orbitPotentialSum F Φ x ≤ closedSupOrbitPotentialSum F Φ x ε :=
  orbitPotentialSum_le_closedSupOrbitPotentialSum F Φ
    (mem_actionBowenClosedBall_self (F : Set G) x hε)

/-- Oscillation bound on `actionBowenClosedBall` (`< 2 * ε` when `0 < ε`). -/
theorem abs_orbitPotentialSum_sub_le [PseudoMetricSpace X] [CompactSpace X]
    [Monoid G] [MulAction G X] (F : Finset G) (Φ : C(X, ℝ)) {x y : X} {ε : ℝ} (hε : 0 < ε)
    (hy : y ∈ actionBowenClosedBall (F : Set G) x ε) :
    |orbitPotentialSum F Φ y - orbitPotentialSum F Φ x| ≤ (F.card : ℝ) * potOsc Φ ε := by
  calc |∑ g ∈ F, Φ (g • y) - ∑ g ∈ F, Φ (g • x)|
      = |∑ g ∈ F, (Φ (g • y) - Φ (g • x))| := by rw [Finset.sum_sub_distrib]
    _ ≤ ∑ g ∈ F, |Φ (g • y) - Φ (g • x)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _g ∈ F, potOsc Φ ε :=
        Finset.sum_le_sum fun g hg ↦ abs_sub_le_potOsc Φ ((hy g hg).trans_lt (by linarith))
    _ = (F.card : ℝ) * potOsc Φ ε := by simp

/-- Upper oscillation bound for `supOrbitPotentialSum`. -/
theorem supOrbitPotentialSum_le_add_osc [PseudoMetricSpace X] [CompactSpace X]
    [Monoid G] [MulAction G X] (F : Finset G) (Φ : C(X, ℝ)) (x : X) {ε : ℝ} (hε : 0 < ε) :
    supOrbitPotentialSum F Φ x ε ≤ orbitPotentialSum F Φ x + (F.card : ℝ) * potOsc Φ ε := by
  refine csSup_le (Set.Nonempty.image _ ⟨x, mem_actionBowenBall_self (F : Set G) x hε⟩) ?_
  rintro _ ⟨y, hy, rfl⟩
  have hle := abs_orbitPotentialSum_sub_le F Φ hε
    (actionBowenBall_subset_actionBowenClosedBall _ _ _ hy)
  linarith [le_abs_self (orbitPotentialSum F Φ y - orbitPotentialSum F Φ x)]

/-- Upper oscillation bound for `closedSupOrbitPotentialSum`. -/
theorem closedSupOrbitPotentialSum_le_add_osc [PseudoMetricSpace X] [CompactSpace X]
    [Monoid G] [MulAction G X] (F : Finset G) (Φ : C(X, ℝ)) (x : X) {ε : ℝ} (hε : 0 < ε) :
    closedSupOrbitPotentialSum F Φ x ε ≤ orbitPotentialSum F Φ x + (F.card : ℝ) * potOsc Φ ε := by
  refine csSup_le (Set.Nonempty.image _ ⟨x, mem_actionBowenClosedBall_self (F : Set G) x hε.le⟩) ?_
  rintro _ ⟨y, hy, rfl⟩
  have hle := abs_orbitPotentialSum_sub_le F Φ hε hy
  linarith [le_abs_self (orbitPotentialSum F Φ y - orbitPotentialSum F Φ x)]

end BowenAndPotential

section Pressures

variable {G X : Type*} [Monoid G] [PseudoMetricSpace X] [MulAction G X]

/-- Pesin–Pitskel Carathéodory premeasure `M^B(N, s, ε, H, F, Φ)` in `ℝ≥0∞`. -/
noncomputable def pesinPitskelPremeasure (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X)
    (s : ℝ) (N : ℕ) (ε : ℝ) : ℝ≥0∞ :=
  ⨅ (u : ℕ → Option (X × ℕ))
    (_ : ∀ i p, u i = some p → N ≤ p.2)
    (_ : H ⊆ ⋃ i, ⋃ p ∈ u i, actionBowenBall (F p.2 : Set G) p.1 ε),
      ∑' i : ℕ, match u i with
        | none => 0
        | some p => ENNReal.ofReal
            (Real.exp (-s * ((F p.2).card : ℝ) + orbitPotentialSum (F p.2) Φ p.1))

theorem pesinPitskelPremeasure_def (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X)
    (s : ℝ) (N : ℕ) (ε : ℝ) :
    pesinPitskelPremeasure F Φ H s N ε =
      ⨅ (u : ℕ → Option (X × ℕ))
        (_ : ∀ i p, u i = some p → N ≤ p.2)
        (_ : H ⊆ ⋃ i, ⋃ p ∈ u i, actionBowenBall (F p.2 : Set G) p.1 ε),
          ∑' i : ℕ, match u i with
            | none => 0
            | some p => ENNReal.ofReal
                (Real.exp (-s * ((F p.2).card : ℝ) + orbitPotentialSum (F p.2) Φ p.1)) := by rfl

/-- Pesin–Pitskel Carathéodory measure `M^B(s, ε, H, F, Φ) = sup_N M^B(N, s, ε, H, F, Φ)`. -/
noncomputable def pesinPitskelMeasure (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X)
    (s ε : ℝ) : ℝ≥0∞ :=
  ⨆ N : ℕ, pesinPitskelPremeasure F Φ H s N ε

theorem pesinPitskelMeasure_def (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X) (s ε : ℝ) :
    pesinPitskelMeasure F Φ H s ε = ⨆ N : ℕ, pesinPitskelPremeasure F Φ H s N ε := by rfl

/-- Scale-level Pesin–Pitskel topological pressure `P^B(ε, H, F, Φ)` in `EReal`. -/
noncomputable def pesinPitskelScalePressure (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X)
    (ε : ℝ) : EReal :=
  sInf {r : EReal | ∃ s : ℝ, r = (s : EReal) ∧ pesinPitskelMeasure F Φ H s ε = 0}

theorem pesinPitskelScalePressure_def (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X) (ε : ℝ) :
    pesinPitskelScalePressure F Φ H ε =
      sInf {r : EReal | ∃ s : ℝ, r = (s : EReal) ∧ pesinPitskelMeasure F Φ H s ε = 0} := by rfl

/-- Pesin–Pitskel topological pressure `P^B_H(F, Φ)` in `EReal`. -/
noncomputable def pesinPitskelPressure (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X) : EReal :=
  ⨆ (ε : ℝ) (_ : 0 < ε), pesinPitskelScalePressure F Φ H ε

theorem pesinPitskelPressure_def (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X) :
    pesinPitskelPressure F Φ H =
      ⨆ (ε : ℝ) (_ : 0 < ε), pesinPitskelScalePressure F Φ H ε := by rfl

/-- Packing topological premeasure `M^P(N, s, ε, H, F, Φ)` in `ℝ≥0∞`. -/
noncomputable def packingPremeasure (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X)
    (s : ℝ) (N : ℕ) (ε : ℝ) : ℝ≥0∞ :=
  ⨆ (u : ℕ → Option (X × ℕ))
    (_ : ∀ i p, u i = some p → N ≤ p.2 ∧ p.1 ∈ H)
    (_ : Pairwise fun i j ↦ ∀ p ∈ u i, ∀ q ∈ u j,
      Disjoint (actionBowenClosedBall (F p.2 : Set G) p.1 ε)
        (actionBowenClosedBall (F q.2 : Set G) q.1 ε)),
      ∑' i : ℕ, match u i with
        | none => 0
        | some p => ENNReal.ofReal
            (Real.exp (-s * ((F p.2).card : ℝ) + orbitPotentialSum (F p.2) Φ p.1))

theorem packingPremeasure_def (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X)
    (s : ℝ) (N : ℕ) (ε : ℝ) :
    packingPremeasure F Φ H s N ε =
      ⨆ (u : ℕ → Option (X × ℕ))
        (_ : ∀ i p, u i = some p → N ≤ p.2 ∧ p.1 ∈ H)
        (_ : Pairwise fun i j ↦ ∀ p ∈ u i, ∀ q ∈ u j,
          Disjoint (actionBowenClosedBall (F p.2 : Set G) p.1 ε)
            (actionBowenClosedBall (F q.2 : Set G) q.1 ε)),
          ∑' i : ℕ, match u i with
            | none => 0
            | some p => ENNReal.ofReal
                (Real.exp (-s * ((F p.2).card : ℝ) + orbitPotentialSum (F p.2) Φ p.1)) := by rfl

/-- Packing premeasure limit `M^P(s, ε, H, F, Φ) = inf_N M^P(N, s, ε, H, F, Φ)`. -/
noncomputable def packingMeasure (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X) (s ε : ℝ) :
    ℝ≥0∞ :=
  ⨅ N : ℕ, packingPremeasure F Φ H s N ε

theorem packingMeasure_def (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X) (s ε : ℝ) :
    packingMeasure F Φ H s ε = ⨅ N : ℕ, packingPremeasure F Φ H s N ε := by rfl

/-- Packing Carathéodory outer measure `M^{\mathcal{P}}(s, ε, H, F, Φ)`. -/
noncomputable def packingOuterMeasure (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X) (s ε : ℝ) :
    ℝ≥0∞ :=
  ⨅ (U : ℕ → Set X) (_ : H ⊆ ⋃ i, U i), ∑' i : ℕ, packingMeasure F Φ (U i) s ε

theorem packingOuterMeasure_def (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X) (s ε : ℝ) :
    packingOuterMeasure F Φ H s ε =
      ⨅ (U : ℕ → Set X) (_ : H ⊆ ⋃ i, U i), ∑' i : ℕ, packingMeasure F Φ (U i) s ε := by rfl

/-- Scale-level packing topological pressure `P^P(ε, H, F, Φ)` in `EReal`. -/
noncomputable def packingScalePressure (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X) (ε : ℝ) :
    EReal :=
  sInf {r : EReal | ∃ s : ℝ, r = (s : EReal) ∧ packingOuterMeasure F Φ H s ε = 0}

theorem packingScalePressure_def (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X) (ε : ℝ) :
    packingScalePressure F Φ H ε =
      sInf {r : EReal | ∃ s : ℝ, r = (s : EReal) ∧ packingOuterMeasure F Φ H s ε = 0} := by rfl

/-- Packing topological pressure `P^P_H(F, Φ)` in `EReal`. -/
noncomputable def packingPressure (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X) : EReal :=
  ⨆ (ε : ℝ) (_ : 0 < ε), packingScalePressure F Φ H ε

theorem packingPressure_def (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X) :
    packingPressure F Φ H = ⨆ (ε : ℝ) (_ : 0 < ε), packingScalePressure F Φ H ε := by rfl

end Pressures

section BSDimDefs

variable {G X : Type*} [Monoid G] [PseudoMetricSpace X] [MulAction G X]

/-- BS Carathéodory premeasure `M^s_{N,ε}(H, F, Φ)` in `ℝ≥0∞`. -/
noncomputable def bsPremeasure (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X)
    (s : ℝ) (N : ℕ) (ε : ℝ) : ℝ≥0∞ :=
  ⨅ (u : ℕ → Option (X × ℕ))
    (_ : ∀ i p, u i = some p → N ≤ p.2)
    (_ : H ⊆ ⋃ i, ⋃ p ∈ u i, actionBowenBall (F p.2 : Set G) p.1 ε),
      ∑' i : ℕ, match u i with
        | none => 0
        | some p => ENNReal.ofReal (Real.exp (-s * supOrbitPotentialSum (F p.2) Φ p.1 ε))

theorem bsPremeasure_def (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X) (s : ℝ) (N : ℕ) (ε : ℝ) :
    bsPremeasure F Φ H s N ε =
      ⨅ (u : ℕ → Option (X × ℕ))
        (_ : ∀ i p, u i = some p → N ≤ p.2)
        (_ : H ⊆ ⋃ i, ⋃ p ∈ u i, actionBowenBall (F p.2 : Set G) p.1 ε),
          ∑' i : ℕ, match u i with
            | none => 0
            | some p => ENNReal.ofReal
                (Real.exp (-s * supOrbitPotentialSum (F p.2) Φ p.1 ε)) := by rfl

/-- BS Carathéodory measure `M^s_ε(H, F, Φ) = sup_N M^s_{N,ε}(H, F, Φ)`. -/
noncomputable def bsMeasure (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X) (s ε : ℝ) : ℝ≥0∞ :=
  ⨆ N : ℕ, bsPremeasure F Φ H s N ε

theorem bsMeasure_def (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X) (s ε : ℝ) :
    bsMeasure F Φ H s ε = ⨆ N : ℕ, bsPremeasure F Φ H s N ε := by rfl

/-- Scale-level BS dimension `M_ε(H, F, Φ)` in `ℝ≥0∞`. -/
noncomputable def bsScaleDim (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X) (ε : ℝ) : ℝ≥0∞ :=
  ⨅ (s : ℝ≥0) (_ : bsMeasure F Φ H (s : ℝ) ε = 0), (s : ℝ≥0∞)

theorem bsScaleDim_def (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X) (ε : ℝ) :
    bsScaleDim F Φ H ε = ⨅ (s : ℝ≥0) (_ : bsMeasure F Φ H (s : ℝ) ε = 0), (s : ℝ≥0∞) := by rfl

/-- BS dimension `dim_H^{\widetilde{BS}}(F, Φ)` in `ℝ≥0∞`. -/
noncomputable def bsDim (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X) : ℝ≥0∞ :=
  ⨆ (ε : ℝ) (_ : 0 < ε), bsScaleDim F Φ H ε

theorem bsDim_def (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X) :
    bsDim F Φ H = ⨆ (ε : ℝ) (_ : 0 < ε), bsScaleDim F Φ H ε := by rfl

/-- Center-evaluated BS premeasure `\widetilde{M}^s_{N,ε}(H, F, Φ)`. -/
noncomputable def altBSPremeasure (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X)
    (s : ℝ) (N : ℕ) (ε : ℝ) : ℝ≥0∞ :=
  ⨅ (u : ℕ → Option (X × ℕ))
    (_ : ∀ i p, u i = some p → N ≤ p.2)
    (_ : H ⊆ ⋃ i, ⋃ p ∈ u i, actionBowenBall (F p.2 : Set G) p.1 ε),
      ∑' i : ℕ, match u i with
        | none => 0
        | some p => ENNReal.ofReal (Real.exp (-s * orbitPotentialSum (F p.2) Φ p.1))

theorem altBSPremeasure_def (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X)
    (s : ℝ) (N : ℕ) (ε : ℝ) :
    altBSPremeasure F Φ H s N ε =
      ⨅ (u : ℕ → Option (X × ℕ))
        (_ : ∀ i p, u i = some p → N ≤ p.2)
        (_ : H ⊆ ⋃ i, ⋃ p ∈ u i, actionBowenBall (F p.2 : Set G) p.1 ε),
          ∑' i : ℕ, match u i with
            | none => 0
            | some p => ENNReal.ofReal (Real.exp (-s * orbitPotentialSum (F p.2) Φ p.1)) := by rfl

/-- Center-evaluated BS measure `\widetilde{M}^s_ε(H, F, Φ)`. -/
noncomputable def altBSMeasure (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X) (s ε : ℝ) : ℝ≥0∞ :=
  ⨆ N : ℕ, altBSPremeasure F Φ H s N ε

theorem altBSMeasure_def (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X) (s ε : ℝ) :
    altBSMeasure F Φ H s ε = ⨆ N : ℕ, altBSPremeasure F Φ H s N ε := by rfl

/-- Center-evaluated scale-level BS dimension `\widetilde{M}_ε(H, F, Φ)`. -/
noncomputable def altBSScaleDim (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X) (ε : ℝ) : ℝ≥0∞ :=
  ⨅ (s : ℝ≥0) (_ : altBSMeasure F Φ H (s : ℝ) ε = 0), (s : ℝ≥0∞)

theorem altBSScaleDim_def (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X) (ε : ℝ) :
    altBSScaleDim F Φ H ε =
      ⨅ (s : ℝ≥0) (_ : altBSMeasure F Φ H (s : ℝ) ε = 0), (s : ℝ≥0∞) := by rfl

/-- Center-evaluated BS dimension `\widetilde{dim}_H^{\widetilde{BS}}(F, Φ)`. -/
noncomputable def altBSDim (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X) : ℝ≥0∞ :=
  ⨆ (ε : ℝ) (_ : 0 < ε), altBSScaleDim F Φ H ε

theorem altBSDim_def (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X) :
    altBSDim F Φ H = ⨆ (ε : ℝ) (_ : 0 < ε), altBSScaleDim F Φ H ε := by rfl

end BSDimDefs

section BSPackingDefs

variable {G X : Type*} [Monoid G] [PseudoMetricSpace X] [MulAction G X]

/-- BS packing premeasure `L^s_{N,ε}(H, F, Φ)` in `ℝ≥0∞`. -/
noncomputable def bsPackingPremeasure (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X)
    (s : ℝ) (N : ℕ) (ε : ℝ) : ℝ≥0∞ :=
  ⨆ (u : ℕ → Option (X × ℕ))
    (_ : ∀ i p, u i = some p → N ≤ p.2 ∧ p.1 ∈ H)
    (_ : Pairwise fun i j ↦ ∀ p ∈ u i, ∀ q ∈ u j,
      Disjoint (actionBowenClosedBall (F p.2 : Set G) p.1 ε)
        (actionBowenClosedBall (F q.2 : Set G) q.1 ε)),
      ∑' i : ℕ, match u i with
        | none => 0
        | some p => ENNReal.ofReal (Real.exp (-s * closedSupOrbitPotentialSum (F p.2) Φ p.1 ε))

theorem bsPackingPremeasure_def (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X)
    (s : ℝ) (N : ℕ) (ε : ℝ) :
    bsPackingPremeasure F Φ H s N ε =
      ⨆ (u : ℕ → Option (X × ℕ))
        (_ : ∀ i p, u i = some p → N ≤ p.2 ∧ p.1 ∈ H)
        (_ : Pairwise fun i j ↦ ∀ p ∈ u i, ∀ q ∈ u j,
          Disjoint (actionBowenClosedBall (F p.2 : Set G) p.1 ε)
            (actionBowenClosedBall (F q.2 : Set G) q.1 ε)),
          ∑' i : ℕ, match u i with
            | none => 0
            | some p => ENNReal.ofReal
                (Real.exp (-s * closedSupOrbitPotentialSum (F p.2) Φ p.1 ε)) := by rfl

/-- BS packing premeasure limit `L^s_ε(H, F, Φ) = inf_N L^s_{N,ε}(H, F, Φ)`. -/
noncomputable def bsPackingMeasure (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X) (s ε : ℝ) :
    ℝ≥0∞ :=
  ⨅ N : ℕ, bsPackingPremeasure F Φ H s N ε

theorem bsPackingMeasure_def (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X) (s ε : ℝ) :
    bsPackingMeasure F Φ H s ε = ⨅ N : ℕ, bsPackingPremeasure F Φ H s N ε := by rfl

/-- BS packing outer measure `\mathscr{L}^s_ε(H, F, Φ)`. -/
noncomputable def bsPackingOuterMeasure (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X) (s ε : ℝ) :
    ℝ≥0∞ :=
  ⨅ (U : ℕ → Set X) (_ : H ⊆ ⋃ i, U i), ∑' i : ℕ, bsPackingMeasure F Φ (U i) s ε

theorem bsPackingOuterMeasure_def (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X) (s ε : ℝ) :
    bsPackingOuterMeasure F Φ H s ε =
      ⨅ (U : ℕ → Set X) (_ : H ⊆ ⋃ i, U i), ∑' i : ℕ, bsPackingMeasure F Φ (U i) s ε := by rfl

/-- Scale-level BS packing dimension `\mathscr{L}_ε(H, F, Φ)` in `ℝ≥0∞`. -/
noncomputable def bsPackingScaleDim (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X) (ε : ℝ) :
    ℝ≥0∞ :=
  ⨅ (s : ℝ≥0) (_ : bsPackingOuterMeasure F Φ H (s : ℝ) ε = 0), (s : ℝ≥0∞)

theorem bsPackingScaleDim_def (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X) (ε : ℝ) :
    bsPackingScaleDim F Φ H ε =
      ⨅ (s : ℝ≥0) (_ : bsPackingOuterMeasure F Φ H (s : ℝ) ε = 0), (s : ℝ≥0∞) := by rfl

/-- BS packing dimension `dim_H^{\widetilde{BSP}}(F, Φ)` in `ℝ≥0∞`. -/
noncomputable def bsPackingDim (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X) : ℝ≥0∞ :=
  ⨆ (ε : ℝ) (_ : 0 < ε), bsPackingScaleDim F Φ H ε

theorem bsPackingDim_def (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X) :
    bsPackingDim F Φ H = ⨆ (ε : ℝ) (_ : 0 < ε), bsPackingScaleDim F Φ H ε := by rfl

/-- Center-evaluated BS packing premeasure `\widetilde{L}^s_{N,ε}(H, F, Φ)`. -/
noncomputable def altBSPackingPremeasure (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X)
    (s : ℝ) (N : ℕ) (ε : ℝ) : ℝ≥0∞ :=
  ⨆ (u : ℕ → Option (X × ℕ))
    (_ : ∀ i p, u i = some p → N ≤ p.2 ∧ p.1 ∈ H)
    (_ : Pairwise fun i j ↦ ∀ p ∈ u i, ∀ q ∈ u j,
      Disjoint (actionBowenClosedBall (F p.2 : Set G) p.1 ε)
        (actionBowenClosedBall (F q.2 : Set G) q.1 ε)),
      ∑' i : ℕ, match u i with
        | none => 0
        | some p => ENNReal.ofReal (Real.exp (-s * orbitPotentialSum (F p.2) Φ p.1))

theorem altBSPackingPremeasure_def (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X)
    (s : ℝ) (N : ℕ) (ε : ℝ) :
    altBSPackingPremeasure F Φ H s N ε =
      ⨆ (u : ℕ → Option (X × ℕ))
        (_ : ∀ i p, u i = some p → N ≤ p.2 ∧ p.1 ∈ H)
        (_ : Pairwise fun i j ↦ ∀ p ∈ u i, ∀ q ∈ u j,
          Disjoint (actionBowenClosedBall (F p.2 : Set G) p.1 ε)
            (actionBowenClosedBall (F q.2 : Set G) q.1 ε)),
          ∑' i : ℕ, match u i with
            | none => 0
            | some p => ENNReal.ofReal (Real.exp (-s * orbitPotentialSum (F p.2) Φ p.1)) := by rfl

/-- Center-evaluated BS packing premeasure limit `\widetilde{L}^s_ε(H, F, Φ)`. -/
noncomputable def altBSPackingMeasure (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X) (s ε : ℝ) :
    ℝ≥0∞ :=
  ⨅ N : ℕ, altBSPackingPremeasure F Φ H s N ε

theorem altBSPackingMeasure_def (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X) (s ε : ℝ) :
    altBSPackingMeasure F Φ H s ε = ⨅ N : ℕ, altBSPackingPremeasure F Φ H s N ε := by rfl

/-- Center-evaluated BS packing outer measure `\widetilde{\mathscr{L}}^s_ε(H, F, Φ)`. -/
noncomputable def altBSPackingOuterMeasure (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X)
    (s ε : ℝ) : ℝ≥0∞ :=
  ⨅ (U : ℕ → Set X) (_ : H ⊆ ⋃ i, U i), ∑' i : ℕ, altBSPackingMeasure F Φ (U i) s ε

theorem altBSPackingOuterMeasure_def (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X) (s ε : ℝ) :
    altBSPackingOuterMeasure F Φ H s ε =
      ⨅ (U : ℕ → Set X) (_ : H ⊆ ⋃ i, U i), ∑' i : ℕ, altBSPackingMeasure F Φ (U i) s ε := by rfl

/-- Center-evaluated scale-level BS packing dimension `\widetilde{\mathscr{L}}_ε(H, F, Φ)`. -/
noncomputable def altBSPackingScaleDim (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X) (ε : ℝ) :
    ℝ≥0∞ :=
  ⨅ (s : ℝ≥0) (_ : altBSPackingOuterMeasure F Φ H (s : ℝ) ε = 0), (s : ℝ≥0∞)

theorem altBSPackingScaleDim_def (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X) (ε : ℝ) :
    altBSPackingScaleDim F Φ H ε =
      ⨅ (s : ℝ≥0) (_ : altBSPackingOuterMeasure F Φ H (s : ℝ) ε = 0), (s : ℝ≥0∞) := by rfl

/-- Center-evaluated BS packing dimension `\widetilde{dim}_H^{\widetilde{BSP}}(F, Φ)`. -/
noncomputable def altBSPackingDim (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X) : ℝ≥0∞ :=
  ⨆ (ε : ℝ) (_ : 0 < ε), altBSPackingScaleDim F Φ H ε

theorem altBSPackingDim_def (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X) :
    altBSPackingDim F Φ H = ⨆ (ε : ℝ) (_ : 0 < ε), altBSPackingScaleDim F Φ H ε := by rfl

end BSPackingDefs

section MeasureAndKatokDefs

variable {G X : Type*} [Monoid G] [PseudoMetricSpace X] [MulAction G X] [MeasurableSpace X]

/-- Guarded ratio `-log μ(B_{F_n}(x, ε)) / Φ_{F_n}(x)` in `ℝ≥0∞`. -/
noncomputable def localMeasureBSRatio (F : ℕ → Finset G) (Φ : C(X, ℝ)) (μ : Measure X)
    (ε : ℝ) (n : ℕ) (x : X) : ℝ≥0∞ :=
  (-ENNReal.log (μ (actionBowenBall (F n : Set G) x ε))).toENNReal /
    ENNReal.ofReal (orbitPotentialSum (F n) Φ x)

theorem localMeasureBSRatio_def (F : ℕ → Finset G) (Φ : C(X, ℝ)) (μ : Measure X)
    (ε : ℝ) (n : ℕ) (x : X) :
    localMeasureBSRatio F Φ μ ε n x =
      (-ENNReal.log (μ (actionBowenBall (F n : Set G) x ε))).toENNReal /
        ENNReal.ofReal (orbitPotentialSum (F n) Φ x) := by rfl

/-- Lower local measure-theoretic BS dimension at scale `ε` and point `x`. -/
noncomputable def lowerLocalMeasureBSAtScale (F : ℕ → Finset G) (Φ : C(X, ℝ)) (μ : Measure X)
    (ε : ℝ) (x : X) : ℝ≥0∞ :=
  liminf (fun n ↦ localMeasureBSRatio F Φ μ ε n x) atTop

theorem lowerLocalMeasureBSAtScale_def (F : ℕ → Finset G) (Φ : C(X, ℝ)) (μ : Measure X)
    (ε : ℝ) (x : X) :
    lowerLocalMeasureBSAtScale F Φ μ ε x =
      liminf (fun n ↦ localMeasureBSRatio F Φ μ ε n x) atTop := by rfl

/-- Lower local measure-theoretic BS dimension at `x`. -/
noncomputable def lowerLocalMeasureBS (F : ℕ → Finset G) (Φ : C(X, ℝ)) (μ : Measure X)
    (x : X) : ℝ≥0∞ :=
  ⨆ (ε : ℝ) (_ : 0 < ε), lowerLocalMeasureBSAtScale F Φ μ ε x

theorem lowerLocalMeasureBS_def (F : ℕ → Finset G) (Φ : C(X, ℝ)) (μ : Measure X) (x : X) :
    lowerLocalMeasureBS F Φ μ x =
      ⨆ (ε : ℝ) (_ : 0 < ε), lowerLocalMeasureBSAtScale F Φ μ ε x := by rfl

/-- Lower measure-theoretic BS dimension `\underline{P}_\mu^{\widetilde{BK}}(F, Φ)` at scale `ε`. -/
noncomputable def lowerMeasureBSDimAtScale (F : ℕ → Finset G) (Φ : C(X, ℝ)) (μ : Measure X)
    (ε : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, lowerLocalMeasureBSAtScale F Φ μ ε x ∂μ

theorem lowerMeasureBSDimAtScale_def (F : ℕ → Finset G) (Φ : C(X, ℝ)) (μ : Measure X) (ε : ℝ) :
    lowerMeasureBSDimAtScale F Φ μ ε = ∫⁻ x, lowerLocalMeasureBSAtScale F Φ μ ε x ∂μ := by rfl

/-- Lower measure-theoretic BS dimension `\underline{P}_\mu^{\widetilde{BK}}(F, Φ)`. -/
noncomputable def lowerMeasureBSDim (F : ℕ → Finset G) (Φ : C(X, ℝ)) (μ : Measure X) : ℝ≥0∞ :=
  ∫⁻ x, lowerLocalMeasureBS F Φ μ x ∂μ

theorem lowerMeasureBSDim_def (F : ℕ → Finset G) (Φ : C(X, ℝ)) (μ : Measure X) :
    lowerMeasureBSDim F Φ μ = ∫⁻ x, lowerLocalMeasureBS F Φ μ x ∂μ := by rfl

/-- Upper local measure-theoretic BS dimension at scale `ε` and point `x`. -/
noncomputable def upperLocalMeasureBSAtScale (F : ℕ → Finset G) (Φ : C(X, ℝ)) (μ : Measure X)
    (ε : ℝ) (x : X) : ℝ≥0∞ :=
  limsup (fun n ↦ localMeasureBSRatio F Φ μ ε n x) atTop

theorem upperLocalMeasureBSAtScale_def (F : ℕ → Finset G) (Φ : C(X, ℝ)) (μ : Measure X)
    (ε : ℝ) (x : X) :
    upperLocalMeasureBSAtScale F Φ μ ε x =
      limsup (fun n ↦ localMeasureBSRatio F Φ μ ε n x) atTop := by rfl

/-- Upper local measure-theoretic BS dimension at `x`. -/
noncomputable def upperLocalMeasureBS (F : ℕ → Finset G) (Φ : C(X, ℝ)) (μ : Measure X)
    (x : X) : ℝ≥0∞ :=
  ⨆ (ε : ℝ) (_ : 0 < ε), upperLocalMeasureBSAtScale F Φ μ ε x

theorem upperLocalMeasureBS_def (F : ℕ → Finset G) (Φ : C(X, ℝ)) (μ : Measure X) (x : X) :
    upperLocalMeasureBS F Φ μ x =
      ⨆ (ε : ℝ) (_ : 0 < ε), upperLocalMeasureBSAtScale F Φ μ ε x := by rfl

/-- Upper measure-theoretic BS dimension `\overline{P}_\mu^{\widetilde{BK}}(F, Φ)` at scale `ε`. -/
noncomputable def upperMeasureBSDimAtScale (F : ℕ → Finset G) (Φ : C(X, ℝ)) (μ : Measure X)
    (ε : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, upperLocalMeasureBSAtScale F Φ μ ε x ∂μ

theorem upperMeasureBSDimAtScale_def (F : ℕ → Finset G) (Φ : C(X, ℝ)) (μ : Measure X) (ε : ℝ) :
    upperMeasureBSDimAtScale F Φ μ ε = ∫⁻ x, upperLocalMeasureBSAtScale F Φ μ ε x ∂μ := by rfl

/-- Upper measure-theoretic BS dimension `\overline{P}_\mu^{\widetilde{BK}}(F, Φ)`. -/
noncomputable def upperMeasureBSDim (F : ℕ → Finset G) (Φ : C(X, ℝ)) (μ : Measure X) : ℝ≥0∞ :=
  ∫⁻ x, upperLocalMeasureBS F Φ μ x ∂μ

theorem upperMeasureBSDim_def (F : ℕ → Finset G) (Φ : C(X, ℝ)) (μ : Measure X) :
    upperMeasureBSDim F Φ μ = ∫⁻ x, upperLocalMeasureBS F Φ μ x ∂μ := by rfl

/-- Katok BS premeasure `\Lambda^s_{N,ε}(μ, F, Φ, δ)`. -/
noncomputable def katokBSPremeasure (F : ℕ → Finset G) (Φ : C(X, ℝ)) (μ : Measure X)
    (s : ℝ) (N : ℕ) (ε δ : ℝ) : ℝ≥0∞ :=
  ⨅ (u : ℕ → Option (X × ℕ))
    (_ : ∀ i p, u i = some p → N ≤ p.2)
    (_ : ENNReal.ofReal (1 - δ) < μ (⋃ i, ⋃ p ∈ u i, actionBowenBall (F p.2 : Set G) p.1 ε)),
      ∑' i : ℕ, match u i with
        | none => 0
        | some p => ENNReal.ofReal (Real.exp (-s * orbitPotentialSum (F p.2) Φ p.1))

theorem katokBSPremeasure_def (F : ℕ → Finset G) (Φ : C(X, ℝ)) (μ : Measure X)
    (s : ℝ) (N : ℕ) (ε δ : ℝ) :
    katokBSPremeasure F Φ μ s N ε δ =
      ⨅ (u : ℕ → Option (X × ℕ))
        (_ : ∀ i p, u i = some p → N ≤ p.2)
        (_ : ENNReal.ofReal (1 - δ) < μ (⋃ i, ⋃ p ∈ u i, actionBowenBall (F p.2 : Set G) p.1 ε)),
          ∑' i : ℕ, match u i with
            | none => 0
            | some p => ENNReal.ofReal (Real.exp (-s * orbitPotentialSum (F p.2) Φ p.1)) := by rfl

/-- Katok BS measure `\Lambda^s_ε(μ, F, Φ, δ)`. -/
noncomputable def katokBSMeasure (F : ℕ → Finset G) (Φ : C(X, ℝ)) (μ : Measure X)
    (s ε δ : ℝ) : ℝ≥0∞ :=
  ⨆ N : ℕ, katokBSPremeasure F Φ μ s N ε δ

theorem katokBSMeasure_def (F : ℕ → Finset G) (Φ : C(X, ℝ)) (μ : Measure X) (s ε δ : ℝ) :
    katokBSMeasure F Φ μ s ε δ = ⨆ N : ℕ, katokBSPremeasure F Φ μ s N ε δ := by rfl

/-- Katok BS critical threshold `\Lambda_ε(μ, F, Φ, δ)`. -/
noncomputable def katokBSScaleThreshold (F : ℕ → Finset G) (Φ : C(X, ℝ)) (μ : Measure X)
    (ε δ : ℝ) : ℝ≥0∞ :=
  ⨅ (s : ℝ≥0) (_ : katokBSMeasure F Φ μ (s : ℝ) ε δ = 0), (s : ℝ≥0∞)

theorem katokBSScaleThreshold_def (F : ℕ → Finset G) (Φ : C(X, ℝ)) (μ : Measure X) (ε δ : ℝ) :
    katokBSScaleThreshold F Φ μ ε δ =
      ⨅ (s : ℝ≥0) (_ : katokBSMeasure F Φ μ (s : ℝ) ε δ = 0), (s : ℝ≥0∞) := by rfl

/-- Katok BS dimension of `μ` at scale `ε`. -/
noncomputable def katokBSScaleDim (F : ℕ → Finset G) (Φ : C(X, ℝ)) (μ : Measure X)
    (ε : ℝ) : ℝ≥0∞ :=
  ⨆ (δ : ℝ) (_ : δ ∈ Set.Ioo 0 1), katokBSScaleThreshold F Φ μ ε δ

theorem katokBSScaleDim_def (F : ℕ → Finset G) (Φ : C(X, ℝ)) (μ : Measure X) (ε : ℝ) :
    katokBSScaleDim F Φ μ ε =
      ⨆ (δ : ℝ) (_ : δ ∈ Set.Ioo 0 1), katokBSScaleThreshold F Φ μ ε δ := by rfl

/-- Katok BS dimension of `μ`, `dim_μ^{\widetilde{K}}(F, Φ)`. -/
noncomputable def katokBSDim (F : ℕ → Finset G) (Φ : C(X, ℝ)) (μ : Measure X) : ℝ≥0∞ :=
  ⨆ (ε : ℝ) (_ : 0 < ε), katokBSScaleDim F Φ μ ε

theorem katokBSDim_def (F : ℕ → Finset G) (Φ : C(X, ℝ)) (μ : Measure X) :
    katokBSDim F Φ μ = ⨆ (ε : ℝ) (_ : 0 < ε), katokBSScaleDim F Φ μ ε := by rfl

/-- Supremum-evaluated Katok BS premeasure `\widetilde{\Lambda}^s_{N,ε}(μ, F, Φ, δ)`. -/
noncomputable def altKatokBSPremeasure (F : ℕ → Finset G) (Φ : C(X, ℝ)) (μ : Measure X)
    (s : ℝ) (N : ℕ) (ε δ : ℝ) : ℝ≥0∞ :=
  ⨅ (u : ℕ → Option (X × ℕ))
    (_ : ∀ i p, u i = some p → N ≤ p.2)
    (_ : ENNReal.ofReal (1 - δ) < μ (⋃ i, ⋃ p ∈ u i, actionBowenBall (F p.2 : Set G) p.1 ε)),
      ∑' i : ℕ, match u i with
        | none => 0
        | some p => ENNReal.ofReal (Real.exp (-s * supOrbitPotentialSum (F p.2) Φ p.1 ε))

theorem altKatokBSPremeasure_def (F : ℕ → Finset G) (Φ : C(X, ℝ)) (μ : Measure X)
    (s : ℝ) (N : ℕ) (ε δ : ℝ) :
    altKatokBSPremeasure F Φ μ s N ε δ =
      ⨅ (u : ℕ → Option (X × ℕ))
        (_ : ∀ i p, u i = some p → N ≤ p.2)
        (_ : ENNReal.ofReal (1 - δ) < μ (⋃ i, ⋃ p ∈ u i, actionBowenBall (F p.2 : Set G) p.1 ε)),
          ∑' i : ℕ, match u i with
            | none => 0
            | some p => ENNReal.ofReal
                (Real.exp (-s * supOrbitPotentialSum (F p.2) Φ p.1 ε)) := by rfl

/-- Supremum-evaluated Katok BS measure `\widetilde{\Lambda}^s_ε(μ, F, Φ, δ)`. -/
noncomputable def altKatokBSMeasure (F : ℕ → Finset G) (Φ : C(X, ℝ)) (μ : Measure X)
    (s ε δ : ℝ) : ℝ≥0∞ :=
  ⨆ N : ℕ, altKatokBSPremeasure F Φ μ s N ε δ

theorem altKatokBSMeasure_def (F : ℕ → Finset G) (Φ : C(X, ℝ)) (μ : Measure X) (s ε δ : ℝ) :
    altKatokBSMeasure F Φ μ s ε δ = ⨆ N : ℕ, altKatokBSPremeasure F Φ μ s N ε δ := by rfl

/-- Supremum-evaluated Katok BS critical threshold `\widetilde{\Lambda}_ε(μ, F, Φ, δ)`. -/
noncomputable def altKatokBSScaleThreshold (F : ℕ → Finset G) (Φ : C(X, ℝ)) (μ : Measure X)
    (ε δ : ℝ) : ℝ≥0∞ :=
  ⨅ (s : ℝ≥0) (_ : altKatokBSMeasure F Φ μ (s : ℝ) ε δ = 0), (s : ℝ≥0∞)

theorem altKatokBSScaleThreshold_def (F : ℕ → Finset G) (Φ : C(X, ℝ)) (μ : Measure X)
    (ε δ : ℝ) :
    altKatokBSScaleThreshold F Φ μ ε δ =
      ⨅ (s : ℝ≥0) (_ : altKatokBSMeasure F Φ μ (s : ℝ) ε δ = 0), (s : ℝ≥0∞) := by rfl

/-- BS dimension of `μ` at scale `ε`, `dim_μ^{\widetilde{BS}}(F, Φ, ε)`. -/
noncomputable def measureBSScaleDim (F : ℕ → Finset G) (Φ : C(X, ℝ)) (μ : Measure X)
    (ε : ℝ) : ℝ≥0∞ :=
  ⨆ (δ : ℝ) (_ : δ ∈ Set.Ioo 0 1),
    ⨅ (H : Set X) (_ : ENNReal.ofReal (1 - δ) ≤ μ H), altBSScaleDim F Φ H ε

theorem measureBSScaleDim_def (F : ℕ → Finset G) (Φ : C(X, ℝ)) (μ : Measure X) (ε : ℝ) :
    measureBSScaleDim F Φ μ ε =
      ⨆ (δ : ℝ) (_ : δ ∈ Set.Ioo 0 1),
        ⨅ (H : Set X) (_ : ENNReal.ofReal (1 - δ) ≤ μ H), altBSScaleDim F Φ H ε := by rfl

/-- BS dimension of `μ`, `dim_μ^{\widetilde{BS}}(F, Φ)`. -/
noncomputable def measureBSDim (F : ℕ → Finset G) (Φ : C(X, ℝ)) (μ : Measure X) : ℝ≥0∞ :=
  ⨆ (ε : ℝ) (_ : 0 < ε), measureBSScaleDim F Φ μ ε

theorem measureBSDim_def (F : ℕ → Finset G) (Φ : C(X, ℝ)) (μ : Measure X) :
    measureBSDim F Φ μ = ⨆ (ε : ℝ) (_ : 0 < ε), measureBSScaleDim F Φ μ ε := by rfl

/-- Katok BS packing premeasure `\Xi^s_ε(μ, F, Φ, δ)`. -/
noncomputable def katokBSPackingPremeasure (F : ℕ → Finset G) (Φ : C(X, ℝ)) (μ : Measure X)
    (s ε δ : ℝ) : ℝ≥0∞ :=
  ⨅ (U : ℕ → Set X) (_ : ENNReal.ofReal (1 - δ) ≤ μ (⋃ i, U i)),
    ∑' i : ℕ, altBSPackingMeasure F Φ (U i) s ε

theorem katokBSPackingPremeasure_def (F : ℕ → Finset G) (Φ : C(X, ℝ)) (μ : Measure X)
    (s ε δ : ℝ) :
    katokBSPackingPremeasure F Φ μ s ε δ =
      ⨅ (U : ℕ → Set X) (_ : ENNReal.ofReal (1 - δ) ≤ μ (⋃ i, U i)),
        ∑' i : ℕ, altBSPackingMeasure F Φ (U i) s ε := by rfl

/-- Katok BS packing threshold `\Xi_ε(μ, F, Φ, δ)`. -/
noncomputable def katokBSPackingThreshold (F : ℕ → Finset G) (Φ : C(X, ℝ)) (μ : Measure X)
    (ε δ : ℝ) : ℝ≥0∞ :=
  ⨅ (s : ℝ≥0) (_ : katokBSPackingPremeasure F Φ μ (s : ℝ) ε δ = 0), (s : ℝ≥0∞)

theorem katokBSPackingThreshold_def (F : ℕ → Finset G) (Φ : C(X, ℝ)) (μ : Measure X) (ε δ : ℝ) :
    katokBSPackingThreshold F Φ μ ε δ =
      ⨅ (s : ℝ≥0) (_ : katokBSPackingPremeasure F Φ μ (s : ℝ) ε δ = 0), (s : ℝ≥0∞) := by rfl

/-- Katok BS packing dimension of `μ` at scale `ε`. -/
noncomputable def katokBSPackingScaleDim (F : ℕ → Finset G) (Φ : C(X, ℝ)) (μ : Measure X)
    (ε : ℝ) : ℝ≥0∞ :=
  ⨆ (δ : ℝ) (_ : δ ∈ Set.Ioo 0 1), katokBSPackingThreshold F Φ μ ε δ

theorem katokBSPackingScaleDim_def (F : ℕ → Finset G) (Φ : C(X, ℝ)) (μ : Measure X) (ε : ℝ) :
    katokBSPackingScaleDim F Φ μ ε =
      ⨆ (δ : ℝ) (_ : δ ∈ Set.Ioo 0 1), katokBSPackingThreshold F Φ μ ε δ := by rfl

/-- Katok BS packing dimension of `μ`, `dim_μ^{\widetilde{KP}}(F, Φ)`. -/
noncomputable def katokBSPackingDim (F : ℕ → Finset G) (Φ : C(X, ℝ)) (μ : Measure X) : ℝ≥0∞ :=
  ⨆ (ε : ℝ) (_ : 0 < ε), katokBSPackingScaleDim F Φ μ ε

theorem katokBSPackingDim_def (F : ℕ → Finset G) (Φ : C(X, ℝ)) (μ : Measure X) :
    katokBSPackingDim F Φ μ = ⨆ (ε : ℝ) (_ : 0 < ε), katokBSPackingScaleDim F Φ μ ε := by rfl

/-- BS packing dimension of `μ` at scale `ε`, `dim_μ^{\widetilde{BSP}}(F, Φ, ε)`. -/
noncomputable def measureBSPackingScaleDim (F : ℕ → Finset G) (Φ : C(X, ℝ)) (μ : Measure X)
    (ε : ℝ) : ℝ≥0∞ :=
  ⨆ (δ : ℝ) (_ : δ ∈ Set.Ioo 0 1),
    ⨅ (H : Set X) (_ : ENNReal.ofReal (1 - δ) ≤ μ H), altBSPackingScaleDim F Φ H ε

theorem measureBSPackingScaleDim_def (F : ℕ → Finset G) (Φ : C(X, ℝ)) (μ : Measure X) (ε : ℝ) :
    measureBSPackingScaleDim F Φ μ ε =
      ⨆ (δ : ℝ) (_ : δ ∈ Set.Ioo 0 1),
        ⨅ (H : Set X) (_ : ENNReal.ofReal (1 - δ) ≤ μ H), altBSPackingScaleDim F Φ H ε := by rfl

/-- BS packing dimension of `μ`, `dim_μ^{\widetilde{BSP}}(F, Φ)`. -/
noncomputable def measureBSPackingDim (F : ℕ → Finset G) (Φ : C(X, ℝ)) (μ : Measure X) :
    ℝ≥0∞ :=
  ⨆ (ε : ℝ) (_ : 0 < ε), measureBSPackingScaleDim F Φ μ ε

theorem measureBSPackingDim_def (F : ℕ → Finset G) (Φ : C(X, ℝ)) (μ : Measure X) :
    measureBSPackingDim F Φ μ = ⨆ (ε : ℝ) (_ : 0 < ε), measureBSPackingScaleDim F Φ μ ε := by rfl

end MeasureAndKatokDefs

section WeightedDefs

variable {G X : Type*} [Monoid G] [PseudoMetricSpace X] [MulAction G X]

/-- Weighted BS premeasure `W^s_{N,ε}(g, F, Φ)` for `g : X → ℝ` in `ℝ≥0∞`. -/
noncomputable def weightedBSPremeasure (F : ℕ → Finset G) (Φ : C(X, ℝ)) (g : X → ℝ)
    (s : ℝ) (N : ℕ) (ε : ℝ) : ℝ≥0∞ :=
  ⨅ (u : ℕ → Option (X × ℕ × ℝ≥0))
    (_ : ∀ i p, u i = some p → N ≤ p.2.1 ∧ 0 < p.2.2)
    (_ : ∀ z : X, ENNReal.ofReal (g z) ≤
      ∑' i : ℕ, match u i with
        | none => 0
        | some p =>
            (actionBowenBall (F p.2.1 : Set G) p.1 ε).indicator (fun _ ↦ (p.2.2 : ℝ≥0∞)) z),
      ∑' i : ℕ, match u i with
        | none => 0
        | some p => (p.2.2 : ℝ≥0∞) *
            ENNReal.ofReal (Real.exp (-s * supOrbitPotentialSum (F p.2.1) Φ p.1 ε))

theorem weightedBSPremeasure_def (F : ℕ → Finset G) (Φ : C(X, ℝ)) (g : X → ℝ)
    (s : ℝ) (N : ℕ) (ε : ℝ) :
    weightedBSPremeasure F Φ g s N ε =
      ⨅ (u : ℕ → Option (X × ℕ × ℝ≥0))
        (_ : ∀ i p, u i = some p → N ≤ p.2.1 ∧ 0 < p.2.2)
        (_ : ∀ z : X, ENNReal.ofReal (g z) ≤
          ∑' i : ℕ, match u i with
            | none => 0
            | some p =>
                (actionBowenBall (F p.2.1 : Set G) p.1 ε).indicator (fun _ ↦ (p.2.2 : ℝ≥0∞)) z),
          ∑' i : ℕ, match u i with
            | none => 0
            | some p => (p.2.2 : ℝ≥0∞) *
                ENNReal.ofReal (Real.exp (-s * supOrbitPotentialSum (F p.2.1) Φ p.1 ε)) := by rfl

/-- Weighted BS measure `W^s_ε(H, F, Φ)` for `H : Set X`. -/
noncomputable def weightedBSMeasure (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X) (s ε : ℝ) :
    ℝ≥0∞ :=
  ⨆ N : ℕ, weightedBSPremeasure F Φ (Set.indicator H 1) s N ε

theorem weightedBSMeasure_def (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X) (s ε : ℝ) :
    weightedBSMeasure F Φ H s ε =
      ⨆ N : ℕ, weightedBSPremeasure F Φ (Set.indicator H 1) s N ε := by rfl

/-- Scale-level weighted BS dimension `W_ε(H, F, Φ)` in `ℝ≥0∞`. -/
noncomputable def weightedBSScaleDim (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X) (ε : ℝ) :
    ℝ≥0∞ :=
  ⨅ (s : ℝ≥0) (_ : weightedBSMeasure F Φ H (s : ℝ) ε = 0), (s : ℝ≥0∞)

theorem weightedBSScaleDim_def (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X) (ε : ℝ) :
    weightedBSScaleDim F Φ H ε =
      ⨅ (s : ℝ≥0) (_ : weightedBSMeasure F Φ H (s : ℝ) ε = 0), (s : ℝ≥0∞) := by rfl

/-- Weighted BS dimension `dim_H^{\widetilde{BS,WB}}(F, Φ)` in `ℝ≥0∞`. -/
noncomputable def weightedBSDim (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X) : ℝ≥0∞ :=
  ⨆ (ε : ℝ) (_ : 0 < ε), weightedBSScaleDim F Φ H ε

theorem weightedBSDim_def (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X) :
    weightedBSDim F Φ H = ⨆ (ε : ℝ) (_ : 0 < ε), weightedBSScaleDim F Φ H ε := by rfl

/-- Center-evaluated weighted BS premeasure `\widetilde{W}^s_{N,ε}(g, F, Φ)`. -/
noncomputable def altWeightedBSPremeasure (F : ℕ → Finset G) (Φ : C(X, ℝ)) (g : X → ℝ)
    (s : ℝ) (N : ℕ) (ε : ℝ) : ℝ≥0∞ :=
  ⨅ (u : ℕ → Option (X × ℕ × ℝ≥0))
    (_ : ∀ i p, u i = some p → N ≤ p.2.1 ∧ 0 < p.2.2)
    (_ : ∀ z : X, ENNReal.ofReal (g z) ≤
      ∑' i : ℕ, match u i with
        | none => 0
        | some p =>
            (actionBowenBall (F p.2.1 : Set G) p.1 ε).indicator (fun _ ↦ (p.2.2 : ℝ≥0∞)) z),
      ∑' i : ℕ, match u i with
        | none => 0
        | some p => (p.2.2 : ℝ≥0∞) *
            ENNReal.ofReal (Real.exp (-s * orbitPotentialSum (F p.2.1) Φ p.1))

theorem altWeightedBSPremeasure_def (F : ℕ → Finset G) (Φ : C(X, ℝ)) (g : X → ℝ)
    (s : ℝ) (N : ℕ) (ε : ℝ) :
    altWeightedBSPremeasure F Φ g s N ε =
      ⨅ (u : ℕ → Option (X × ℕ × ℝ≥0))
        (_ : ∀ i p, u i = some p → N ≤ p.2.1 ∧ 0 < p.2.2)
        (_ : ∀ z : X, ENNReal.ofReal (g z) ≤
          ∑' i : ℕ, match u i with
            | none => 0
            | some p =>
                (actionBowenBall (F p.2.1 : Set G) p.1 ε).indicator (fun _ ↦ (p.2.2 : ℝ≥0∞)) z),
          ∑' i : ℕ, match u i with
            | none => 0
            | some p => (p.2.2 : ℝ≥0∞) *
                ENNReal.ofReal (Real.exp (-s * orbitPotentialSum (F p.2.1) Φ p.1)) := by rfl

/-- Center-evaluated weighted BS measure `\widetilde{W}^s_ε(H, F, Φ)`. -/
noncomputable def altWeightedBSMeasure (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X) (s ε : ℝ) :
    ℝ≥0∞ :=
  ⨆ N : ℕ, altWeightedBSPremeasure F Φ (Set.indicator H 1) s N ε

theorem altWeightedBSMeasure_def (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X) (s ε : ℝ) :
    altWeightedBSMeasure F Φ H s ε =
      ⨆ N : ℕ, altWeightedBSPremeasure F Φ (Set.indicator H 1) s N ε := by rfl

/-- Center-evaluated scale-level weighted BS dimension `\widetilde{W}_ε(H, F, Φ)`. -/
noncomputable def altWeightedBSScaleDim (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X) (ε : ℝ) :
    ℝ≥0∞ :=
  ⨅ (s : ℝ≥0) (_ : altWeightedBSMeasure F Φ H (s : ℝ) ε = 0), (s : ℝ≥0∞)

theorem altWeightedBSScaleDim_def (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X) (ε : ℝ) :
    altWeightedBSScaleDim F Φ H ε =
      ⨅ (s : ℝ≥0) (_ : altWeightedBSMeasure F Φ H (s : ℝ) ε = 0), (s : ℝ≥0∞) := by rfl

/-- Center-evaluated weighted BS dimension `\widetilde{dim}_H^{\widetilde{BS,WB}}(F, Φ)`. -/
noncomputable def altWeightedBSDim (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X) : ℝ≥0∞ :=
  ⨆ (ε : ℝ) (_ : 0 < ε), altWeightedBSScaleDim F Φ H ε

theorem altWeightedBSDim_def (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X) :
    altWeightedBSDim F Φ H = ⨆ (ε : ℝ) (_ : 0 < ε), altWeightedBSScaleDim F Φ H ε := by rfl

end WeightedDefs

end Papers.arxiv_2507_00703
