module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiri Artstein-Avidan, Arnon Chor, Dan
   Florentin, "Isometries of the class of ball-bodies", arXiv:2503.02599v2,
   https://arxiv.org/abs/2503.02599v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.Blaschke
public import PaperLib.Geometry.Convex.SupportFunction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Affine.Isometry

/-!
# Core Definitions for Ball-Bodies and Hausdorff Isometries

Core definitions and foundational properties for the formalization of Artstein-Avidan, Chor, and
Florentin, *Isometries of the class of ball-bodies* (`arXiv:2503.02599`):

- Ambient Euclidean space `Eucl n := EuclideanSpace ℝ (Fin n)` and convex bodies
  `ConvexBody (Eucl n)` equipped with the Hausdorff metric `dist`.
- The Euclidean unit ball `unitBall n`, translated unit balls `BallBody.translatedUnitBall x`,
  singleton bodies `BallBody.singleton x`, and the $c$-transform / $c$-dual set
  `cDualSet S = {y | ∀ x ∈ S, dist x y ≤ 1}` (equivalently $\bigcap_{x \in S} (x + B_2^n)$).
- The class of ball-bodies `IsBallBody K` (convex bodies that are intersections of closed Euclidean
  unit balls) and the bundled subtype `BallBody n`, together with $c$-duality
  `BallBody.cDual : BallBody n → BallBody n`, involution `BallBody.cDual_cDual`, isometric
  property `BallBody.isometry_cDual`, support-function identity
  `BallBody.innerSupportFun_cDual`, Minkowski average `BallBody.avg`, and rigid-motion action
  `BallBody.rigidMotionImage`.
- Hausdorff distance formulas along convex combinations (`dist_convexComb_left`,
  `dist_convexComb_right`, `dist_convexComb_geodesic`, `dist_avg_left`, `dist_avg_right`), lenses
  (`IsLens`, `IsProperLens`), $\mathcal{S}_n$-cuteness (`IsSnCute`), and $\mathcal{K}^n$-cuteness
  (`IsKnCute`).

## Main declarations

- `Papers.«arxiv-2503.02599».Eucl`: $n$-dimensional Euclidean space `EuclideanSpace ℝ (Fin n)`.
- `Papers.«arxiv-2503.02599».unitBall`: the closed Euclidean unit ball $B_2^n$ as a `ConvexBody`.
- `Papers.«arxiv-2503.02599».cDualSet`: the set-level $c$-transform $\bigcap_{x \in S} (x + B_2^n)$.
- `Papers.«arxiv-2503.02599».IsBallBody`: predicate asserting $K \in \mathcal{S}_n$.
- `Papers.«arxiv-2503.02599».BallBody`: subtype of ball-bodies in $\mathbb{R}^n$.
- `Papers.«arxiv-2503.02599».BallBody.cDual`: $c$-duality $K \mapsto K^c$ on `BallBody n`.
- `Papers.«arxiv-2503.02599».BallBody.avg`: equal-weight Minkowski average $\frac{1}{2}(K_0 + K_1)$.
- `Papers.«arxiv-2503.02599».BallBody.rigidMotionImage`: action of a rigid motion on `BallBody n`.
- `Papers.«arxiv-2503.02599».IsLens`, `Papers.«arxiv-2503.02599».IsProperLens`: lens predicates.
- `Papers.«arxiv-2503.02599».IsSnCute`, `Papers.«arxiv-2503.02599».IsKnCute`: unique-midpoint
  cuteness predicates.

## Source correspondence

- `main.tex` (`arXiv:2503.02599`):
  - Introduction (lines 161–171): `Eucl`, `unitBall`, `cDualSet`, `IsBallBody`, `BallBody`,
    `BallBody.cDual`, `BallBody.cDual_cDual`, `BallBody.isometry_cDual`,
    `BallBody.innerSupportFun_cDual`
  - Geodesic formulas (lines 188–194): `dist_convexComb_left`, `dist_convexComb_right`,
    `dist_convexComb_geodesic`, `dist_avg_left`, `dist_avg_right`
  - Definition 3 (lines 207–210): `IsSnCute`, `IsKnCute`
  - Lens definition (line 251): `IsLens`, `IsProperLens`
-/

public section

open Metric Set Topology
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2503_02599

/-! ### Ambient space, unit ball, and set-level $c$-transform -/

/-- Ambient $n$-dimensional Euclidean space $\mathbb{R}^n$. -/
abbrev Eucl (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The closed Euclidean unit ball $B_2^n = \overline{B}(0, 1)$ as a convex body in
$\mathbb{R}^n$. -/
noncomputable def unitBall (n : ℕ) : ConvexBody (Eucl n) :=
  ConvexBody.closedBall (0 : Eucl n) 1 zero_le_one

/-- Definitional unfolding of `unitBall`. -/
theorem unitBall_def (n : ℕ) :
    unitBall n = ConvexBody.closedBall (0 : Eucl n) 1 zero_le_one := (rfl)

/-- The underlying set of `unitBall n` is `Metric.closedBall 0 1`. -/
@[simp, grind =]
theorem coe_unitBall (n : ℕ) :
    (unitBall n : Set (Eucl n)) = Metric.closedBall (0 : Eucl n) 1 :=
  ConvexBody.coe_closedBall 0 1 zero_le_one

/-- Membership in `unitBall n` is equivalent to `‖x‖ ≤ 1`. -/
@[simp, grind =]
theorem mem_unitBall {n : ℕ} {x : Eucl n} :
    x ∈ unitBall n ↔ ‖x‖ ≤ 1 := by
  simp [unitBall_def]

/-- The set-level $c$-transform $S^c = \bigcap_{x \in S} (x + B_2^n) =
$\{y \in \mathbb{R}^n \mid \forall x \in S,\ \|x - y\| \le 1\}$. -/
def cDualSet {n : ℕ} (S : Set (Eucl n)) : Set (Eucl n) :=
  {y : Eucl n | ∀ x ∈ S, dist x y ≤ 1}

/-- Definitional unfolding of `cDualSet`. -/
theorem cDualSet_def {n : ℕ} (S : Set (Eucl n)) :
    cDualSet S = {y : Eucl n | ∀ x ∈ S, dist x y ≤ 1} := (rfl)

/-- Membership criterion for `cDualSet`. -/
@[simp, grind =]
theorem mem_cDualSet {n : ℕ} {S : Set (Eucl n)} {y : Eucl n} :
    y ∈ cDualSet S ↔ ∀ x ∈ S, dist x y ≤ 1 := Iff.rfl

/-- `cDualSet S` equals the intersection of closed unit balls centered at points of `S`. -/
theorem cDualSet_eq_biInter_closedBall {n : ℕ} (S : Set (Eucl n)) :
    cDualSet S = ⋂ x ∈ S, Metric.closedBall x 1 := by
  ext y
  simp [mem_cDualSet, dist_comm]

/-- `cDualSet S` is closed for every subset `S`. -/
theorem isClosed_cDualSet {n : ℕ} (S : Set (Eucl n)) :
    IsClosed (cDualSet S) := by
  rw [cDualSet_eq_biInter_closedBall]
  exact isClosed_biInter fun _ _ ↦ Metric.isClosed_closedBall

/-- `cDualSet S` is convex for every subset `S`. -/
theorem convex_cDualSet {n : ℕ} (S : Set (Eucl n)) :
    Convex ℝ (cDualSet S) := by
  rw [cDualSet_eq_biInter_closedBall]
  exact convex_iInter fun x ↦ convex_iInter fun _ ↦ convex_closedBall x 1

/-- If `S` is nonempty, `cDualSet S` is bounded (and hence compact). -/
theorem isCompact_cDualSet {n : ℕ} {S : Set (Eucl n)} (hS : S.Nonempty) :
    IsCompact (cDualSet S) := by
  obtain ⟨x₀, hx₀⟩ := hS
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_cDualSet S) ?_
  refine (Metric.isBounded_closedBall (x := x₀) (r := 1)).subset fun y hy ↦ ?_
  rw [Metric.mem_closedBall, dist_comm]
  exact hy x₀ hx₀

/-- `cDualSet` is order-reversing: `S ⊆ T → cDualSet T ⊆ cDualSet S`. -/
theorem cDualSet_anti {n : ℕ} {S T : Set (Eucl n)} (hST : S ⊆ T) :
    cDualSet T ⊆ cDualSet S := fun _ hy x hx ↦ hy x (hST hx)

/-- Every set `S` is contained in its double $c$-transform `cDualSet (cDualSet S)`. -/
theorem subset_cDualSet_cDualSet {n : ℕ} (S : Set (Eucl n)) :
    S ⊆ cDualSet (cDualSet S) := fun x hx y hy ↦ by
  rw [dist_comm]
  exact hy x hx

/-- Triple $c$-transform collapses to single $c$-transform. -/
@[simp]
theorem cDualSet_cDualSet_cDualSet {n : ℕ} (S : Set (Eucl n)) :
    cDualSet (cDualSet (cDualSet S)) = cDualSet S :=
  Subset.antisymm (cDualSet_anti (subset_cDualSet_cDualSet S)) (subset_cDualSet_cDualSet _)

/-- The $c$-transform of a singleton `{x}` is the closed unit ball `Metric.closedBall x 1`. -/
@[simp]
theorem cDualSet_singleton {n : ℕ} (x : Eucl n) :
    cDualSet ({x} : Set (Eucl n)) = Metric.closedBall x 1 := by
  ext y
  simp [mem_cDualSet, dist_comm]

/-- The $c$-transform of a closed unit ball `Metric.closedBall x 1` is `{x}`. -/
@[simp]
theorem cDualSet_closedBall {n : ℕ} (x : Eucl n) :
    cDualSet (Metric.closedBall x 1) = ({x} : Set (Eucl n)) := by
  ext y
  simp only [mem_cDualSet, Metric.mem_closedBall, mem_singleton_iff]
  refine ⟨fun hy ↦ ?_, fun h y' hy' ↦ by subst h; simpa [dist_comm] using hy'⟩
  by_contra hne
  have hpos : 0 < dist y x := dist_pos.mpr hne
  set z : Eucl n := x + (dist y x)⁻¹ • (x - y)
  have hz_mem : dist z x ≤ 1 := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
      ← dist_eq_norm, dist_comm x y, inv_mul_cancel₀ hpos.ne']
  have hzy : dist z y = dist y x + 1 := by
    rw [dist_eq_norm,
      show z - y = (1 + (dist y x)⁻¹) • (x - y) by simp [z, add_smul, one_smul]; abel,
      norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm, dist_comm x y]
    field_simp [hpos.ne']
  linarith [hy z hz_mem]

/-! ### The class $\mathcal{S}_n$ of ball-bodies -/

/-- A convex body $K \in \mathcal{K}^n$ belongs to the class $\mathcal{S}_n$ of ball-bodies if it
can be written as an intersection of closed Euclidean unit balls. -/
def IsBallBody {n : ℕ} (K : ConvexBody (Eucl n)) : Prop :=
  ∃ C : Set (Eucl n), C.Nonempty ∧ (K : Set (Eucl n)) = ⋂ c ∈ C, Metric.closedBall c 1

/-- Definitional unfolding of `IsBallBody`. -/
theorem isBallBody_def {n : ℕ} (K : ConvexBody (Eucl n)) :
    IsBallBody K =
      ∃ C : Set (Eucl n), C.Nonempty ∧ (K : Set (Eucl n)) = ⋂ c ∈ C, Metric.closedBall c 1 := (rfl)

/-- A convex body $K$ is a ball-body if and only if $K^c$ is nonempty and $K = (K^c)^c$. -/
theorem isBallBody_iff_cDualSet {n : ℕ} (K : ConvexBody (Eucl n)) :
    IsBallBody K ↔ (cDualSet (K : Set (Eucl n))).Nonempty ∧
      (K : Set (Eucl n)) = cDualSet (cDualSet (K : Set (Eucl n))) := by
  refine ⟨?_, fun ⟨hne, heq⟩ ↦ ⟨cDualSet (K : Set (Eucl n)), hne,
    heq.trans (cDualSet_eq_biInter_closedBall _)⟩⟩
  rintro ⟨C, ⟨c₀, hc₀⟩, hK⟩
  have hC_sub : C ⊆ cDualSet (K : Set (Eucl n)) := by
    intro c hc x hx
    rw [hK, mem_iInter₂] at hx
    exact hx c hc
  refine ⟨⟨c₀, hC_sub hc₀⟩, Subset.antisymm (subset_cDualSet_cDualSet _) ?_⟩
  intro x hx
  rw [hK, mem_iInter₂]
  intro c hc
  rw [Metric.mem_closedBall, dist_comm]
  exact hx c (hC_sub hc)

/-- If $K \in \mathcal{S}_n$, then $K^c$ is nonempty, compact, and convex. -/
theorem isBallBody_cDual_props {n : ℕ} {K : ConvexBody (Eucl n)} (hK : IsBallBody K) :
    (cDualSet (K : Set (Eucl n))).Nonempty ∧
      IsCompact (cDualSet (K : Set (Eucl n))) ∧
      Convex ℝ (cDualSet (K : Set (Eucl n))) :=
  ⟨((isBallBody_iff_cDualSet K).mp hK).1,
    isCompact_cDualSet K.nonempty,
    convex_cDualSet (K : Set (Eucl n))⟩

/-- The subtype $\mathcal{S}_n$ of ball-bodies in $\mathbb{R}^n$, equipped with the subspace metric
from `ConvexBody (Eucl n)` (the Hausdorff distance). -/
abbrev BallBody (n : ℕ) := {K : ConvexBody (Eucl n) // IsBallBody K}

namespace BallBody

/-- Extensionality for `BallBody n` via underlying sets. -/
@[ext]
theorem ext {n : ℕ} {K L : BallBody n} (h : (K.1 : Set (Eucl n)) = (L.1 : Set (Eucl n))) :
    K = L :=
  Subtype.ext (ConvexBody.ext h)

/-- The singleton `{x}` as a ball-body in $\mathcal{S}_n$. -/
def singleton {n : ℕ} (x : Eucl n) : BallBody n :=
  ⟨ConvexBody.singleton x, ⟨Metric.closedBall x 1, Metric.nonempty_closedBall.mpr zero_le_one, by
    rw [ConvexBody.coe_singleton, ← cDualSet_closedBall x, cDualSet_eq_biInter_closedBall]⟩⟩

/-- Underlying convex body of `BallBody.singleton x`. -/
@[simp, grind =]
theorem val_singleton {n : ℕ} (x : Eucl n) :
    (singleton x).1 = ConvexBody.singleton x := (rfl)

/-- Underlying set of `BallBody.singleton x`. -/
theorem coe_singleton {n : ℕ} (x : Eucl n) :
    ((singleton x).1 : Set (Eucl n)) = {x} := (rfl)

/-- The closed Euclidean unit ball $x + B_2^n$ centered at $x$ as a ball-body in $\mathcal{S}_n$. -/
noncomputable def translatedUnitBall {n : ℕ} (x : Eucl n) : BallBody n :=
  ⟨ConvexBody.closedBall x 1 zero_le_one, ⟨{x}, singleton_nonempty x, by simp⟩⟩

/-- Underlying convex body of `BallBody.translatedUnitBall x`. -/
@[simp, grind =]
theorem val_translatedUnitBall {n : ℕ} (x : Eucl n) :
    (translatedUnitBall x).1 = ConvexBody.closedBall x 1 zero_le_one := (rfl)

/-- Underlying set of `BallBody.translatedUnitBall x`. -/
theorem coe_translatedUnitBall {n : ℕ} (x : Eucl n) :
    ((translatedUnitBall x).1 : Set (Eucl n)) = Metric.closedBall x 1 :=
  ConvexBody.coe_closedBall x 1 zero_le_one

/-- The $c$-duality map $K \mapsto K^c$ on $\mathcal{S}_n$. -/
def cDual {n : ℕ} (K : BallBody n) : BallBody n :=
  ⟨⟨cDualSet (K.1 : Set (Eucl n)),
      (isBallBody_cDual_props K.2).2.2,
      (isBallBody_cDual_props K.2).2.1,
      (isBallBody_cDual_props K.2).1⟩,
    ⟨(K.1 : Set (Eucl n)), K.1.nonempty, cDualSet_eq_biInter_closedBall _⟩⟩

/-- Underlying set of `K.cDual`. -/
@[simp, grind =]
theorem coe_cDual {n : ℕ} (K : BallBody n) :
    ((K.cDual).1 : Set (Eucl n)) = cDualSet (K.1 : Set (Eucl n)) := (rfl)

/-- $c$-duality is an involution on $\mathcal{S}_n$: $(K^c)^c = K$. -/
@[simp]
theorem cDual_cDual {n : ℕ} (K : BallBody n) :
    K.cDual.cDual = K :=
  ext (((isBallBody_iff_cDualSet K.1).mp K.2).2).symm

/-- $c$-duality maps singletons $\{x\}$ to unit balls $x + B_2^n$. -/
@[simp]
theorem cDual_singleton {n : ℕ} (x : Eucl n) :
    (singleton x).cDual = translatedUnitBall x := by
  ext
  simp

/-- $c$-duality maps unit balls $x + B_2^n$ to singletons $\{x\}$. -/
@[simp]
theorem cDual_translatedUnitBall {n : ℕ} (x : Eucl n) :
    (translatedUnitBall x).cDual = singleton x := by
  rw [← cDual_singleton, cDual_cDual]

/-- Supporting ball property: for $K \in \mathcal{S}_n$, any unit vector $u$, and $x_0 \in K$
maximizing $\langle \cdot, u \rangle$ on $K$, we have $x_0 - u \in K^c$. -/
theorem sub_unit_mem_cDual_of_inner_eq_innerSupportFun {n : ℕ} (K : BallBody n)
    {u : Eucl n} (hu : ‖u‖ = 1) {x₀ : Eucl n} (hx₀ : x₀ ∈ K.1)
    (hmax : inner ℝ x₀ u = K.1.innerSupportFun u) :
    x₀ - u ∈ K.cDual.1 := by
  intro y hy
  rw [dist_eq_norm, norm_sub_rev]
  by_contra! hgt
  have hne : x₀ - y ≠ 0 := by
    intro h0
    have h1 : ‖(x₀ - u) - y‖ = 1 := by
      rw [show (x₀ - u) - y = (x₀ - y) - u by abel, h0, zero_sub, norm_neg, hu]
    linarith
  have hsq_gt : 1 < ‖(x₀ - y) - u‖ ^ 2 := by
    rw [show (x₀ - y) - u = (x₀ - u) - y by abel]
    nlinarith [norm_nonneg ((x₀ - u) - y)]
  have hinner_lt : 2 * inner ℝ (x₀ - y) u < ‖x₀ - y‖ ^ 2 := by
    rw [norm_sub_sq_real, hu, one_pow] at hsq_gt
    linarith
  have hnorm_pos : 0 < ‖x₀ - y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hmem_cc : ∀ {w : Eucl n}, w ∈ K.1 → ∀ c ∈ K.cDual.1, ‖w - c‖ ≤ 1 := by
    intro w hw c hc
    have hw' : w ∈ (K.1 : Set (Eucl n)) := hw
    rw [((isBallBody_iff_cDualSet K.1).mp K.2).2, mem_cDualSet] at hw'
    have hd : dist c w ≤ 1 := hw' c hc
    rwa [dist_eq_norm, norm_sub_rev] at hd
  obtain ⟨c₀, hc₀⟩ := K.cDual.1.nonempty
  have hx₀c : ‖x₀ - c₀‖ ≤ 1 := hmem_cc hx₀ c₀ hc₀
  have hyc : ‖y - c₀‖ ≤ 1 := hmem_cc hy c₀ hc₀
  have hxy_le2 : ‖x₀ - y‖ ≤ 2 := by
    calc ‖x₀ - y‖ = ‖(x₀ - c₀) - (y - c₀)‖ := by congr 1; abel
      _ ≤ ‖x₀ - c₀‖ + ‖y - c₀‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add hx₀c hyc
      _ = 2 := by norm_num
  have hxy_sq_le4 : ‖x₀ - y‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (x₀ - y)]
  set gap : ℝ := ‖x₀ - y‖ ^ 2 - 2 * inner ℝ (x₀ - y) u
  have hgap_pos : 0 < gap := by linarith
  set t : ℝ := min (1 / 2 : ℝ) (gap / (2 * ‖x₀ - y‖ ^ 2))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hgap_pos (by positivity))
  have ht_lt1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have ht_le_gap : t ≤ gap / (2 * ‖x₀ - y‖ ^ 2) := min_le_right _ _
  set r : ℝ := t * (1 - t) * ‖x₀ - y‖ ^ 2
  have hr_nonneg : 0 ≤ r := by
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht_lt1.le
    positivity
  have hr_le1 : r ≤ 1 := by
    have hq : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
    nlinarith
  set s : ℝ := r / 2
  set z : Eucl n := (1 - t) • x₀ + t • y + s • u
  have hz_mem : z ∈ K.1 := by
    have hz_cc : z ∈ cDualSet (cDualSet (K.1 : Set (Eucl n))) := by
      intro c hc
      have hc' : c ∈ K.cDual.1 := hc
      set a : Eucl n := x₀ - c
      set b : Eucl n := y - c
      have ha_le : ‖a‖ ≤ 1 := hmem_cc hx₀ c hc'
      have hb_le : ‖b‖ ≤ 1 := hmem_cc hy c hc'
      have hab : a - b = x₀ - y := by simp [a, b]
      have hconv_id : (1 - t) • a + t • b = ((1 - t) • x₀ + t • y) - c := by
        simp only [a, b]; module
      have hpara : ‖(1 - t) • a + t • b‖ ^ 2 =
          (1 - t) * ‖a‖ ^ 2 + t * ‖b‖ ^ 2 - t * (1 - t) * ‖a - b‖ ^ 2 := by
        have hsum : (1 - t) • a + t • b = a - t • (a - b) := by module
        rw [hsum, norm_sub_sq_real, inner_smul_right, norm_smul,
          Real.norm_of_nonneg ht_pos.le]
        have him : 2 * inner ℝ a (a - b) = ‖a‖ ^ 2 - ‖b‖ ^ 2 + ‖a - b‖ ^ 2 := by
          have hsub : b = a - (a - b) := by abel
          have hb : ‖b‖ ^ 2 = ‖a‖ ^ 2 - 2 * inner ℝ a (a - b) + ‖a - b‖ ^ 2 := by
            conv_lhs => rw [hsub, norm_sub_sq_real]
          linarith
        rw [show 2 * (t * inner ℝ a (a - b)) = t * (2 * inner ℝ a (a - b)) by ring, him]
        ring
      have hmid_sq : ‖((1 - t) • x₀ + t • y) - c‖ ^ 2 ≤ (1 - s) ^ 2 := by
        rw [← hconv_id, hpara, hab]
        have ha2 : ‖a‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg a]
        have hb2 : ‖b‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg b]
        have h1t_nonneg : 0 ≤ 1 - t := sub_nonneg.mpr ht_lt1.le
        have hbound : (1 - t) * ‖a‖ ^ 2 + t * ‖b‖ ^ 2 ≤ 1 := by nlinarith
        have hsq_s : 1 - r ≤ (1 - s) ^ 2 := by
          change 1 - r ≤ (1 - r / 2) ^ 2
          nlinarith [sq_nonneg r]
        linarith
      have hmid_le : ‖((1 - t) • x₀ + t • y) - c‖ ≤ 1 - s := by
        have h1s : 0 ≤ 1 - s := by simp only [s]; linarith
        nlinarith [norm_nonneg (((1 - t) • x₀ + t • y) - c)]
      rw [dist_eq_norm, norm_sub_rev]
      calc ‖z - c‖ = ‖(((1 - t) • x₀ + t • y) - c) + s • u‖ := by
            congr 1; simp [z]; abel
        _ ≤ ‖((1 - t) • x₀ + t • y) - c‖ + ‖s • u‖ := norm_add_le _ _
        _ = ‖((1 - t) • x₀ + t • y) - c‖ + s := by
            rw [norm_smul, Real.norm_of_nonneg (by positivity), hu, mul_one]
        _ ≤ (1 - s) + s := add_le_add hmid_le le_rfl
        _ = 1 := by ring
    change z ∈ (K.1 : Set (Eucl n))
    rw [((isBallBody_iff_cDualSet K.1).mp K.2).2]
    exact hz_cc
  have hlt_supp : K.1.innerSupportFun u < inner ℝ z u := by
    have hz_rew : z = x₀ - t • (x₀ - y) + s • u := by
      simp only [z]; module
    rw [hz_rew, inner_add_left, inner_sub_left, inner_smul_left, inner_smul_left,
      real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
    simp only [RCLike.conj_to_real]
    rw [hmax]
    have hgap_t : 2 * t * ‖x₀ - y‖ ^ 2 ≤ gap := by
      have h1 : t * (2 * ‖x₀ - y‖ ^ 2) ≤ gap := (le_div_iff₀ (by positivity)).mp ht_le_gap
      linarith
    have hs_eq : s = (1 - t) * t * ‖x₀ - y‖ ^ 2 / 2 := by simp only [s, r]; ring
    have hpos_diff : 0 < s - t * inner ℝ (x₀ - y) u := by
      rw [hs_eq]
      nlinarith
    linarith
  linarith [K.1.inner_le_innerSupportFun u hz_mem]

/-- Support function relation for $c$-duality: for any $K \in \mathcal{S}_n$ and unit vector $u$,
$h_{K^c}(u) = 1 - h_K(-u)$. -/
theorem innerSupportFun_cDual {n : ℕ} (K : BallBody n) {u : Eucl n} (hu : ‖u‖ = 1) :
    K.cDual.1.innerSupportFun u = 1 - K.1.innerSupportFun (-u) := by
  have hneg_u : ‖-u‖ = 1 := by simpa using hu
  obtain ⟨x₀, hx₀, hmax⟩ := K.1.exists_mem_inner_eq_innerSupportFun (-u)
  have hsub : x₀ - (-u) ∈ K.cDual.1 :=
    K.sub_unit_mem_cDual_of_inner_eq_innerSupportFun hneg_u hx₀ hmax
  refine le_antisymm ?_ ?_
  · refine K.cDual.1.innerSupportFun_le_iff.mpr fun y hy ↦ ?_
    have hdist : ‖x₀ - y‖ ≤ 1 := hy x₀ hx₀
    have hcs : inner ℝ (x₀ - y) (-u) ≤ 1 := by
      calc inner ℝ (x₀ - y) (-u) ≤ ‖x₀ - y‖ * ‖-u‖ := real_inner_le_norm _ _
        _ ≤ 1 * 1 := mul_le_mul hdist hneg_u.le (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    rw [inner_sub_left, inner_neg_right, inner_neg_right] at hcs
    have hmax' : -inner ℝ x₀ u = K.1.innerSupportFun (-u) := by
      simpa [inner_neg_right] using hmax
    linarith
  · calc 1 - K.1.innerSupportFun (-u)
      _ = inner ℝ (x₀ + u) u := by
          rw [← hmax, inner_add_left, real_inner_self_eq_norm_sq, hu, one_pow, inner_neg_right]
          ring
      _ ≤ K.cDual.1.innerSupportFun u := by
          simpa [sub_neg_eq_add] using K.cDual.1.inner_le_innerSupportFun u hsub

/-- $c$-duality is an isometry on $\mathcal{S}_n$ with respect to the Hausdorff distance. -/
theorem isometry_cDual {n : ℕ} : Isometry (cDual (n := n)) := by
  have hle : ∀ A B : BallBody n, dist A.cDual.1 B.cDual.1 ≤ dist A.1 B.1 := by
    intro A B
    rw [ConvexBody.dist_eq_sSup_closedBall_abs_supportFun_sub]
    refine csSup_le ((Metric.nonempty_closedBall.mpr zero_le_one).image _) ?_
    rintro _ ⟨f, hf, rfl⟩
    let u : Eucl n := (InnerProductSpace.toDual ℝ (Eucl n)).symm f
    have hu_le : ‖u‖ ≤ 1 := by simpa [u] using hf
    by_cases hu0 : u = 0
    · have hf0 : f = 0 := by
        rw [← (InnerProductSpace.toDual ℝ (Eucl n)).apply_symm_apply f]
        simp [u, hu0]
      simp [hf0]
    · have hunorm : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      let v : Eucl n := ‖u‖⁻¹ • u
      have hv : ‖v‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hunorm.le), inv_mul_cancel₀ hunorm.ne']
      have hf_eq : f = ‖u‖ • InnerProductSpace.toDual ℝ (Eucl n) v := by
        rw [← (InnerProductSpace.toDual ℝ (Eucl n)).apply_symm_apply f]
        change InnerProductSpace.toDual ℝ (Eucl n) u = _
        rw [← map_smul, show ‖u‖ • v = u by simp [v, smul_smul, mul_inv_cancel₀ hunorm.ne']]
      let g : StrongDual ℝ (Eucl n) := InnerProductSpace.toDual ℝ (Eucl n) (-v)
      have hg_mem : g ∈ Metric.closedBall (0 : StrongDual ℝ (Eucl n)) 1 := by
        simp [g, hv]
      have hA_supp : A.cDual.1.supportFun f = ‖u‖ * (1 - A.1.innerSupportFun (-v)) := by
        rw [hf_eq, A.cDual.1.supportFun_smul_of_nonneg _ hunorm.le,
          ← A.cDual.1.innerSupportFun_eq_supportFun_toDual, A.innerSupportFun_cDual hv]
      have hB_supp : B.cDual.1.supportFun f = ‖u‖ * (1 - B.1.innerSupportFun (-v)) := by
        rw [hf_eq, B.cDual.1.supportFun_smul_of_nonneg _ hunorm.le,
          ← B.cDual.1.innerSupportFun_eq_supportFun_toDual, B.innerSupportFun_cDual hv]
      dsimp only
      rw [hA_supp, hB_supp,
        show ‖u‖ * (1 - A.1.innerSupportFun (-v)) - ‖u‖ * (1 - B.1.innerSupportFun (-v)) =
          ‖u‖ * (B.1.innerSupportFun (-v) - A.1.innerSupportFun (-v)) by ring,
        abs_mul, abs_of_nonneg hunorm.le, abs_sub_comm]
      calc ‖u‖ * |A.1.innerSupportFun (-v) - B.1.innerSupportFun (-v)|
        _ ≤ 1 * |A.1.innerSupportFun (-v) - B.1.innerSupportFun (-v)| :=
            mul_le_mul_of_nonneg_right hu_le (abs_nonneg _)
        _ = |A.1.supportFun g - B.1.supportFun g| := by
            rw [one_mul, A.1.innerSupportFun_eq_supportFun_toDual,
              B.1.innerSupportFun_eq_supportFun_toDual]
        _ ≤ dist A.1 B.1 := by
            rw [ConvexBody.dist_eq_sSup_closedBall_abs_supportFun_sub]
            refine le_csSup ?_ ⟨g, hg_mem, rfl⟩
            refine ⟨sSup ((‖·‖) '' (A.1 : Set (Eucl n))) +
              sSup ((‖·‖) '' (B.1 : Set (Eucl n))), ?_⟩
            rintro _ ⟨ψ, hψ, rfl⟩
            have hψ1 : ‖ψ‖ ≤ 1 := by simpa using hψ
            have hbdA := A.1.abs_supportFun_sub_le ψ 0
            have hbdB := B.1.abs_supportFun_sub_le ψ 0
            simp only [ConvexBody.supportFun_zero_right, sub_zero] at hbdA hbdB
            have hA1 : |A.1.supportFun ψ| ≤ sSup ((‖·‖) '' (A.1 : Set (Eucl n))) :=
              hbdA.trans (mul_le_of_le_one_right A.1.sSup_norm_image_nonneg hψ1)
            have hB1 : |B.1.supportFun ψ| ≤ sSup ((‖·‖) '' (B.1 : Set (Eucl n))) :=
              hbdB.trans (mul_le_of_le_one_right B.1.sSup_norm_image_nonneg hψ1)
            exact (abs_sub _ _).trans (add_le_add hA1 hB1)
  refine Isometry.of_dist_eq fun K L ↦ le_antisymm (hle K L) ?_
  calc dist K.1 L.1 = dist K.cDual.cDual.1 L.cDual.cDual.1 := by rw [cDual_cDual, cDual_cDual]
    _ ≤ dist K.cDual.1 L.cDual.1 := hle K.cDual L.cDual

/-- $c$-duality bundled as a bijective isometry `BallBody n ≃ᵢ BallBody n`. -/
def cDualEquiv (n : ℕ) : BallBody n ≃ᵢ BallBody n where
  toFun := cDual
  invFun := cDual
  left_inv := cDual_cDual
  right_inv := cDual_cDual
  isometry_toFun := isometry_cDual

/-- Evaluation of `cDualEquiv`. -/
@[simp, grind =]
theorem cDualEquiv_apply {n : ℕ} (K : BallBody n) :
    cDualEquiv n K = K.cDual := (rfl)

/-- Any convex combination `(1 - λ) • K₀ + λ • K₁` (`0 ≤ λ ≤ 1`) of ball-bodies belongs to
$\mathcal{S}_n$. -/
theorem isBallBody_convexComb {n : ℕ} (K₀ K₁ : BallBody n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsBallBody ((1 - t) • K₀.1 + t • K₁.1) := by
  set M : ConvexBody (Eucl n) := (1 - t) • K₀.1 + t • K₁.1
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hC_sub : (1 - t) • (K₀.cDual.1 : Set (Eucl n)) + t • (K₁.cDual.1 : Set (Eucl n)) ⊆
      cDualSet (M : Set (Eucl n)) := by
    rintro _ ⟨_, ⟨y₀, hy₀, rfl⟩, _, ⟨y₁, hy₁, rfl⟩, rfl⟩
      _ ⟨_, ⟨x₀, hx₀, rfl⟩, _, ⟨x₁, hx₁, rfl⟩, rfl⟩
    rw [dist_eq_norm]
    have hrew : (1 - t) • x₀ + t • x₁ - ((1 - t) • y₀ + t • y₁) =
        (1 - t) • (x₀ - y₀) + t • (x₁ - y₁) := by
      simp only [smul_sub]; abel
    rw [hrew]
    calc ‖(1 - t) • (x₀ - y₀) + t • (x₁ - y₁)‖
      _ ≤ ‖(1 - t) • (x₀ - y₀)‖ + ‖t • (x₁ - y₁)‖ := norm_add_le _ _
      _ = (1 - t) * ‖x₀ - y₀‖ + t * ‖x₁ - y₁‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg h1t, Real.norm_of_nonneg ht0]
      _ ≤ (1 - t) * 1 + t * 1 := by
          have d0 : ‖x₀ - y₀‖ ≤ 1 := hy₀ x₀ hx₀
          have d1 : ‖x₁ - y₁‖ ≤ 1 := hy₁ x₁ hx₁
          nlinarith
      _ = 1 := by ring
  obtain ⟨y₀, hy₀⟩ := K₀.cDual.1.nonempty
  obtain ⟨y₁, hy₁⟩ := K₁.cDual.1.nonempty
  have hne : (cDualSet (M : Set (Eucl n))).Nonempty :=
    ⟨(1 - t) • y₀ + t • y₁, hC_sub ⟨(1 - t) • y₀, ⟨y₀, hy₀, rfl⟩, t • y₁, ⟨y₁, hy₁, rfl⟩, rfl⟩⟩
  rw [isBallBody_iff_cDualSet]
  refine ⟨hne, Subset.antisymm (subset_cDualSet_cDualSet _) ?_⟩
  let D : ConvexBody (Eucl n) :=
    ⟨cDualSet (cDualSet (M : Set (Eucl n))),
      convex_cDualSet _, isCompact_cDualSet hne,
      M.nonempty.mono (subset_cDualSet_cDualSet _)⟩
  change (D : Set (Eucl n)) ⊆ (M : Set (Eucl n))
  rw [ConvexBody.coe_subset_iff_forall_supportFun_le]
  intro f
  by_cases hf : f = 0
  · simp [hf]
  · have hfnorm : 0 < ‖f‖ := norm_pos_iff.mpr hf
    set u : Eucl n := ‖f‖⁻¹ • ((InnerProductSpace.toDual ℝ (Eucl n)).symm f)
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hfnorm.le),
        LinearIsometryEquiv.norm_map, inv_mul_cancel₀ hfnorm.ne']
    have hf_eq : f = ‖f‖ • InnerProductSpace.toDual ℝ (Eucl n) u := by
      rw [← (InnerProductSpace.toDual ℝ (Eucl n)).apply_symm_apply f]
      change InnerProductSpace.toDual ℝ (Eucl n)
        ((InnerProductSpace.toDual ℝ (Eucl n)).symm f) = _
      simp [u, smul_smul, mul_inv_cancel₀ hfnorm.ne']
    rw [hf_eq, D.supportFun_smul_of_nonneg _ hfnorm.le, M.supportFun_smul_of_nonneg _ hfnorm.le]
    refine mul_le_mul_of_nonneg_left ?_ hfnorm.le
    rw [← D.innerSupportFun_eq_supportFun_toDual, ← M.innerSupportFun_eq_supportFun_toDual]
    refine D.innerSupportFun_le_iff.mpr fun z hz ↦ ?_
    obtain ⟨x₀, hx₀, hmax₀⟩ := K₀.1.exists_mem_inner_eq_innerSupportFun u
    obtain ⟨x₁, hx₁, hmax₁⟩ := K₁.1.exists_mem_inner_eq_innerSupportFun u
    have hw₀ : x₀ - u ∈ K₀.cDual.1 :=
      K₀.sub_unit_mem_cDual_of_inner_eq_innerSupportFun hu hx₀ hmax₀
    have hw₁ : x₁ - u ∈ K₁.cDual.1 :=
      K₁.sub_unit_mem_cDual_of_inner_eq_innerSupportFun hu hx₁ hmax₁
    have hw_mem : (1 - t) • (x₀ - u) + t • (x₁ - u) ∈ cDualSet (M : Set (Eucl n)) :=
      hC_sub ⟨(1 - t) • (x₀ - u), ⟨x₀ - u, hw₀, rfl⟩, t • (x₁ - u), ⟨x₁ - u, hw₁, rfl⟩, rfl⟩
    have hz' : z ∈ cDualSet (cDualSet (M : Set (Eucl n))) := hz
    have hzd : dist z ((1 - t) • (x₀ - u) + t • (x₁ - u)) ≤ 1 := by
      rw [mem_cDualSet] at hz'
      rw [dist_comm]
      exact hz' _ hw_mem
    have hzw : ‖z - ((1 - t) • (x₀ - u) + t • (x₁ - u))‖ ≤ 1 := by
      rwa [dist_eq_norm] at hzd
    have hcs : inner ℝ (z - ((1 - t) • (x₀ - u) + t • (x₁ - u))) u ≤ 1 := by
      calc inner ℝ (z - ((1 - t) • (x₀ - u) + t • (x₁ - u))) u
        _ ≤ ‖z - ((1 - t) • (x₀ - u) + t • (x₁ - u))‖ * ‖u‖ := real_inner_le_norm _ _
        _ ≤ 1 * 1 := mul_le_mul hzw hu.le (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hrew : (1 - t) • (x₀ - u) + t • (x₁ - u) = ((1 - t) • x₀ + t • x₁) - u := by
      module
    rw [hrew, inner_sub_left, inner_sub_left, real_inner_self_eq_norm_sq, hu, one_pow] at hcs
    have hM_val : inner ℝ ((1 - t) • x₀ + t • x₁) u ≤ M.innerSupportFun u :=
      M.inner_le_innerSupportFun u ⟨(1 - t) • x₀, ⟨x₀, hx₀, rfl⟩, t • x₁, ⟨x₁, hx₁, rfl⟩, rfl⟩
    linarith

/-- Convex combination `(1 - t) • K₀ + t • K₁` (`0 ≤ t ≤ 1`) as a `BallBody n`. -/
noncomputable def convexComb {n : ℕ} (K₀ K₁ : BallBody n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    BallBody n :=
  ⟨(1 - t) • K₀.1 + t • K₁.1, isBallBody_convexComb K₀ K₁ ht0 ht1⟩

/-- Underlying convex body of `convexComb K₀ K₁ ht0 ht1`. -/
@[simp, grind =]
theorem coe_convexComb {n : ℕ} (K₀ K₁ : BallBody n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (convexComb K₀ K₁ ht0 ht1).1 = (1 - t) • K₀.1 + t • K₁.1 := (rfl)

/-- The equal-weight Minkowski average $\frac{1}{2}(K_0 + K_1)$ of two ball-bodies. -/
noncomputable def avg {n : ℕ} (K₀ K₁ : BallBody n) : BallBody n :=
  convexComb K₀ K₁ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)

/-- Definitional unfolding of `BallBody.avg`. -/
theorem avg_def {n : ℕ} (K₀ K₁ : BallBody n) :
    avg K₀ K₁ = convexComb K₀ K₁ (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1) := (rfl)

/-- Underlying convex body of `avg K₀ K₁`. -/
@[simp, grind =]
theorem coe_avg {n : ℕ} (K₀ K₁ : BallBody n) :
    (avg K₀ K₁).1 = (1 / 2 : ℝ) • K₀.1 + (1 / 2 : ℝ) • K₁.1 := by
  rw [avg_def, coe_convexComb]
  norm_num

/-- $c$-duality commutes with equal-weight Minkowski averages:
$(\frac{1}{2}(K_0 + K_1))^c = \frac{1}{2}(K_0^c + K_1^c)$. -/
theorem cDual_avg {n : ℕ} (K₀ K₁ : BallBody n) :
    (avg K₀ K₁).cDual = avg K₀.cDual K₁.cDual := by
  apply Subtype.ext
  rw [ConvexBody.eq_iff_supportFun_eq]
  ext f
  by_cases hf : f = 0
  · simp [hf]
  · have hfnorm : 0 < ‖f‖ := norm_pos_iff.mpr hf
    set u : Eucl n := ‖f‖⁻¹ • ((InnerProductSpace.toDual ℝ (Eucl n)).symm f)
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hfnorm.le),
        LinearIsometryEquiv.norm_map, inv_mul_cancel₀ hfnorm.ne']
    have hf_eq : f = ‖f‖ • InnerProductSpace.toDual ℝ (Eucl n) u := by
      rw [← (InnerProductSpace.toDual ℝ (Eucl n)).apply_symm_apply f]
      change InnerProductSpace.toDual ℝ (Eucl n)
        ((InnerProductSpace.toDual ℝ (Eucl n)).symm f) = _
      simp [u, smul_smul, mul_inv_cancel₀ hfnorm.ne']
    rw [hf_eq, (avg K₀ K₁).cDual.1.supportFun_smul_of_nonneg _ hfnorm.le,
      (avg K₀.cDual K₁.cDual).1.supportFun_smul_of_nonneg _ hfnorm.le]
    congr 1
    rw [← (avg K₀ K₁).cDual.1.innerSupportFun_eq_supportFun_toDual,
      ← (avg K₀.cDual K₁.cDual).1.innerSupportFun_eq_supportFun_toDual,
      (avg K₀ K₁).innerSupportFun_cDual hu, coe_avg, coe_avg,
      ConvexBody.innerSupportFun_eq_supportFun_toDual,
      ConvexBody.innerSupportFun_eq_supportFun_toDual,
      ConvexBody.supportFun_add, ConvexBody.supportFun_add,
      ConvexBody.supportFun_smul_eq_mul_of_nonneg (by norm_num),
      ConvexBody.supportFun_smul_eq_mul_of_nonneg (by norm_num),
      ConvexBody.supportFun_smul_eq_mul_of_nonneg (by norm_num),
      ConvexBody.supportFun_smul_eq_mul_of_nonneg (by norm_num),
      ← K₀.1.innerSupportFun_eq_supportFun_toDual,
      ← K₁.1.innerSupportFun_eq_supportFun_toDual,
      ← K₀.cDual.1.innerSupportFun_eq_supportFun_toDual,
      ← K₁.cDual.1.innerSupportFun_eq_supportFun_toDual,
      K₀.innerSupportFun_cDual hu, K₁.innerSupportFun_cDual hu]
    ring

/-- Action of a rigid motion $g : \mathbb{R}^n \simeq_{\mathrm{ai}} \mathbb{R}^n$ on
`BallBody n`. -/
noncomputable def rigidMotionImage {n : ℕ} (g : Eucl n ≃ᵃⁱ[ℝ] Eucl n) (K : BallBody n) :
    BallBody n where
  val :=
    { carrier := g '' (K.1 : Set (Eucl n))
      convex' := K.1.convex.affine_image g.toAffineEquiv.toAffineMap
      isCompact' := K.1.isCompact.image g.continuous
      nonempty' := K.1.nonempty.image g }
  property := by
    obtain ⟨C, ⟨c₀, hc₀⟩, hK⟩ := K.2
    refine ⟨g '' C, ⟨g c₀, mem_image_of_mem g hc₀⟩, ?_⟩
    ext y
    simp only [mem_iInter₂, Metric.mem_closedBall]
    refine ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨x, hx, rfl⟩ w ⟨c, hc, rfl⟩
      have hx_mem : x ∈ ⋂ c ∈ C, Metric.closedBall c 1 := hK ▸ hx
      rw [mem_iInter₂] at hx_mem
      rw [g.isometry.dist_eq]
      exact Metric.mem_closedBall.mp (hx_mem c hc)
    · refine ⟨g.symm y, ?_, g.apply_symm_apply y⟩
      rw [hK, mem_iInter₂]
      intro c hc
      rw [Metric.mem_closedBall, ← g.isometry.dist_eq, g.apply_symm_apply]
      exact hy (g c) (mem_image_of_mem g hc)

/-- Underlying set of `rigidMotionImage g K`. -/
@[simp, grind =]
theorem coe_rigidMotionImage {n : ℕ} (g : Eucl n ≃ᵃⁱ[ℝ] Eucl n) (K : BallBody n) :
    ((rigidMotionImage g K).1 : Set (Eucl n)) = g '' (K.1 : Set (Eucl n)) := (rfl)

/-- `rigidMotionImage` is a bijective isometry on `BallBody n`. -/
noncomputable def rigidMotionEquiv {n : ℕ} (g : Eucl n ≃ᵃⁱ[ℝ] Eucl n) :
    BallBody n ≃ᵢ BallBody n where
  toFun := rigidMotionImage g
  invFun := rigidMotionImage g.symm
  left_inv K := by
    ext x
    simp [Set.mem_image]
  right_inv K := by
    ext x
    simp [Set.mem_image]
  isometry_toFun := Isometry.of_dist_eq fun K L ↦ by
    change dist (rigidMotionImage g K).1 (rigidMotionImage g L).1 = dist K.1 L.1
    rw [← ConvexBody.hausdorffDist_coe, ← ConvexBody.hausdorffDist_coe,
      coe_rigidMotionImage, coe_rigidMotionImage, Metric.hausdorffDist_image g.isometry]

/-- Evaluation of `rigidMotionEquiv`. -/
@[simp, grind =]
theorem rigidMotionEquiv_apply {n : ℕ} (g : Eucl n ≃ᵃⁱ[ℝ] Eucl n) (K : BallBody n) :
    rigidMotionEquiv g K = rigidMotionImage g K := (rfl)

/-- Inverse evaluation of `rigidMotionEquiv`. -/
@[simp, grind =]
theorem rigidMotionEquiv_symm_apply {n : ℕ} (g : Eucl n ≃ᵃⁱ[ℝ] Eucl n) (K : BallBody n) :
    (rigidMotionEquiv g).symm K = rigidMotionImage g.symm K := (rfl)

/-- Rigid motions commute with $c$-duality: $(g K)^c = g (K^c)$. -/
theorem cDual_rigidMotionImage {n : ℕ} (g : Eucl n ≃ᵃⁱ[ℝ] Eucl n) (K : BallBody n) :
    (rigidMotionImage g K).cDual = rigidMotionImage g K.cDual := by
  ext y
  simp only [coe_cDual, coe_rigidMotionImage, mem_cDualSet, mem_image, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂]
  refine ⟨fun hy ↦ ⟨g.symm y, fun x hx ↦ ?_, g.apply_symm_apply y⟩, ?_⟩
  · have h := hy x hx
    rwa [← g.apply_symm_apply y, g.isometry.dist_eq] at h
  · rintro ⟨z, hz, rfl⟩ x hx
    rw [g.isometry.dist_eq]
    exact hz x hx

end BallBody

/-! ### Geodesic distance formulas along Minkowski convex combinations -/

/-- For $A, B, C \in \mathcal{K}^n$ and $\lambda \in [0, 1]$,
$\delta((1 - \lambda)A + \lambda C, (1 - \lambda)B + \lambda C) = (1 - \lambda)\delta(A, B)$. -/
theorem dist_convexComb_right_const {n : ℕ} (A B C : ConvexBody (Eucl n)) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    dist ((1 - t) • A + t • C) ((1 - t) • B + t • C) = (1 - t) * dist A B := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  rcases h1t.eq_or_lt with h0 | hpos
  · have ht_eq : t = 1 := by linarith
    subst ht_eq
    simp [ConvexBody.dist_eq_sSup_closedBall_abs_supportFun_sub]
  · rw [ConvexBody.dist_eq_sSup_closedBall_abs_supportFun_sub,
      ConvexBody.dist_eq_sSup_closedBall_abs_supportFun_sub]
    have himg : ((fun f : StrongDual ℝ (Eucl n) ↦
          |((1 - t) • A + t • C).supportFun f - ((1 - t) • B + t • C).supportFun f|) ''
          Metric.closedBall 0 1) =
        ((1 - t) • ·) '' ((fun f : StrongDual ℝ (Eucl n) ↦
          |A.supportFun f - B.supportFun f|) '' Metric.closedBall 0 1) := by
      ext r
      simp only [mem_image, smul_eq_mul, ConvexBody.supportFun_add,
        ConvexBody.supportFun_smul_eq_mul_of_nonneg h1t,
        ConvexBody.supportFun_smul_eq_mul_of_nonneg ht0]
      constructor
      · rintro ⟨f, hf, rfl⟩
        refine ⟨|A.supportFun f - B.supportFun f|, ⟨f, hf, rfl⟩, ?_⟩
        rw [show (1 - t) * A.supportFun f + t * C.supportFun f -
            ((1 - t) * B.supportFun f + t * C.supportFun f) =
            (1 - t) * (A.supportFun f - B.supportFun f) by ring,
          abs_mul, abs_of_nonneg h1t]
      · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
        refine ⟨f, hf, ?_⟩
        rw [show (1 - t) * A.supportFun f + t * C.supportFun f -
            ((1 - t) * B.supportFun f + t * C.supportFun f) =
            (1 - t) * (A.supportFun f - B.supportFun f) by ring,
          abs_mul, abs_of_nonneg h1t]
    rw [himg]
    change sSup ((1 - t) • ((fun f : StrongDual ℝ (Eucl n) ↦
          |A.supportFun f - B.supportFun f|) '' Metric.closedBall 0 1)) =
        (1 - t) * sSup ((fun f : StrongDual ℝ (Eucl n) ↦
          |A.supportFun f - B.supportFun f|) '' Metric.closedBall 0 1)
    rw [Real.sSup_smul_of_nonneg h1t, smul_eq_mul]

/-- Distance from $K_0$ to $(1 - \lambda)K_0 + \lambda K_1$ is $\lambda \delta(K_0, K_1)$. -/
theorem dist_convexComb_left {n : ℕ} (K₀ K₁ : ConvexBody (Eucl n)) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    dist K₀ ((1 - t) • K₀ + t • K₁) = t * dist K₀ K₁ := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hK₀ : K₀ = (1 - t) • K₀ + t • K₀ := by
    rw [ConvexBody.eq_iff_supportFun_eq]
    ext f
    simp only [ConvexBody.supportFun_add, ConvexBody.supportFun_smul_eq_mul_of_nonneg h1t,
      ConvexBody.supportFun_smul_eq_mul_of_nonneg ht0]
    ring
  calc dist K₀ ((1 - t) • K₀ + t • K₁)
    _ = dist ((1 - t) • K₀ + t • K₀) ((1 - t) • K₀ + t • K₁) := by rw [← hK₀]
    _ = dist (t • K₀ + (1 - t) • K₀) (t • K₁ + (1 - t) • K₀) := by
        rw [add_comm _ (t • K₀), add_comm _ (t • K₁)]
    _ = dist ((1 - (1 - t)) • K₀ + (1 - t) • K₀) ((1 - (1 - t)) • K₁ + (1 - t) • K₀) := by
        simp [sub_sub_cancel]
    _ = (1 - (1 - t)) * dist K₀ K₁ := dist_convexComb_right_const K₀ K₁ K₀ h1t (by linarith)
    _ = t * dist K₀ K₁ := by ring

/-- Distance from $(1 - \lambda)K_0 + \lambda K_1$ to $K_1$ is $(1 - \lambda) \delta(K_0, K_1)$. -/
theorem dist_convexComb_right {n : ℕ} (K₀ K₁ : ConvexBody (Eucl n)) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    dist ((1 - t) • K₀ + t • K₁) K₁ = (1 - t) * dist K₀ K₁ := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hK₁ : K₁ = (1 - t) • K₁ + t • K₁ := by
    rw [ConvexBody.eq_iff_supportFun_eq]
    ext f
    simp only [ConvexBody.supportFun_add, ConvexBody.supportFun_smul_eq_mul_of_nonneg h1t,
      ConvexBody.supportFun_smul_eq_mul_of_nonneg ht0]
    ring
  calc dist ((1 - t) • K₀ + t • K₁) K₁
    _ = dist ((1 - t) • K₀ + t • K₁) ((1 - t) • K₁ + t • K₁) := by rw [← hK₁]
    _ = (1 - t) * dist K₀ K₁ := dist_convexComb_right_const K₀ K₁ K₁ ht0 ht1

/-- The Minkowski segment $\lambda \mapsto (1 - \lambda)K_0 + \lambda K_1$ is a metric geodesic. -/
theorem dist_convexComb_geodesic {n : ℕ} (K₀ K₁ : ConvexBody (Eucl n)) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    dist K₀ ((1 - t) • K₀ + t • K₁) + dist ((1 - t) • K₀ + t • K₁) K₁ = dist K₀ K₁ := by
  rw [dist_convexComb_left K₀ K₁ ht0 ht1, dist_convexComb_right K₀ K₁ ht0 ht1]
  ring

/-- Distance from $K_0$ to the Minkowski midpoint $\frac{1}{2}(K_0 + K_1)$ is
$\frac{1}{2}\delta(K_0, K_1)$. -/
theorem dist_avg_left {n : ℕ} (K₀ K₁ : BallBody n) :
    dist K₀ (BallBody.avg K₀ K₁) = (1 / 2 : ℝ) * dist K₀ K₁ := by
  change dist K₀.1 (BallBody.avg K₀ K₁).1 = (1 / 2 : ℝ) * dist K₀.1 K₁.1
  rw [BallBody.coe_avg]
  have h := dist_convexComb_left (t := 1 / 2) K₀.1 K₁.1 (by norm_num) (by norm_num)
  norm_num at h
  exact h

/-- Distance from $K_1$ to the Minkowski midpoint $\frac{1}{2}(K_0 + K_1)$ is
$\frac{1}{2}\delta(K_0, K_1)$. -/
theorem dist_avg_right {n : ℕ} (K₀ K₁ : BallBody n) :
    dist K₁ (BallBody.avg K₀ K₁) = (1 / 2 : ℝ) * dist K₀ K₁ := by
  rw [dist_comm]
  change dist (BallBody.avg K₀ K₁).1 K₁.1 = (1 / 2 : ℝ) * dist K₀.1 K₁.1
  rw [BallBody.coe_avg]
  have h := dist_convexComb_right (t := 1 / 2) K₀.1 K₁.1 (by norm_num) (by norm_num)
  norm_num at h
  exact h

/-! ### Lenses and $\mathcal{S}_n$-cuteness -/

/-- A convex body $L \in \mathcal{K}^n$ is a *lens* if it is the intersection of two closed
Euclidean unit balls. -/
def IsLens {n : ℕ} (L : ConvexBody (Eucl n)) : Prop :=
  ∃ c₁ c₂ : Eucl n, (L : Set (Eucl n)) = Metric.closedBall c₁ 1 ∩ Metric.closedBall c₂ 1

/-- Definitional unfolding of `IsLens`. -/
theorem isLens_def {n : ℕ} (L : ConvexBody (Eucl n)) :
    IsLens L = ∃ c₁ c₂ : Eucl n,
      (L : Set (Eucl n)) = Metric.closedBall c₁ 1 ∩ Metric.closedBall c₂ 1 := (rfl)

@[simp, grind =]
theorem isLens_iff {n : ℕ} {L : ConvexBody (Eucl n)} :
    IsLens L ↔ ∃ c₁ c₂ : Eucl n,
      (L : Set (Eucl n)) = Metric.closedBall c₁ 1 ∩ Metric.closedBall c₂ 1 := Iff.rfl

/-- Every lens is a ball-body in $\mathcal{S}_n$. -/
theorem IsLens.isBallBody {n : ℕ} {L : ConvexBody (Eucl n)} (hL : IsLens L) :
    IsBallBody L := by
  obtain ⟨c₁, c₂, hL_eq⟩ := hL
  refine ⟨{c₁, c₂}, insert_nonempty c₁ {c₂}, ?_⟩
  ext x
  simp [hL_eq]

/-- A lens $L$ is *proper* if it is neither a singleton point nor a closed Euclidean unit ball. -/
def IsProperLens {n : ℕ} (L : ConvexBody (Eucl n)) : Prop :=
  IsLens L ∧ (∀ x : Eucl n, (L : Set (Eucl n)) ≠ {x}) ∧
    (∀ x : Eucl n, (L : Set (Eucl n)) ≠ Metric.closedBall x 1)

/-- Definitional unfolding of `IsProperLens`. -/
theorem isProperLens_def {n : ℕ} (L : ConvexBody (Eucl n)) :
    IsProperLens L = (IsLens L ∧ (∀ x : Eucl n, (L : Set (Eucl n)) ≠ {x}) ∧
      (∀ x : Eucl n, (L : Set (Eucl n)) ≠ Metric.closedBall x 1)) := (rfl)

@[simp, grind =]
theorem isProperLens_iff {n : ℕ} {L : ConvexBody (Eucl n)} :
    IsProperLens L ↔ IsLens L ∧ (∀ x : Eucl n, (L : Set (Eucl n)) ≠ {x}) ∧
      (∀ x : Eucl n, (L : Set (Eucl n)) ≠ Metric.closedBall x 1) := Iff.rfl

/-- A pair $(K_0, K_1) \in \mathcal{S}_n \times \mathcal{S}_n$ is $\mathcal{S}_n$-cute if
$M = \frac{1}{2}(K_0 + K_1)$ is the unique body in $\mathcal{S}_n$ satisfying
$\delta(K_0, M) = \frac{1}{2}\delta(K_0, K_1)$ and
$\delta(K_1, M) = \frac{1}{2}\delta(K_0, K_1)$. -/
def IsSnCute {n : ℕ} (K₀ K₁ : BallBody n) : Prop :=
  ∀ M : BallBody n,
    dist K₀ M = (1 / 2 : ℝ) * dist K₀ K₁ →
    dist K₁ M = (1 / 2 : ℝ) * dist K₀ K₁ →
    M = BallBody.avg K₀ K₁

/-- Definitional unfolding of `IsSnCute`. -/
theorem isSnCute_def {n : ℕ} (K₀ K₁ : BallBody n) :
    IsSnCute K₀ K₁ = ∀ M : BallBody n,
      dist K₀ M = (1 / 2 : ℝ) * dist K₀ K₁ →
      dist K₁ M = (1 / 2 : ℝ) * dist K₀ K₁ →
      M = BallBody.avg K₀ K₁ := (rfl)

@[simp, grind =]
theorem isSnCute_iff {n : ℕ} {K₀ K₁ : BallBody n} :
    IsSnCute K₀ K₁ ↔ ∀ M : BallBody n,
      dist K₀ M = (1 / 2 : ℝ) * dist K₀ K₁ →
      dist K₁ M = (1 / 2 : ℝ) * dist K₀ K₁ →
      M = BallBody.avg K₀ K₁ := Iff.rfl

/-- A pair $(K_0, K_1) \in \mathcal{K}^n \times \mathcal{K}^n$ is $\mathcal{K}^n$-cute if
$\frac{1}{2}(K_0 + K_1)$ is the unique midpoint in $\mathcal{K}^n$ with respect to the Hausdorff
distance. -/
def IsKnCute {n : ℕ} (K₀ K₁ : ConvexBody (Eucl n)) : Prop :=
  ∀ M : ConvexBody (Eucl n),
    dist K₀ M = (1 / 2 : ℝ) * dist K₀ K₁ →
    dist K₁ M = (1 / 2 : ℝ) * dist K₀ K₁ →
    M = (1 / 2 : ℝ) • K₀ + (1 / 2 : ℝ) • K₁

/-- Definitional unfolding of `IsKnCute`. -/
theorem isKnCute_def {n : ℕ} (K₀ K₁ : ConvexBody (Eucl n)) :
    IsKnCute K₀ K₁ = ∀ M : ConvexBody (Eucl n),
      dist K₀ M = (1 / 2 : ℝ) * dist K₀ K₁ →
      dist K₁ M = (1 / 2 : ℝ) * dist K₀ K₁ →
      M = (1 / 2 : ℝ) • K₀ + (1 / 2 : ℝ) • K₁ := (rfl)

@[simp, grind =]
theorem isKnCute_iff {n : ℕ} {K₀ K₁ : ConvexBody (Eucl n)} :
    IsKnCute K₀ K₁ ↔ ∀ M : ConvexBody (Eucl n),
      dist K₀ M = (1 / 2 : ℝ) * dist K₀ K₁ →
      dist K₁ M = (1 / 2 : ℝ) * dist K₀ K₁ →
      M = (1 / 2 : ℝ) • K₀ + (1 / 2 : ℝ) • K₁ := Iff.rfl

end Papers.arxiv_2503_02599
