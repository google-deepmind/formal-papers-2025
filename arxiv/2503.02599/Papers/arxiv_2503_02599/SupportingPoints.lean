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

public import PaperLib.Geometry.Convex.SmoothBody
public import Papers.arxiv_2503_02599.Defs

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Supporting Points, Cuteness Invariance, and Geodesic Pairs

Formalizes Fact 2 (`fact:unique`), Lemma 4 (`lem:cuteness-and-isometry`), Lemma 5 (`lem:geod1`),
and Remark 6 of Artstein-Avidan, Chor, and Florentin, *Isometries of the class of ball-bodies*
(`arXiv:2503.02599`), together with translation/negation operations on `BallBody n`, lenses
centered at opposite points `symmLens x`, and supporting-point API (`supportPt`) used throughout
the characterization of $\mathcal{S}_n$-cute pairs.

## Main declarations

- `Papers.«arxiv-2503.02599».BallBody.translate`: translation $K + x$ on `BallBody n`.
- `Papers.«arxiv-2503.02599».BallBody.neg`: central reflection $-K$ on `BallBody n`.
- `Papers.«arxiv-2503.02599».symmLens`: the origin-symmetric lens
  $(x + B_2^n) \cap (-x + B_2^n)$ for $\|x\| \le 1$.
- Outer unit normals use `ConvexBody.IsOuterNormal` (`PaperLib.Geometry.Convex.SmoothBody`).
- `Papers.«arxiv-2503.02599».existsUnique_frontier_normal`: Fact 2 (`fact:unique`), uniqueness of
  the boundary point of $K \in \mathcal{S}_n$ with unit normal $u \in \partial B_2^n$.
- `Papers.«arxiv-2503.02599».BallBody.supportPt`: the unique boundary point $x_K(u)$ with normal
  $u$.
- `Papers.«arxiv-2503.02599».IsSnCute.map_isometryEquiv`,
  `Papers.«arxiv-2503.02599».IsSnCute.map_avg`: Lemma 4 (`lem:cuteness-and-isometry`).
- `Papers.«arxiv-2503.02599».isSnCute_singleton`,
  `Papers.«arxiv-2503.02599».isSnCute_translatedUnitBall`: Lemma 5 (`lem:geod1`).
- `Papers.«arxiv-2503.02599».isKnCute_singleton`,
  `Papers.«arxiv-2503.02599».not_isKnCute_closedBall`: Remark 6 (`2 ≤ n` for unit balls).

## Source correspondence

- `main.tex` (`arXiv:2503.02599`):
  - Fact 2 (`\label{fact:unique}`, lines 184–186): `existsUnique_frontier_normal`,
    `BallBody.supportPt`
  - Midpoint non-uniqueness example (lines 201–203): `not_isKnCute_closedBall`
  - Lemma 4 (`\label{lem:cuteness-and-isometry}`, lines 212–217):
    `IsSnCute.map_isometryEquiv`, `IsSnCute.map_avg`
  - Lemma 5 (`\label{lem:geod1}`, lines 223–225): `isSnCute_singleton`,
    `isSnCute_translatedUnitBall`
  - Remark 6 (lines 227–229): `isKnCute_singleton`, `not_isKnCute_closedBall`
-/

public section

open Metric Set Topology
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2503_02599

/-! ### Sphere boundary of the unit ball and translation/negation on `BallBody n` -/

/-- For $n \ge 1$, the topological boundary $\partial B_2^n$ of the closed unit ball is the unit
sphere $\{u \in \mathbb{R}^n \mid \|u\| = 1\}$. -/
theorem frontier_unitBall_eq_sphere {n : ℕ} (hn : 1 ≤ n) :
    frontier ((unitBall n : ConvexBody (Eucl n)) : Set (Eucl n)) =
      Metric.sphere (0 : Eucl n) 1 := by
  have : Nontrivial (Eucl n) := by
    refine ⟨0, EuclideanSpace.single ⟨0, hn⟩ 1, fun h ↦ ?_⟩
    have h1 : ‖(0 : Eucl n)‖ = ‖EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)‖ :=
      congr_arg norm h
    simp at h1
  rw [coe_unitBall]
  exact frontier_closedBall (0 : Eucl n) one_ne_zero

/-- The topological boundary $\partial B_2^n$ of the closed unit ball equals the unit sphere
`Metric.sphere 0 1` in every dimension $n \ge 0$ (both are empty when $n = 0$). -/
theorem frontier_unitBall {n : ℕ} :
    frontier ((unitBall n : ConvexBody (Eucl n)) : Set (Eucl n)) =
      Metric.sphere (0 : Eucl n) 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext x
    have hx0 : x = 0 := Subsingleton.elim x 0
    subst hx0
    have huniv : (Metric.closedBall (0 : Eucl 0) 1 : Set (Eucl 0)) = univ :=
      eq_univ_of_forall fun y ↦ by rw [Subsingleton.elim y 0]; simp
    simp [coe_unitBall, huniv]
  · exact frontier_unitBall_eq_sphere hn

/-- Membership in $\partial B_2^n$ is equivalent to $\|u\| = 1$. -/
theorem mem_frontier_unitBall_iff {n : ℕ} {u : Eucl n} :
    u ∈ frontier ((unitBall n : ConvexBody (Eucl n)) : Set (Eucl n)) ↔ ‖u‖ = 1 := by
  rw [frontier_unitBall, Metric.mem_sphere, dist_zero_right]

namespace BallBody

/-- Translation $K + x$ of a ball-body $K \in \mathcal{S}_n$ by a vector $x \in \mathbb{R}^n$. -/
noncomputable def translate {n : ℕ} (K : BallBody n) (x : Eucl n) : BallBody n :=
  rigidMotionImage (AffineIsometryEquiv.vaddConst ℝ x) K

/-- Definitional unfolding of `BallBody.translate`. -/
theorem translate_def {n : ℕ} (K : BallBody n) (x : Eucl n) :
    K.translate x = rigidMotionImage (AffineIsometryEquiv.vaddConst ℝ x) K := (rfl)

/-- Underlying convex body of `K.translate x` is `ConvexBody.singleton x + K.1`. -/
@[simp, grind =]
theorem coe_translate_body {n : ℕ} (K : BallBody n) (x : Eucl n) :
    (K.translate x).1 = ConvexBody.singleton x + K.1 := by
  ext y
  change y ∈ ((K.translate x).1 : Set (Eucl n)) ↔
    y ∈ ((ConvexBody.singleton x + K.1 : ConvexBody (Eucl n)) : Set (Eucl n))
  simp only [translate_def, coe_rigidMotionImage, AffineIsometryEquiv.coe_vaddConst,
    vadd_eq_add, ConvexBody.coe_add, ConvexBody.coe_singleton, Set.singleton_add, mem_image]
  congr! 2 with z
  rw [add_comm]

/-- Underlying set of `K.translate x` is `(· + x) '' K`. -/
theorem coe_translate {n : ℕ} (K : BallBody n) (x : Eucl n) :
    ((K.translate x).1 : Set (Eucl n)) = (· + x) '' (K.1 : Set (Eucl n)) := by
  ext y
  simp only [translate_def, coe_rigidMotionImage, AffineIsometryEquiv.coe_vaddConst,
    vadd_eq_add, mem_image]

/-- Membership in `K.translate x`. -/
theorem mem_translate {n : ℕ} {K : BallBody n} {x y : Eucl n} :
    y ∈ (K.translate x).1 ↔ y - x ∈ K.1 := by
  change y ∈ ((K.translate x).1 : Set (Eucl n)) ↔ y - x ∈ (K.1 : Set (Eucl n))
  rw [coe_translate]
  exact ⟨by rintro ⟨z, hz, rfl⟩; simpa using hz, fun h ↦ ⟨y - x, h, sub_add_cancel y x⟩⟩

/-- Translating by `0` is the identity. -/
@[simp]
theorem translate_zero {n : ℕ} (K : BallBody n) :
    K.translate 0 = K := by
  ext y
  change y ∈ (K.translate 0).1 ↔ y ∈ K.1
  rw [mem_translate, sub_zero]

/-- Iterated translation adds translation vectors. -/
@[simp]
theorem translate_translate {n : ℕ} (K : BallBody n) (x y : Eucl n) :
    (K.translate x).translate y = K.translate (x + y) := by
  ext z
  change z ∈ ((K.translate x).translate y).1 ↔ z ∈ (K.translate (x + y)).1
  rw [mem_translate, mem_translate, mem_translate, sub_sub, add_comm]

/-- Support function of a translated ball-body:
$h_{K + x}(u) = h_K(u) + \langle x, u \rangle$. -/
theorem innerSupportFun_translate {n : ℕ} (K : BallBody n) (x u : Eucl n) :
    (K.translate x).1.innerSupportFun u = K.1.innerSupportFun u + inner ℝ x u := by
  rw [coe_translate_body, ConvexBody.innerSupportFun_eq_supportFun_toDual,
    ConvexBody.supportFun_add, ← K.1.innerSupportFun_eq_supportFun_toDual]
  have hsing : (ConvexBody.singleton x).supportFun (InnerProductSpace.toDual ℝ (Eucl n) u) =
      inner ℝ x u := by
    rw [ConvexBody.supportFun_def, ConvexBody.coe_singleton, image_singleton, csSup_singleton,
      InnerProductSpace.toDual_apply_apply, real_inner_comm]
  rw [hsing, add_comm]

/-- $c$-dual of a translate: $(K + x)^c = K^c + x$. -/
@[simp]
theorem cDual_translate {n : ℕ} (K : BallBody n) (x : Eucl n) :
    (K.translate x).cDual = K.cDual.translate x := by
  rw [translate_def, translate_def, cDual_rigidMotionImage]

/-- Translating `singleton y` by `x` gives `singleton (y + x)`. -/
@[simp]
theorem singleton_translate {n : ℕ} (y x : Eucl n) :
    (singleton y).translate x = singleton (y + x) := by
  ext z
  change z ∈ ((singleton y).translate x).1 ↔ z ∈ (singleton (y + x)).1
  rw [mem_translate, val_singleton, val_singleton, ConvexBody.mem_singleton,
    ConvexBody.mem_singleton, sub_eq_iff_eq_add]

/-- Translating `translatedUnitBall y` by `x` gives `translatedUnitBall (y + x)`. -/
@[simp]
theorem translatedUnitBall_translate {n : ℕ} (y x : Eucl n) :
    (translatedUnitBall y).translate x = translatedUnitBall (y + x) := by
  rw [← cDual_singleton, ← cDual_singleton, ← cDual_translate, singleton_translate]

/-- Average of opposite translates `K + z` and `K - z` is `K`. -/
@[simp]
theorem avg_translate_sub {n : ℕ} (K : BallBody n) (z : Eucl n) :
    avg (K.translate z) (K.translate (-z)) = K := by
  apply Subtype.ext
  rw [ConvexBody.eq_iff_supportFun_eq]
  ext f
  let u : Eucl n := (InnerProductSpace.toDual ℝ (Eucl n)).symm f
  have hf : f = InnerProductSpace.toDual ℝ (Eucl n) u := by simp [u]
  rw [hf, ← ConvexBody.innerSupportFun_eq_supportFun_toDual,
    ← ConvexBody.innerSupportFun_eq_supportFun_toDual, coe_avg,
    ConvexBody.innerSupportFun_eq_supportFun_toDual, ConvexBody.supportFun_add,
    ConvexBody.supportFun_smul_eq_mul_of_nonneg (by norm_num),
    ConvexBody.supportFun_smul_eq_mul_of_nonneg (by norm_num),
    ← (K.translate z).1.innerSupportFun_eq_supportFun_toDual,
    ← (K.translate (-z)).1.innerSupportFun_eq_supportFun_toDual,
    innerSupportFun_translate, innerSupportFun_translate, inner_neg_left]
  ring

/-- Distance between `K + x` and `K + y` equals `dist x y`. -/
@[simp]
theorem dist_translate_self {n : ℕ} (K : BallBody n) (x y : Eucl n) :
    dist (K.translate x) (K.translate y) = dist x y := by
  change dist (K.translate x).1 (K.translate y).1 = dist x y
  rw [coe_translate_body, coe_translate_body, ConvexBody.dist_eq_sSup_closedBall_abs_supportFun_sub]
  have himg : ((fun f : StrongDual ℝ (Eucl n) ↦
        |(ConvexBody.singleton x + K.1).supportFun f -
          (ConvexBody.singleton y + K.1).supportFun f|) '' Metric.closedBall 0 1) =
      ((fun f : StrongDual ℝ (Eucl n) ↦
        |(ConvexBody.singleton x).supportFun f -
          (ConvexBody.singleton y).supportFun f|) '' Metric.closedBall 0 1) := by
    ext r
    simp only [mem_image, ConvexBody.supportFun_add]
    congr! 3 with f
    ring_nf
  rw [himg, ← ConvexBody.dist_eq_sSup_closedBall_abs_supportFun_sub,
    ConvexBody.isometry_singleton.dist_eq]

/-- Central reflection $-K$ of a ball-body $K \in \mathcal{S}_n$. -/
noncomputable def neg {n : ℕ} (K : BallBody n) : BallBody n :=
  rigidMotionImage (LinearIsometryEquiv.neg ℝ (E := Eucl n)).toAffineIsometryEquiv K

/-- Underlying set of `K.neg` is `-(K : Set (Eucl n))`. -/
@[simp, grind =]
theorem coe_neg {n : ℕ} (K : BallBody n) :
    ((K.neg).1 : Set (Eucl n)) = -(K.1 : Set (Eucl n)) := by
  ext x
  simp [neg]

/-- Support function of `K.neg` at `u` is `K.1.innerSupportFun (-u)`. -/
@[simp]
theorem innerSupportFun_neg {n : ℕ} (K : BallBody n) (u : Eucl n) :
    (K.neg).1.innerSupportFun u = K.1.innerSupportFun (-u) := by
  rw [ConvexBody.innerSupportFun_def, ConvexBody.innerSupportFun_def, coe_neg]
  congr 1
  ext r
  simp only [mem_image, mem_neg]
  refine ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨-x, hx, by simp⟩,
    by rintro ⟨x, hx, rfl⟩; exact ⟨-x, by simpa using hx, by simp⟩⟩

end BallBody

/-! ### Origin-symmetric lenses -/

/-- The origin-symmetric lens $L(x) = (x + B_2^n) \cap (-x + B_2^n)$ for $\|x\| \le 1$, bundled as
a `BallBody n`. -/
noncomputable def symmLens {n : ℕ} (x : Eucl n) (hx : ‖x‖ ≤ 1) : BallBody n where
  val :=
    { carrier := Metric.closedBall x 1 ∩ Metric.closedBall (-x) 1
      convex' := (convex_closedBall x 1).inter (convex_closedBall (-x) 1)
      isCompact' := (isCompact_closedBall x 1).inter_right Metric.isClosed_closedBall
      nonempty' := ⟨0, by simp [hx]⟩ }
  property := IsLens.isBallBody (isLens_iff.mpr ⟨x, -x, rfl⟩)

/-- Underlying set of `symmLens x hx`. -/
@[simp, grind =]
theorem coe_symmLens {n : ℕ} (x : Eucl n) (hx : ‖x‖ ≤ 1) :
    ((symmLens x hx).1 : Set (Eucl n)) = Metric.closedBall x 1 ∩ Metric.closedBall (-x) 1 := (rfl)

/-- Every `symmLens x hx` is a lens. -/
theorem isLens_symmLens {n : ℕ} (x : Eucl n) (hx : ‖x‖ ≤ 1) :
    IsLens (symmLens x hx).1 :=
  isLens_iff.mpr ⟨x, -x, rfl⟩

/-- `symmLens 0` is the unit ball $B_2^n$. -/
@[simp]
theorem symmLens_zero {n : ℕ} :
    symmLens (0 : Eucl n) (by simp) = BallBody.translatedUnitBall 0 := by
  ext y
  simp

/-- When $\|x\| = 1$, `symmLens x` is the singleton $\{0\}$. -/
theorem symmLens_of_norm_eq_one {n : ℕ} {x : Eucl n} (hx : ‖x‖ = 1) :
    symmLens x hx.le = BallBody.singleton 0 := by
  ext y
  simp only [coe_symmLens, BallBody.coe_singleton, mem_inter_iff, Metric.mem_closedBall,
    mem_singleton_iff, dist_eq_norm]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun hy ↦ by subst hy; simp [hx]⟩
  have hsq1 : ‖y - x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (y - x)]
  have hsq2 : ‖y + x‖ ^ 2 ≤ 1 := by
    have : y - (-x) = y + x := sub_neg_eq_add y x
    rw [← this]
    nlinarith [norm_nonneg (y - (-x))]
  have hsum : ‖y - x‖ ^ 2 + ‖y + x‖ ^ 2 = 2 * ‖y‖ ^ 2 + 2 * ‖x‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_add_sq_real]; ring
  rw [hx, one_pow] at hsum
  have hy0 : ‖y‖ ^ 2 ≤ 0 := by linarith
  exact norm_le_zero_iff.mp (by nlinarith [norm_nonneg y])

/-- Every lens $M \in \mathcal{S}_n$ can be written as a translate `(symmLens z hz).translate c`
with $\|z\| \le 1$. -/
theorem IsLens.exists_eq_translate_symmLens {n : ℕ} {M : BallBody n} (hM : IsLens M.1) :
    ∃ (z c : Eucl n) (hz : ‖z‖ ≤ 1), M = (symmLens z hz).translate c := by
  obtain ⟨c₁, c₂, hM_eq⟩ := isLens_iff.mp hM
  set c : Eucl n := (1 / 2 : ℝ) • (c₁ + c₂)
  set z : Eucl n := (1 / 2 : ℝ) • (c₁ - c₂)
  obtain ⟨p, hp⟩ := M.1.nonempty
  have hp_mem : p ∈ Metric.closedBall c₁ 1 ∩ Metric.closedBall c₂ 1 := hM_eq ▸ hp
  have hz : ‖z‖ ≤ 1 := by
    have hd : dist c₁ c₂ ≤ 2 := by
      calc dist c₁ c₂ ≤ dist c₁ p + dist p c₂ := dist_triangle _ _ _
        _ = dist p c₁ + dist p c₂ := by rw [dist_comm c₁ p]
        _ ≤ 1 + 1 := add_le_add hp_mem.1 hp_mem.2
        _ = 2 := by norm_num
    rw [dist_eq_norm] at hd
    calc ‖z‖ = (1 / 2 : ℝ) * ‖c₁ - c₂‖ := by rw [norm_smul]; norm_num
      _ ≤ 1 := by linarith
  refine ⟨z, c, hz, ?_⟩
  ext y
  rw [hM_eq]
  change y ∈ Metric.closedBall c₁ 1 ∩ Metric.closedBall c₂ 1 ↔ y ∈ ((symmLens z hz).translate c).1
  rw [BallBody.mem_translate]
  change y ∈ Metric.closedBall c₁ 1 ∩ Metric.closedBall c₂ 1 ↔
    y - c ∈ ((symmLens z hz).1 : Set (Eucl n))
  rw [coe_symmLens]
  simp only [mem_inter_iff, Metric.mem_closedBall, dist_eq_norm]
  have h1 : y - c - z = y - c₁ := by simp only [c, z]; module
  have h2 : y - c - (-z) = y - c₂ := by simp only [c, z]; module
  rw [h1, h2]

/-! ### Fact 2: Unique boundary point with a given normal -/

/-- Any point $x \in K$ attaining the support function $h_K(u)$ in a nonzero direction $u$ lies on
the boundary $\partial K$. -/
private lemma mem_frontier_of_inner_eq_innerSupportFun {n : ℕ} {K : ConvexBody (Eucl n)}
    {x u : Eucl n} (hu : u ≠ 0) (hx : x ∈ K) (hmax : inner ℝ x u = K.innerSupportFun u) :
    x ∈ frontier (K : Set (Eucl n)) := by
  refine ⟨subset_closure hx, fun hx_int ↦ ?_⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior x hx_int
  have hunorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
  set y : Eucl n := x + (r / (2 * ‖u‖)) • u
  have hy_mem : y ∈ K := by
    refine interior_subset (hr_sub ?_)
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    have hcalc : r / (2 * ‖u‖) * ‖u‖ = r / 2 := by field_simp [hunorm.ne']
    rw [hcalc]
    linarith
  have hle := K.inner_le_innerSupportFun u hy_mem
  have hy_inner : inner ℝ y u = inner ℝ x u + (r / (2 * ‖u‖)) * ‖u‖ ^ 2 := by
    simp only [y, inner_add_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq]
  rw [← hmax, hy_inner] at hle
  have hpos : 0 < (r / (2 * ‖u‖)) * ‖u‖ ^ 2 := by positivity
  linarith

/-- A point $x \in K$ maximizing $\langle \cdot, u \rangle$ for a unit vector $u$ has $u$ as an
outer unit normal in the sense of `ConvexBody.IsOuterNormal`. -/
private lemma isOuterNormal_of_inner_eq_innerSupportFun {n : ℕ} {K : ConvexBody (Eucl n)}
    {x u : Eucl n} (hu : ‖u‖ = 1) (hx : x ∈ K) (hmax : inner ℝ x u = K.innerSupportFun u) :
    K.IsOuterNormal x u := by
  have hu_ne : u ≠ 0 := by intro h; simp [h] at hu
  rw [ConvexBody.isOuterNormal_iff]
  refine ⟨mem_frontier_of_inner_eq_innerSupportFun hu_ne hx hmax, hu, fun y hy ↦ ?_⟩
  simpa only [real_inner_comm, hmax] using K.inner_le_innerSupportFun u hy

/-- An outer unit normal `K.IsOuterNormal x u` attains the inner support function at $x$. -/
private lemma inner_eq_innerSupportFun_of_isOuterNormal {n : ℕ} {K : ConvexBody (Eucl n)}
    {x u : Eucl n} (h : K.IsOuterNormal x u) :
    inner ℝ x u = K.innerSupportFun u := by
  refine le_antisymm (K.inner_le_innerSupportFun u h.mem)
    (K.innerSupportFun_le_iff.mpr fun y hy ↦ ?_)
  simpa only [real_inner_comm] using h.inner_le hy

/-- If $x$ lies in a closed unit ball $\overline{B}(c, 1)$ and satisfies
$1 \le \langle x - c, u \rangle$ for a unit vector $u$, then $x = c + u$. -/
private lemma eq_add_unit_of_mem_closedBall_of_inner {n : ℕ} {c x u : Eucl n}
    (hu : ‖u‖ = 1) (hx : dist x c ≤ 1) (hinner : 1 ≤ inner ℝ (x - c) u) :
    x = c + u := by
  have hxc : ‖x - c‖ ≤ 1 := by rwa [dist_eq_norm] at hx
  have hsq : ‖(x - c) - u‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, hu, one_pow]
    nlinarith [norm_nonneg (x - c)]
  have h0 : (x - c) - u = 0 := norm_le_zero_iff.mp (by nlinarith [norm_nonneg ((x - c) - u)])
  calc x = c + (x - c) := by abel
    _ = c + u := by rw [sub_eq_zero.mp h0]

/-- Uniqueness of the boundary point with outer unit normal $u$ on $K \in \mathcal{S}_n$. -/
theorem eq_of_isOuterNormal_of_ballBody {n : ℕ} (K : BallBody n) {u x₀ x₁ : Eucl n}
    (h₀ : K.1.IsOuterNormal x₀ u) (h₁ : K.1.IsOuterNormal x₁ u) :
    x₀ = x₁ := by
  have hu : ‖u‖ = 1 := h₀.norm_eq_one
  have hmax₀ : inner ℝ x₀ u = K.1.innerSupportFun u :=
    inner_eq_innerSupportFun_of_isOuterNormal h₀
  have hmax₁ : inner ℝ x₁ u = K.1.innerSupportFun u :=
    inner_eq_innerSupportFun_of_isOuterNormal h₁
  have hc_mem : x₀ - u ∈ K.cDual.1 :=
    K.sub_unit_mem_cDual_of_inner_eq_innerSupportFun hu h₀.mem hmax₀
  have hc_set : x₀ - u ∈ cDualSet (K.1 : Set (Eucl n)) := by
    simpa only [BallBody.coe_cDual] using (show x₀ - u ∈ (K.cDual.1 : Set (Eucl n)) from hc_mem)
  have hd₁ : dist x₁ (x₀ - u) ≤ 1 := mem_cDualSet.mp hc_set x₁ h₁.mem
  have hinner₁ : 1 ≤ inner ℝ (x₁ - (x₀ - u)) u := by
    have : x₁ - (x₀ - u) = (x₁ - x₀) + u := by abel
    rw [this, inner_add_left, inner_sub_left, hmax₁, hmax₀, sub_self, zero_add,
      real_inner_self_eq_norm_sq, hu, one_pow]
  have heq := eq_add_unit_of_mem_closedBall_of_inner hu hd₁ hinner₁
  calc x₀ = (x₀ - u) + u := by abel
    _ = x₁ := heq.symm

/-- For every $K \in \mathcal{S}_n$ and every $u \in \partial B_2^n$, there exists a unique point
$x \in \partial K$ such that $u$ is an outer unit normal vector to $K$ at $x$. -/
theorem existsUnique_frontier_normal {n : ℕ} (K : BallBody n) {u : Eucl n}
    (hu : u ∈ frontier ((unitBall n : ConvexBody (Eucl n)) : Set (Eucl n))) :
    ∃! x : Eucl n, K.1.IsOuterNormal x u := by
  rw [frontier_unitBall, Metric.mem_sphere, dist_zero_right] at hu
  obtain ⟨x₀, hx₀, hmax⟩ := K.1.exists_mem_inner_eq_innerSupportFun u
  have hnorm₀ : K.1.IsOuterNormal x₀ u :=
    isOuterNormal_of_inner_eq_innerSupportFun hu hx₀ hmax
  exact ⟨x₀, hnorm₀, fun x₁ hnorm₁ ↦ (eq_of_isOuterNormal_of_ballBody K hnorm₀ hnorm₁).symm⟩

namespace BallBody

/-- The unique supporting point $x_K(u) \in \partial K$ of a ball-body $K \in \mathcal{S}_n$ with
outer unit normal $u$ (for $\|u\| = 1$), returning `0` when $\|u\| \neq 1$. -/
noncomputable def supportPt {n : ℕ} (K : BallBody n) (u : Eucl n) : Eucl n := by
  classical
  exact if hu : ‖u‖ = 1 then
    (existsUnique_frontier_normal K (mem_frontier_unitBall_iff.mpr hu)).choose
  else 0

/-- Definitional unfolding of `BallBody.supportPt`. -/
theorem supportPt_def {n : ℕ} (K : BallBody n) (u : Eucl n) :
    K.supportPt u = by
      classical
      exact if hu : ‖u‖ = 1 then
        (existsUnique_frontier_normal K (mem_frontier_unitBall_iff.mpr hu)).choose
      else 0 := (rfl)

/-- For $\|u\| = 1$, `K.supportPt u` lies on $\partial K$ and has $u$ as an outer unit normal. -/
theorem supportPt_spec {n : ℕ} (K : BallBody n) {u : Eucl n} (hu : ‖u‖ = 1) :
    K.1.IsOuterNormal (K.supportPt u) u := by
  classical
  have hpt : K.supportPt u =
      (existsUnique_frontier_normal K (mem_frontier_unitBall_iff.mpr hu)).choose := by
    simp only [supportPt_def, hu, ↓reduceDIte]
  rw [hpt]
  exact (existsUnique_frontier_normal K (mem_frontier_unitBall_iff.mpr hu)).choose_spec.1

/-- `K.supportPt u ∈ ∂K` for $\|u\| = 1$. -/
theorem supportPt_mem_frontier {n : ℕ} (K : BallBody n) {u : Eucl n} (hu : ‖u‖ = 1) :
    K.supportPt u ∈ frontier (K.1 : Set (Eucl n)) :=
  (K.supportPt_spec hu).mem_frontier

/-- `K.supportPt u ∈ K` for $\|u\| = 1$. -/
theorem supportPt_mem {n : ℕ} (K : BallBody n) {u : Eucl n} (hu : ‖u‖ = 1) :
    K.supportPt u ∈ K.1 :=
  (K.supportPt_spec hu).mem

/-- `inner ℝ (K.supportPt u) u = K.1.innerSupportFun u` for $\|u\| = 1$. -/
@[simp]
theorem inner_supportPt {n : ℕ} (K : BallBody n) {u : Eucl n} (hu : ‖u‖ = 1) :
    inner ℝ (K.supportPt u) u = K.1.innerSupportFun u :=
  inner_eq_innerSupportFun_of_isOuterNormal (K.supportPt_spec hu)

/-- Uniqueness characterization of `K.supportPt u` via `ConvexBody.IsOuterNormal`. -/
theorem eq_supportPt_of_isOuterNormal {n : ℕ} (K : BallBody n) {u x : Eucl n}
    (hx : K.1.IsOuterNormal x u) :
    x = K.supportPt u :=
  eq_of_isOuterNormal_of_ballBody K hx (K.supportPt_spec hx.norm_eq_one)

/-- Uniqueness characterization via `innerSupportFun`: if $x \in K$ and
$\langle x, u \rangle = h_K(u)$ for $\|u\| = 1$, then $x = x_K(u)$. -/
theorem eq_supportPt_of_inner_eq {n : ℕ} (K : BallBody n) {u x : Eucl n}
    (hu : ‖u‖ = 1) (hx : x ∈ K.1) (hmax : inner ℝ x u = K.1.innerSupportFun u) :
    x = K.supportPt u :=
  K.eq_supportPt_of_isOuterNormal (isOuterNormal_of_inner_eq_innerSupportFun hu hx hmax)

/-- Uniqueness characterization via maximizing $\langle \cdot, u \rangle$ over $K$ for
$\|u\| = 1$. -/
theorem eq_supportPt_of_forall_inner_le {n : ℕ} (K : BallBody n) {u x : Eucl n}
    (hu : ‖u‖ = 1) (hx : x ∈ K.1) (hle : ∀ y ∈ K.1, inner ℝ y u ≤ inner ℝ x u) :
    x = K.supportPt u :=
  K.eq_supportPt_of_inner_eq hu hx
    (le_antisymm (K.1.inner_le_innerSupportFun u hx) (K.1.innerSupportFun_le_iff.mpr hle))

/-- Tangent unit ball inclusion: for $\|u\| = 1$, `K.supportPt u - u ∈ K.cDual.1`, i.e.,
$K \subseteq (x_K(u) - u) + B_2^n$. -/
theorem supportPt_sub_mem_cDual {n : ℕ} (K : BallBody n) {u : Eucl n} (hu : ‖u‖ = 1) :
    K.supportPt u - u ∈ K.cDual.1 :=
  K.sub_unit_mem_cDual_of_inner_eq_innerSupportFun hu (K.supportPt_mem hu) (K.inner_supportPt hu)

/-- For $\|u\| = 1$, `K.supportPt u - u` lies on the boundary $\partial K^c$ with outer unit
normal $-u$. -/
theorem supportPt_sub_mem_frontier_cDual {n : ℕ} (K : BallBody n) {u : Eucl n} (hu : ‖u‖ = 1) :
    K.cDual.1.IsOuterNormal (K.supportPt u - u) (-u) := by
  have hneg_u : ‖-u‖ = 1 := by simpa using hu
  have hmem : K.supportPt u - u ∈ K.cDual.1 := K.supportPt_sub_mem_cDual hu
  have hinner : inner ℝ (K.supportPt u - u) (-u) = K.cDual.1.innerSupportFun (-u) := by
    rw [K.innerSupportFun_cDual hneg_u, neg_neg, inner_sub_left, inner_neg_right,
      inner_neg_right, real_inner_self_eq_norm_sq, hu, one_pow, K.inner_supportPt hu]
    ring
  exact isOuterNormal_of_inner_eq_innerSupportFun hneg_u hmem hinner

/-- Supporting point of the Minkowski average:
$x_{\frac{1}{2}(K_0 + K_1)}(u) = \frac{1}{2}(x_{K_0}(u) + x_{K_1}(u))$ for $\|u\| = 1$. -/
@[simp]
theorem supportPt_avg {n : ℕ} (K₀ K₁ : BallBody n) {u : Eucl n} (hu : ‖u‖ = 1) :
    (avg K₀ K₁).supportPt u = (1 / 2 : ℝ) • K₀.supportPt u + (1 / 2 : ℝ) • K₁.supportPt u := by
  symm
  refine (avg K₀ K₁).eq_supportPt_of_inner_eq hu ?_ ?_
  · change (1 / 2 : ℝ) • K₀.supportPt u + (1 / 2 : ℝ) • K₁.supportPt u ∈
      (((avg K₀ K₁).1 : ConvexBody (Eucl n)) : Set (Eucl n))
    rw [coe_avg]
    exact ⟨_, ⟨K₀.supportPt u, K₀.supportPt_mem hu, rfl⟩,
      _, ⟨K₁.supportPt u, K₁.supportPt_mem hu, rfl⟩, rfl⟩
  · rw [coe_avg, ConvexBody.innerSupportFun_eq_supportFun_toDual, ConvexBody.supportFun_add,
      ConvexBody.supportFun_smul_eq_mul_of_nonneg (by norm_num),
      ConvexBody.supportFun_smul_eq_mul_of_nonneg (by norm_num),
      ← K₀.1.innerSupportFun_eq_supportFun_toDual, ← K₁.1.innerSupportFun_eq_supportFun_toDual,
      inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
      K₀.inner_supportPt hu, K₁.inner_supportPt hu]

/-- Supporting point of a translate: $x_{K + z}(u) = x_K(u) + z$ for $\|u\| = 1$. -/
@[simp]
theorem supportPt_translate {n : ℕ} (K : BallBody n) (z : Eucl n) {u : Eucl n} (hu : ‖u‖ = 1) :
    (K.translate z).supportPt u = K.supportPt u + z := by
  symm
  refine (K.translate z).eq_supportPt_of_inner_eq hu ?_ ?_
  · rw [mem_translate, add_sub_cancel_right]
    exact K.supportPt_mem hu
  · rw [innerSupportFun_translate, inner_add_left, K.inner_supportPt hu]

/-- Supporting point of a central reflection: $x_{-K}(u) = -x_K(-u)$ for $\|u\| = 1$. -/
@[simp]
theorem supportPt_neg {n : ℕ} (K : BallBody n) {u : Eucl n} (hu : ‖u‖ = 1) :
    (K.neg).supportPt u = -K.supportPt (-u) := by
  have hneg_u : ‖-u‖ = 1 := by simpa using hu
  symm
  refine (K.neg).eq_supportPt_of_inner_eq hu ?_ ?_
  · change -K.supportPt (-u) ∈ ((K.neg).1 : Set (Eucl n))
    rw [coe_neg, mem_neg, neg_neg]
    exact K.supportPt_mem hneg_u
  · rw [innerSupportFun_neg, inner_neg_left, ← inner_neg_right, K.inner_supportPt hneg_u]

end BallBody

/-! ### Lemma 4: Bijective isometries preserve $\mathcal{S}_n$-cuteness and midpoints -/

/-- If $T : \mathcal{S}_n \simeq_i \mathcal{S}_n$ is a bijective Hausdorff isometry and
$(K_0, K_1)$ is an $\mathcal{S}_n$-cute pair, then $(T K_0, T K_1)$ is also an
$\mathcal{S}_n$-cute pair. -/
theorem IsSnCute.map_isometryEquiv {n : ℕ} {K₀ K₁ : BallBody n} (h : IsSnCute K₀ K₁)
    (T : BallBody n ≃ᵢ BallBody n) :
    IsSnCute (T K₀) (T K₁) := by
  rw [isSnCute_iff] at h ⊢
  intro M h0 h1
  have hpre0 : dist K₀ (T.symm M) = (1 / 2 : ℝ) * dist K₀ K₁ := by
    rw [← T.dist_eq, T.apply_symm_apply, h0, T.dist_eq]
  have hpre1 : dist K₁ (T.symm M) = (1 / 2 : ℝ) * dist K₀ K₁ := by
    rw [← T.dist_eq, T.apply_symm_apply, h1, T.dist_eq]
  have havg0 : dist K₀ (T.symm (BallBody.avg (T K₀) (T K₁))) = (1 / 2 : ℝ) * dist K₀ K₁ := by
    rw [← T.dist_eq, T.apply_symm_apply, dist_avg_left, T.dist_eq]
  have havg1 : dist K₁ (T.symm (BallBody.avg (T K₀) (T K₁))) = (1 / 2 : ℝ) * dist K₀ K₁ := by
    rw [← T.dist_eq, T.apply_symm_apply, dist_avg_right, T.dist_eq]
  have heq : T.symm M = T.symm (BallBody.avg (T K₀) (T K₁)) :=
    (h (T.symm M) hpre0 hpre1).trans (h _ havg0 havg1).symm
  exact T.symm.injective heq

/-- If $T : \mathcal{S}_n \simeq_i \mathcal{S}_n$ is a bijective Hausdorff isometry and
$(K_0, K_1)$ is an $\mathcal{S}_n$-cute pair, then
$T(\frac{1}{2}(K_0 + K_1)) = \frac{1}{2}(T K_0 + T K_1)$. -/
theorem IsSnCute.map_avg {n : ℕ} {K₀ K₁ : BallBody n} (h : IsSnCute K₀ K₁)
    (T : BallBody n ≃ᵢ BallBody n) :
    T (BallBody.avg K₀ K₁) = BallBody.avg (T K₀) (T K₁) := by
  have hcute := isSnCute_iff.mp (h.map_isometryEquiv T)
  refine hcute (T (BallBody.avg K₀ K₁)) ?_ ?_
  · rw [T.dist_eq, dist_avg_left, T.dist_eq]
  · rw [T.dist_eq, dist_avg_right, T.dist_eq]

/-- Unbundled cuteness and midpoint preservation for a map $T : \mathcal{S}_n \to \mathcal{S}_n$
assumed to be a bijective Hausdorff isometry. -/
theorem IsSnCute.map_bijective_isometry {n : ℕ} {K₀ K₁ : BallBody n} (h : IsSnCute K₀ K₁)
    {T : BallBody n → BallBody n} (hBij : Function.Bijective T) (hIso : Isometry T) :
    IsSnCute (T K₀) (T K₁) ∧ T (BallBody.avg K₀ K₁) = BallBody.avg (T K₀) (T K₁) := by
  let e : BallBody n ≃ᵢ BallBody n :=
    { Equiv.ofBijective T hBij with isometry_toFun := hIso }
  exact ⟨h.map_isometryEquiv e, h.map_avg e⟩

/-- $\mathcal{S}_n$-cuteness is invariant under $c$-duality: $(K_0^c, K_1^c)$ is
$\mathcal{S}_n$-cute if and only if $(K_0, K_1)$ is $\mathcal{S}_n$-cute. -/
theorem isSnCute_cDual_iff {n : ℕ} {K₀ K₁ : BallBody n} :
    IsSnCute K₀.cDual K₁.cDual ↔ IsSnCute K₀ K₁ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := h.map_isometryEquiv (BallBody.cDualEquiv n)
    rwa [BallBody.cDualEquiv_apply, BallBody.cDualEquiv_apply,
      BallBody.cDual_cDual, BallBody.cDual_cDual] at h'
  · have h' := h.map_isometryEquiv (BallBody.cDualEquiv n)
    rwa [BallBody.cDualEquiv_apply, BallBody.cDualEquiv_apply] at h'

/-- $\mathcal{S}_n$-cuteness is invariant under rigid motions. -/
theorem isSnCute_rigidMotionImage_iff {n : ℕ} (g : Eucl n ≃ᵃⁱ[ℝ] Eucl n)
    {K₀ K₁ : BallBody n} :
    IsSnCute (BallBody.rigidMotionImage g K₀) (BallBody.rigidMotionImage g K₁) ↔
      IsSnCute K₀ K₁ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := h.map_isometryEquiv (BallBody.rigidMotionEquiv g.symm)
    rw [BallBody.rigidMotionEquiv_apply, BallBody.rigidMotionEquiv_apply,
      ← BallBody.rigidMotionEquiv_symm_apply, ← BallBody.rigidMotionEquiv_apply,
      (BallBody.rigidMotionEquiv g).symm_apply_apply,
      ← BallBody.rigidMotionEquiv_symm_apply, ← BallBody.rigidMotionEquiv_apply,
      (BallBody.rigidMotionEquiv g).symm_apply_apply] at h'
    exact h'
  · have h' := h.map_isometryEquiv (BallBody.rigidMotionEquiv g)
    rwa [BallBody.rigidMotionEquiv_apply, BallBody.rigidMotionEquiv_apply] at h'

/-! ### Lemma 5 and Remark 6: Singletons and unit balls -/

/-- Inclusion characterization of Hausdorff distance from a singleton `{x}`: for any convex body
$K$ and $r \ge 0$, if $\delta(\{x\}, K) \le r$, then $K \subseteq \overline{B}(x, r)$. -/
theorem subset_closedBall_of_dist_singleton_le {n : ℕ} {x : Eucl n} {K : ConvexBody (Eucl n)}
    {r : ℝ} (hd : dist (ConvexBody.singleton x) K ≤ r) :
    (K : Set (Eucl n)) ⊆ Metric.closedBall x r := by
  intro z hz
  rw [Metric.mem_closedBall]
  have hfin : Metric.hausdorffEDist (K : Set (Eucl n))
      ((ConvexBody.singleton x : ConvexBody (Eucl n)) : Set (Eucl n)) ≠ ⊤ :=
    ConvexBody.hausdorffEDist_ne_top
  calc dist z x
    _ = Metric.infDist z ({x} : Set (Eucl n)) := (Metric.infDist_singleton).symm
    _ = Metric.infDist z ((ConvexBody.singleton x : ConvexBody (Eucl n)) : Set (Eucl n)) := by
        rw [ConvexBody.coe_singleton]
    _ ≤ Metric.hausdorffDist (K : Set (Eucl n))
        ((ConvexBody.singleton x : ConvexBody (Eucl n)) : Set (Eucl n)) :=
        Metric.infDist_le_hausdorffDist_of_mem hz hfin
    _ = dist K (ConvexBody.singleton x) := ConvexBody.hausdorffDist_coe K (ConvexBody.singleton x)
    _ = dist (ConvexBody.singleton x) K := dist_comm _ _
    _ ≤ r := hd

/-- Reverse characterization: for a convex body $K$ and $r \ge 0$,
$K \subseteq \overline{B}(x, r)$ implies $\delta(\{x\}, K) \le r$. -/
theorem dist_singleton_le_iff_subset_closedBall {n : ℕ} {x : Eucl n} {K : ConvexBody (Eucl n)}
    {r : ℝ} (hr : 0 ≤ r) :
    dist (ConvexBody.singleton x) K ≤ r ↔ (K : Set (Eucl n)) ⊆ Metric.closedBall x r := by
  refine ⟨subset_closedBall_of_dist_singleton_le, fun hsub ↦ ?_⟩
  rw [← ConvexBody.hausdorffDist_coe, ConvexBody.coe_singleton]
  refine Metric.hausdorffDist_le_of_mem_dist hr ?_ ?_
  · intro w hw
    rw [mem_singleton_iff] at hw
    subst hw
    obtain ⟨z, hz⟩ := K.nonempty
    exact ⟨z, hz, by rw [dist_comm]; exact Metric.mem_closedBall.mp (hsub hz)⟩
  · intro z hz
    exact ⟨x, mem_singleton x, Metric.mem_closedBall.mp (hsub hz)⟩

/-- Intersection of two tangent balls centered at $x$ and $y$ of radius $\frac{1}{2}\|x - y\|$ is
the singleton $\{\frac{1}{2}(x + y)\}$. -/
private lemma inter_half_dist_closedBalls_eq_midpoint {n : ℕ} (x y : Eucl n) :
    Metric.closedBall x ((1 / 2 : ℝ) * dist x y) ∩
      Metric.closedBall y ((1 / 2 : ℝ) * dist x y) = {(1 / 2 : ℝ) • (x + y)} := by
  ext z
  simp only [mem_inter_iff, Metric.mem_closedBall, mem_singleton_iff, dist_eq_norm]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun hz ↦ ?_⟩
  · set m : Eucl n := (1 / 2 : ℝ) • (x + y)
    set w : Eucl n := (1 / 2 : ℝ) • (x - y)
    have hzx : z - x = (z - m) - w := by simp only [m, w]; module
    have hzy : z - y = (z - m) + w := by simp only [m, w]; module
    have hw_norm : ‖w‖ = (1 / 2 : ℝ) * ‖x - y‖ := by rw [norm_smul]; norm_num
    have hsq1 : ‖(z - m) - w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [← hzx, hw_norm]
      nlinarith [norm_nonneg (z - x), norm_nonneg (x - y)]
    have hsq2 : ‖(z - m) + w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [← hzy, hw_norm]
      nlinarith [norm_nonneg (z - y), norm_nonneg (x - y)]
    have hpara : ‖(z - m) - w‖ ^ 2 + ‖(z - m) + w‖ ^ 2 = 2 * ‖z - m‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_add_sq_real]; ring
    have hzm0 : ‖z - m‖ ^ 2 ≤ 0 := by linarith
    have hzm_eq : z - m = 0 := norm_le_zero_iff.mp (by nlinarith [norm_nonneg (z - m)])
    exact sub_eq_zero.mp hzm_eq
  · subst hz
    have h1 : (1 / 2 : ℝ) • (x + y) - x = -(1 / 2 : ℝ) • (x - y) := by module
    have h2 : (1 / 2 : ℝ) • (x + y) - y = (1 / 2 : ℝ) • (x - y) := by module
    rw [h1, h2, norm_smul, norm_smul]
    norm_num

/-- For any two points $x, y \in \mathbb{R}^n$, the pair $(\{x\}, \{y\})$ is $\mathcal{K}^n$-cute
(Schneider's centered pair). -/
theorem isKnCute_singleton {n : ℕ} (x y : Eucl n) :
    IsKnCute (ConvexBody.singleton x) (ConvexBody.singleton y) := by
  rw [isKnCute_iff]
  intro M h0 h1
  have hd : dist (ConvexBody.singleton x) (ConvexBody.singleton y) = dist x y :=
    ConvexBody.isometry_singleton.dist_eq x y
  rw [hd] at h0 h1
  have hsub_x : (M : Set (Eucl n)) ⊆ Metric.closedBall x ((1 / 2 : ℝ) * dist x y) :=
    subset_closedBall_of_dist_singleton_le h0.le
  have hsub_y : (M : Set (Eucl n)) ⊆ Metric.closedBall y ((1 / 2 : ℝ) * dist x y) :=
    subset_closedBall_of_dist_singleton_le h1.le
  have hsub : (M : Set (Eucl n)) ⊆ {(1 / 2 : ℝ) • (x + y)} := by
    rw [← inter_half_dist_closedBalls_eq_midpoint]
    exact subset_inter hsub_x hsub_y
  have hM_eq : (M : Set (Eucl n)) = {(1 / 2 : ℝ) • (x + y)} := by
    obtain ⟨p, hp⟩ := M.nonempty
    refine Subset.antisymm hsub ?_
    rw [singleton_subset_iff]
    have hp_eq : p = (1 / 2 : ℝ) • (x + y) := mem_singleton_iff.mp (hsub hp)
    exact hp_eq ▸ hp
  ext z
  change z ∈ (M : Set (Eucl n)) ↔
    z ∈ (((1 / 2 : ℝ) • ConvexBody.singleton x + (1 / 2 : ℝ) • ConvexBody.singleton y :
      ConvexBody (Eucl n)) : Set (Eucl n))
  rw [hM_eq, ConvexBody.coe_add, ConvexBody.coe_smul, ConvexBody.coe_smul,
    ConvexBody.coe_singleton, ConvexBody.coe_singleton]
  simp only [smul_set_singleton, singleton_add_singleton, mem_singleton_iff, smul_add]

/-- For any two points $x, y \in \mathbb{R}^n$, the pair $(\{x\}, \{y\})$ is an
$\mathcal{S}_n$-cute pair. -/
theorem isSnCute_singleton {n : ℕ} (x y : Eucl n) :
    IsSnCute (BallBody.singleton x) (BallBody.singleton y) := by
  rw [isSnCute_iff]
  intro M h0 h1
  apply Subtype.ext
  rw [BallBody.coe_avg, BallBody.val_singleton, BallBody.val_singleton]
  have h0' : dist (ConvexBody.singleton x) M.1 =
      (1 / 2 : ℝ) * dist (ConvexBody.singleton x) (ConvexBody.singleton y) := by
    rw [← BallBody.val_singleton x, ← BallBody.val_singleton y]
    exact h0
  have h1' : dist (ConvexBody.singleton y) M.1 =
      (1 / 2 : ℝ) * dist (ConvexBody.singleton x) (ConvexBody.singleton y) := by
    rw [← BallBody.val_singleton x, ← BallBody.val_singleton y]
    exact h1
  exact isKnCute_iff.mp (isKnCute_singleton x y) M.1 h0' h1'

/-- For any two points $x, y \in \mathbb{R}^n$, the pair of unit balls $(x + B_2^n, y + B_2^n)$ is
an $\mathcal{S}_n$-cute pair. -/
theorem isSnCute_translatedUnitBall {n : ℕ} (x y : Eucl n) :
    IsSnCute (BallBody.translatedUnitBall x) (BallBody.translatedUnitBall y) := by
  rw [← BallBody.cDual_singleton x, ← BallBody.cDual_singleton y, isSnCute_cDual_iff]
  exact isSnCute_singleton x y

/-- For $n \ge 2$ and $x \neq y$ in $\mathbb{R}^n$, the pair of unit balls
$(x + B_2^n, y + B_2^n)$ is not $\mathcal{K}^n$-cute. -/
theorem not_isKnCute_closedBall {n : ℕ} (hn : 2 ≤ n) {x y : Eucl n} (hxy : x ≠ y) :
    ¬ IsKnCute (ConvexBody.closedBall x 1 zero_le_one)
      (ConvexBody.closedBall y 1 zero_le_one) := by
  intro hcute
  set m : Eucl n := (1 / 2 : ℝ) • (x + y)
  set d : ℝ := dist x y
  have hd_pos : 0 < d := dist_pos.mpr hxy
  have hdist_balls : dist (ConvexBody.closedBall x 1 zero_le_one)
      (ConvexBody.closedBall y 1 zero_le_one) = d := by
    rw [← BallBody.val_translatedUnitBall x, ← BallBody.val_translatedUnitBall y]
    change dist (BallBody.translatedUnitBall x) (BallBody.translatedUnitBall y) = d
    rw [← BallBody.cDual_singleton x, ← BallBody.cDual_singleton y,
      BallBody.isometry_cDual.dist_eq]
    change dist (BallBody.singleton x).1 (BallBody.singleton y).1 = d
    rw [BallBody.val_singleton, BallBody.val_singleton]
    exact ConvexBody.isometry_singleton.dist_eq x y
  let u : Eucl n := d⁻¹ • (x - y)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), ← dist_eq_norm,
      inv_mul_cancel₀ hd_pos.ne']
  have hex_orth : ∃ v : Eucl n, ‖v‖ = 1 ∧ inner ℝ v u = 0 := by
    let e0 : Eucl n := EuclideanSpace.single ⟨0, by omega⟩ 1
    let e1 : Eucl n := EuclideanSpace.single ⟨1, by omega⟩ 1
    have he0_norm : ‖e0‖ = 1 := by simp [e0]
    have he1_norm : ‖e1‖ = 1 := by simp [e1]
    have he10_orth : inner ℝ e1 e0 = 0 := by
      simp [e0, e1, EuclideanSpace.inner_single_right]
    set w : Eucl n := e0 - inner ℝ e0 u • u
    by_cases hw : w = 0
    · have hu_par : e0 = inner ℝ e0 u • u := sub_eq_zero.mp hw
      have ha_abs : |inner ℝ e0 u| = 1 := by
        have h1 := congr_arg norm hu_par
        rwa [he0_norm, norm_smul, Real.norm_eq_abs, hu_norm, mul_one, eq_comm] at h1
      have he1_u : inner ℝ e1 u = 0 := by
        have h2 := congr_arg (inner ℝ e1) hu_par
        rw [he10_orth, inner_smul_right] at h2
        rcases eq_or_eq_neg_of_abs_eq ha_abs with ha | ha <;> nlinarith
      exact ⟨e1, he1_norm, he1_u⟩
    · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
      refine ⟨‖w‖⁻¹ • w, ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwn.le), inv_mul_cancel₀ hwn.ne']
      · rw [inner_smul_left, RCLike.conj_to_real]
        have hwu : inner ℝ w u = 0 := by
          simp [w, inner_sub_left, inner_smul_left, hu_norm]
        rw [hwu, mul_zero]
  obtain ⟨v, hv_norm, hvu⟩ := hex_orth
  set r : ℝ := min (1 / 2 : ℝ) (d / 2)
  have hr_pos : 0 < r := lt_min (by norm_num) (half_pos hd_pos)
  have hr_le_d2 : r ≤ d / 2 := min_le_right _ _
  have h1r : 0 ≤ 1 - r := by
    have : r ≤ 1 / 2 := min_le_left _ _
    linarith
  have hseg_eq : segment ℝ (-(r • u)) (r • u) =
      (fun t : ℝ ↦ ((1 - t) • -(r • u) + t • (r • u))) '' Icc (0 : ℝ) 1 := by
    ext z
    simp only [segment_eq_image]
  have hseg_comp : IsCompact (segment ℝ (-(r • u)) (r • u)) := by
    rw [hseg_eq]
    exact isCompact_Icc.image (by fun_prop)
  let seg : ConvexBody (Eucl n) :=
    ⟨segment ℝ (-(r • u)) (r • u), convex_segment _ _, hseg_comp,
      ⟨r • u, right_mem_segment ℝ _ _⟩⟩
  let M' : ConvexBody (Eucl n) := ConvexBody.closedBall m (1 - r) h1r + seg
  have hseg_supp : ∀ f : StrongDual ℝ (Eucl n), seg.supportFun f = r * |f u| := by
    intro f
    refine le_antisymm ?_ ?_
    · refine seg.supportFun_le_iff.mpr fun z hz ↦ ?_
      change z ∈ segment ℝ (-(r • u)) (r • u) at hz
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
      have hz_val : f (a • -(r • u) + b • (r • u)) = (b - a) * r * f u := by
        simp only [map_add, map_smul, map_neg, smul_eq_mul]
        ring
      rw [hz_val]
      have hfu1 : -|f u| ≤ f u := neg_abs_le (f u)
      have hfu2 : f u ≤ |f u| := le_abs_self (f u)
      have hba1 : -1 ≤ b - a := by linarith
      have hba2 : b - a ≤ 1 := by linarith
      have hprod : (b - a) * f u ≤ |f u| := by nlinarith [abs_nonneg (f u)]
      nlinarith
    · by_cases hfu : 0 ≤ f u
      · rw [abs_of_nonneg hfu]
        have hru : f (r • u) = r * f u := by simp only [map_smul, smul_eq_mul]
        linarith [seg.apply_le_supportFun f (right_mem_segment ℝ (-(r • u)) (r • u))]
      · push Not at hfu
        rw [abs_of_neg hfu]
        have hnru : f (-(r • u)) = -(r * f u) := by simp only [map_neg, map_smul, smul_eq_mul]
        linarith [seg.apply_le_supportFun f (left_mem_segment ℝ (-(r • u)) (r • u))]
  have hdist_c : ∀ (c : Eucl n) (s : ℝ), c = m + s • u → |s| = d / 2 →
      dist (ConvexBody.closedBall c 1 zero_le_one) M' = (1 / 2 : ℝ) * d := by
    intro c s hc hs
    refine le_antisymm ?_ ?_
    · rw [ConvexBody.dist_eq_sSup_closedBall_abs_supportFun_sub]
      refine csSup_le ((Metric.nonempty_closedBall.mpr zero_le_one).image _) ?_
      rintro _ ⟨f, hf, rfl⟩
      dsimp only
      have hf1 : ‖f‖ ≤ 1 := mem_closedBall_zero_iff.mp hf
      have hfu_le : |f u| ≤ ‖f‖ := by simpa [hu_norm] using f.le_opNorm u
      have hlhs : (ConvexBody.closedBall c 1 zero_le_one).supportFun f - M'.supportFun f =
          s * f u + r * (‖f‖ - |f u|) := by
        change (ConvexBody.closedBall c 1 zero_le_one).supportFun f -
          (ConvexBody.closedBall m (1 - r) h1r + seg).supportFun f = _
        rw [ConvexBody.supportFun_closedBall, ConvexBody.supportFun_add,
          ConvexBody.supportFun_closedBall, hseg_supp, hc]
        simp only [map_add, map_smul, smul_eq_mul]
        ring
      rw [hlhs]
      have h1 : |s * f u + r * (‖f‖ - |f u|)| ≤ |s| * |f u| + r * (‖f‖ - |f u|) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg (mul_nonneg hr_pos.le (sub_nonneg.mpr hfu_le))]
      calc |s * f u + r * (‖f‖ - |f u|)|
        _ ≤ |s| * |f u| + r * (‖f‖ - |f u|) := h1
        _ = (d / 2) * |f u| + r * (‖f‖ - |f u|) := by rw [hs]
        _ ≤ (d / 2) * |f u| + (d / 2) * (‖f‖ - |f u|) := by
            have hsub0 : 0 ≤ ‖f‖ - |f u| := sub_nonneg.mpr hfu_le
            nlinarith
        _ = (d / 2) * ‖f‖ := by ring
        _ ≤ (1 / 2 : ℝ) * d := by nlinarith
    · let f₀ : StrongDual ℝ (Eucl n) := InnerProductSpace.toDual ℝ (Eucl n) u
      have hf₀_norm : ‖f₀‖ = 1 := by simp [f₀, hu_norm]
      have hf₀_u : f₀ u = 1 := by simp [f₀, hu_norm]
      rw [ConvexBody.dist_eq_sSup_closedBall_abs_supportFun_sub]
      have hmem : f₀ ∈ Metric.closedBall (0 : StrongDual ℝ (Eucl n)) 1 := by
        simp [hf₀_norm]
      have hb : BddAbove ((fun f : StrongDual ℝ (Eucl n) ↦
          |(ConvexBody.closedBall c 1 zero_le_one).supportFun f - M'.supportFun f|) ''
          Metric.closedBall 0 1) := by
        refine ⟨sSup ((‖·‖) '' ((ConvexBody.closedBall c 1 zero_le_one : ConvexBody (Eucl n)) :
            Set (Eucl n))) + sSup ((‖·‖) '' (M' : Set (Eucl n))), ?_⟩
        rintro _ ⟨ψ, hψ, rfl⟩
        have hψ1 : ‖ψ‖ ≤ 1 := mem_closedBall_zero_iff.mp hψ
        have hA := (ConvexBody.closedBall c 1 zero_le_one).abs_supportFun_sub_le ψ 0
        have hB := M'.abs_supportFun_sub_le ψ 0
        simp only [ConvexBody.supportFun_zero_right, sub_zero] at hA hB
        exact (abs_sub _ _).trans (add_le_add
          (hA.trans (mul_le_of_le_one_right
            (ConvexBody.closedBall c 1 zero_le_one).sSup_norm_image_nonneg hψ1))
          (hB.trans (mul_le_of_le_one_right M'.sSup_norm_image_nonneg hψ1)))
      have heval :
          (ConvexBody.closedBall c 1 zero_le_one).supportFun f₀ - M'.supportFun f₀ = s := by
        change (ConvexBody.closedBall c 1 zero_le_one).supportFun f₀ -
          (ConvexBody.closedBall m (1 - r) h1r + seg).supportFun f₀ = s
        rw [ConvexBody.supportFun_closedBall, ConvexBody.supportFun_add,
          ConvexBody.supportFun_closedBall, hseg_supp, hc]
        simp only [map_add, map_smul, smul_eq_mul, hf₀_norm, hf₀_u, abs_one]
        ring
      calc (1 / 2 : ℝ) * d = |s| := by rw [hs]; ring
        _ = |(ConvexBody.closedBall c 1 zero_le_one).supportFun f₀ - M'.supportFun f₀| := by
            rw [heval]
        _ ≤ _ := le_csSup hb ⟨f₀, hmem, rfl⟩
  have hx_eq : x = m + (d / 2) • u := by
    have hdu : (d / 2) • u = (1 / 2 : ℝ) • (x - y) := by
      simp only [u, smul_smul]
      congr 1
      field_simp [hd_pos.ne']
    rw [hdu]
    simp only [m]
    module
  have hy_eq : y = m + (-(d / 2)) • u := by
    have hdu : (-(d / 2)) • u = -(1 / 2 : ℝ) • (x - y) := by
      simp only [u, smul_smul]
      congr 1
      field_simp [hd_pos.ne']
    rw [hdu]
    simp only [m]
    module
  have hd0 : dist (ConvexBody.closedBall x 1 zero_le_one) M' =
      (1 / 2 : ℝ) * dist (ConvexBody.closedBall x 1 zero_le_one)
        (ConvexBody.closedBall y 1 zero_le_one) := by
    rw [hdist_balls]
    exact hdist_c x (d / 2) hx_eq (abs_of_pos (half_pos hd_pos))
  have hd1 : dist (ConvexBody.closedBall y 1 zero_le_one) M' =
      (1 / 2 : ℝ) * dist (ConvexBody.closedBall x 1 zero_le_one)
        (ConvexBody.closedBall y 1 zero_le_one) := by
    rw [hdist_balls]
    exact hdist_c y (-(d / 2)) hy_eq (by rw [abs_neg, abs_of_pos (half_pos hd_pos)])
  have heq := isKnCute_iff.mp hcute M' hd0 hd1
  let fv : StrongDual ℝ (Eucl n) := InnerProductSpace.toDual ℝ (Eucl n) v
  have hfv_norm : ‖fv‖ = 1 := by simp [fv, hv_norm]
  have hfv_u : fv u = 0 := by simp [fv, hvu]
  have lhs_val : M'.supportFun fv = fv m + (1 - r) := by
    change (ConvexBody.closedBall m (1 - r) h1r + seg).supportFun fv = _
    rw [ConvexBody.supportFun_add, ConvexBody.supportFun_closedBall, hseg_supp,
      hfv_norm, hfv_u, abs_zero, mul_zero, mul_one, add_zero]
  have rhs_val : ((1 / 2 : ℝ) • ConvexBody.closedBall x 1 zero_le_one +
      (1 / 2 : ℝ) • ConvexBody.closedBall y 1 zero_le_one).supportFun fv = fv m + 1 := by
    rw [ConvexBody.supportFun_add,
      ConvexBody.supportFun_smul_eq_mul_of_nonneg (by norm_num),
      ConvexBody.supportFun_smul_eq_mul_of_nonneg (by norm_num),
      ConvexBody.supportFun_closedBall, ConvexBody.supportFun_closedBall,
      hfv_norm, hx_eq, hy_eq]
    simp only [map_add, map_smul, smul_eq_mul, hfv_u]
    ring
  have hcongr := congr_fun (congr_arg ConvexBody.supportFun heq) fv
  linarith

end Papers.arxiv_2503_02599
