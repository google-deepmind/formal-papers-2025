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

public import Papers.arxiv_2503_02599.SupportingPoints

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Low-Dimensional Counterexamples and 1D Ball-Body Characterization

Proves under standard Lean axioms the one-dimensional characterization of convex bodies and
ball-bodies in `Eucl 1` together with concrete counterexamples on `ConvexBody (Eucl n)` and
`BallBody n` ($n \in \{1, 2\}$) documenting the low-dimensional hypotheses required in the
formalization of Artstein-Avidan, Chor, and Florentin, *Isometries of the class of ball-bodies*
(`arXiv:2503.02599`):

- **One-dimensional interval characterization** (`eucl1Pt`, `convexBody_eucl1_eq_iff`,
  `dist_convexBody_eucl1`, `ballBody_eucl1_eq_iff`, `dist_ballBody_eucl1`,
  `ballBody_eucl1_width_bounds`, `ballBody_eucl1_eq_singleton_iff`,
  `ballBody_eucl1_eq_translatedUnitBall_iff`, `ballBody_eucl1_exists_symmLens_translate`):
  in `Eucl 1`, every convex body and ball-body is uniquely determined by its support values at
  the two unit vectors `eucl1Pt 1` and `eucl1Pt (-1)`, and `BallBody 1` consists of closed
  intervals of width in $[0, 2]$.
- **Unit-ball $\mathcal{K}^1$-cuteness** (`isKnCute_closedBall_dim_one`,
  `exists_dim_one_ne_isKnCute_closedBall`): in dimension $n = 1$, every pair of unit balls
  $(x + B_2^1, y + B_2^1)$ *is* $\mathcal{K}^1$-cute, showing why `2 ≤ n` is required in
  `not_isKnCute_closedBall`.
- **Non-translate pair with lens average in dimension $1$**
  (`counterexample_cor_both_are_lens_dim_one`): $K_0 = [-2, 0]$ and $K_1 = \{0\}$ in
  `BallBody 1` have lens midpoint $\frac{1}{2}(K_0 + K_1) = [-1, 0] = B_2^1 \cap (-1 + B_2^1)$
  while having unequal widths, showing why `n ≠ 1` is required when deducing that two ball-bodies
  whose average is a lens are opposite translates of that lens.
- **$\mathcal{S}_1$-cute proper lens translates at distance $\ge 4$**
  (`counterexample_nocuteles_dim_one`, `counterexample_prop7_dim_one`): in dimension $n = 1$,
  opposite translates of the proper lens $[-1/2, 1/2]$ by $\pm 2$ lie at Hausdorff distance $4$
  and form an $\mathcal{S}_1$-cute pair.
- **Planar lens counterexamples in dimension $2$** (`not_isBallBody_planar_candidate_P`,
  `counterexample_nocuteles_dim_two`, `counterexample_prop7_dim_two`): in `Eucl 2`, for
  $x = (1/2, 0)$ and $z = (-1, \sqrt{3})$ ($\|z\| = 2 > 1$), the candidate intersection
  $P = (-y + z + \|z\| B_2^2) \cap (y - z + \|z\| B_2^2)$ has diameter $> 2$ and hence fails to
  lie in $\mathcal{S}_2$; moreover, $(L + z, L - z)$ *is* $\mathcal{S}_2$-cute at Hausdorff
  distance $4$, showing why `n ≠ 1 ∧ n ≠ 2` is required in the lens non-cuteness and far-cute
  characterization results (while the main isometry classification itself holds in every
  dimension).

## Main declarations

- `Papers.«arxiv-2503.02599».eucl1Pt`: canonical coordinate embedding $\mathbb{R} \to
  \mathrm{Eucl}\ 1$.
- `Papers.«arxiv-2503.02599».convexBody_eucl1_eq_iff`,
  `Papers.«arxiv-2503.02599».dist_convexBody_eucl1`: equality and Hausdorff distance formulas
  for `ConvexBody (Eucl 1)` via `eucl1Pt 1` and `eucl1Pt (-1)`.
- `Papers.«arxiv-2503.02599».ballBody_eucl1_eq_iff`,
  `Papers.«arxiv-2503.02599».dist_ballBody_eucl1`,
  `Papers.«arxiv-2503.02599».ballBody_eucl1_width_bounds`,
  `Papers.«arxiv-2503.02599».ballBody_eucl1_eq_singleton_iff`,
  `Papers.«arxiv-2503.02599».ballBody_eucl1_eq_translatedUnitBall_iff`,
  `Papers.«arxiv-2503.02599».ballBody_eucl1_exists_symmLens_translate`: one-dimensional
  `BallBody 1` characterization API.
- `Papers.«arxiv-2503.02599».isKnCute_closedBall_dim_one`,
  `Papers.«arxiv-2503.02599».exists_dim_one_ne_isKnCute_closedBall`: $n = 1$ counterexample for
  unit-ball $\mathcal{K}^n$ non-cuteness.
- `Papers.«arxiv-2503.02599».counterexample_cor_both_are_lens_dim_one`: $n = 1$ counterexample
  for lens-average translation rigidity.
- `Papers.«arxiv-2503.02599».counterexample_nocuteles_dim_one`,
  `Papers.«arxiv-2503.02599».counterexample_prop7_dim_one`: $n = 1$ counterexamples for proper
  lens non-cuteness and far $\mathcal{S}_n$-cute characterization.
- `Papers.«arxiv-2503.02599».not_isBallBody_planar_candidate_P`,
  `Papers.«arxiv-2503.02599».counterexample_nocuteles_dim_two`,
  `Papers.«arxiv-2503.02599».counterexample_prop7_dim_two`: $n = 2$ planar counterexamples.

## Source correspondence

- `main.tex` (`arXiv:2503.02599`):
  - Remark 6 on $\mathcal{K}^n$-cuteness (lines 227–229): `isKnCute_closedBall_dim_one`,
    `exists_dim_one_ne_isKnCute_closedBall`
  - Corollary 10 (`\label{cor:both-are-lens}`, lines 312–340):
    `counterexample_cor_both_are_lens_dim_one`
  - Lemma 11 (`\label{lem:nocuteles}`, lines 342–366, candidate set $P$ at line 362):
    `counterexample_nocuteles_dim_one`, `not_isBallBody_planar_candidate_P`,
    `counterexample_nocuteles_dim_two`
  - Proposition 7 (`\label{prop:cute-far-are-balls-and-points}`, lines 247–249 & 370–372):
    `counterexample_prop7_dim_one`, `counterexample_prop7_dim_two`
-/

public section

open Metric Set Topology
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2503_02599

/-! ### General support-function and Hausdorff-distance helpers -/

/-- For any convex bodies $A, B \subseteq \mathbb{R}^n$ and any vector $u$ with $\|u\| \le 1$,
$|h_A(u) - h_B(u)| \le \delta(A, B)$. -/
private lemma abs_innerSupportFun_sub_le_dist {n : ℕ} (A B : ConvexBody (Eucl n)) {u : Eucl n}
    (hu : ‖u‖ ≤ 1) :
    |A.innerSupportFun u - B.innerSupportFun u| ≤ dist A B := by
  let f : StrongDual ℝ (Eucl n) := InnerProductSpace.toDual ℝ (Eucl n) u
  have hf_mem : f ∈ Metric.closedBall (0 : StrongDual ℝ (Eucl n)) 1 := by
    rw [mem_closedBall_zero_iff]
    simpa [f] using hu
  have hbdd : BddAbove ((fun ψ : StrongDual ℝ (Eucl n) ↦
      |A.supportFun ψ - B.supportFun ψ|) '' Metric.closedBall 0 1) := by
    refine ⟨sSup ((‖·‖) '' (A : Set (Eucl n))) + sSup ((‖·‖) '' (B : Set (Eucl n))), ?_⟩
    rintro _ ⟨ψ, hψ, rfl⟩
    have hψ1 : ‖ψ‖ ≤ 1 := mem_closedBall_zero_iff.mp hψ
    have hA := A.abs_supportFun_sub_le ψ 0
    have hB := B.abs_supportFun_sub_le ψ 0
    simp only [ConvexBody.supportFun_zero_right, sub_zero] at hA hB
    exact (abs_sub _ _).trans (add_le_add
      (hA.trans (mul_le_of_le_one_right A.sSup_norm_image_nonneg hψ1))
      (hB.trans (mul_le_of_le_one_right B.sSup_norm_image_nonneg hψ1)))
  rw [A.innerSupportFun_eq_supportFun_toDual, B.innerSupportFun_eq_supportFun_toDual,
    ConvexBody.dist_eq_sSup_closedBall_abs_supportFun_sub]
  exact le_csSup hbdd ⟨f, hf_mem, rfl⟩

/-- Inner support function of a closed ball $\overline{B}(x, r)$ in $\mathbb{R}^n$. -/
private lemma innerSupportFun_closedBall {n : ℕ} (x : Eucl n) {r : ℝ} (hr : 0 ≤ r)
    (u : Eucl n) :
    (ConvexBody.closedBall x r hr).innerSupportFun u = inner ℝ x u + r * ‖u‖ := by
  rw [ConvexBody.innerSupportFun_eq_supportFun_toDual, ConvexBody.supportFun_closedBall,
    InnerProductSpace.toDual_apply_apply, real_inner_comm, LinearIsometryEquiv.norm_map]

/-- Inner support function of a singleton convex body $\{x\}$ in $\mathbb{R}^n$. -/
private lemma innerSupportFun_singleton_body {n : ℕ} (x u : Eucl n) :
    (ConvexBody.singleton x).innerSupportFun u = inner ℝ x u := by
  rw [ConvexBody.innerSupportFun_def, ConvexBody.coe_singleton, image_singleton, csSup_singleton]

/-- Inner support function of a Minkowski sum $A + B$ in $\mathbb{R}^n$. -/
private lemma innerSupportFun_add {n : ℕ} (A B : ConvexBody (Eucl n)) (u : Eucl n) :
    (A + B).innerSupportFun u = A.innerSupportFun u + B.innerSupportFun u := by
  rw [ConvexBody.innerSupportFun_eq_supportFun_toDual, ConvexBody.supportFun_add,
    ← A.innerSupportFun_eq_supportFun_toDual, ← B.innerSupportFun_eq_supportFun_toDual]

/-- Inner support function of a nonnegative scalar multiple $c \cdot A$ in $\mathbb{R}^n$. -/
private lemma innerSupportFun_smul_body {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (A : ConvexBody (Eucl n))
    (u : Eucl n) :
    (c • A).innerSupportFun u = c * A.innerSupportFun u := by
  rw [ConvexBody.innerSupportFun_eq_supportFun_toDual,
    ConvexBody.supportFun_smul_eq_mul_of_nonneg hc,
    ← A.innerSupportFun_eq_supportFun_toDual]

/-- Real midpoint pinching: if $|a - m| \le \frac{1}{2}|a - b|$ and
$|b - m| \le \frac{1}{2}|a - b|$, then $m = \frac{1}{2}(a + b)$. -/
private lemma eq_avg_of_abs_sub_le_half {a b m : ℝ} (ha : |a - m| ≤ (1 / 2 : ℝ) * |a - b|)
    (hb : |b - m| ≤ (1 / 2 : ℝ) * |a - b|) :
    m = (a + b) / 2 := by
  rcases le_total a b with hab | hab
  · rw [abs_of_nonpos (sub_nonpos.mpr hab)] at ha hb
    rw [abs_le] at ha hb
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr hab)] at ha hb
    rw [abs_le] at ha hb
    linarith

/-! ### One-dimensional coordinate embedding and characterization (`Eucl 1` and `BallBody 1`) -/

/-- Canonical coordinate embedding $t \mapsto (t)$ from $\mathbb{R}$ into one-dimensional
Euclidean space `Eucl 1`. -/
noncomputable def eucl1Pt (t : ℝ) : Eucl 1 :=
  EuclideanSpace.single 0 t

/-- Definitional unfolding of `eucl1Pt`. -/
theorem eucl1Pt_def (t : ℝ) :
    eucl1Pt t = EuclideanSpace.single 0 t := (rfl)

/-- Coordinate `0` of `eucl1Pt t` is `t`. -/
@[simp]
theorem eucl1Pt_apply_zero (t : ℝ) :
    eucl1Pt t 0 = t := by
  simp [eucl1Pt_def]

/-- Every vector `v : Eucl 1` equals `eucl1Pt (v 0)`. -/
theorem eq_eucl1Pt (v : Eucl 1) :
    v = eucl1Pt (v 0) := by
  ext i
  fin_cases i
  simp [eucl1Pt_def]

/-- `eucl1Pt` maps `0` to `0`. -/
@[simp]
theorem eucl1Pt_zero :
    eucl1Pt 0 = 0 := by
  simp [eucl1Pt_def]

/-- Euclidean norm of `eucl1Pt t` equals `|t|`. -/
@[simp]
theorem norm_eucl1Pt (t : ℝ) :
    ‖eucl1Pt t‖ = |t| := by
  simp [eucl1Pt_def, PiLp.norm_single]

/-- Euclidean distance between `eucl1Pt s` and `eucl1Pt t` equals `|s - t|`. -/
theorem dist_eucl1Pt (s t : ℝ) :
    dist (eucl1Pt s) (eucl1Pt t) = |s - t| := by
  rw [dist_eq_norm, show eucl1Pt s - eucl1Pt t = eucl1Pt (s - t) by
    ext i; fin_cases i; simp [eucl1Pt_def], norm_eucl1Pt]

/-- Inner product of `eucl1Pt s` and `eucl1Pt t` equals `s * t`. -/
@[simp]
theorem inner_eucl1Pt (s t : ℝ) :
    inner ℝ (eucl1Pt s) (eucl1Pt t) = s * t := by
  simp [eucl1Pt_def, EuclideanSpace.inner_single_right, mul_comm]

/-- Addition of `eucl1Pt` vectors adds their coordinates. -/
@[simp]
theorem eucl1Pt_add (s t : ℝ) :
    eucl1Pt s + eucl1Pt t = eucl1Pt (s + t) := by
  ext i
  fin_cases i
  simp [eucl1Pt_def]

/-- Subtraction of `eucl1Pt` vectors subtracts their coordinates. -/
@[simp]
theorem eucl1Pt_sub (s t : ℝ) :
    eucl1Pt s - eucl1Pt t = eucl1Pt (s - t) := by
  ext i
  fin_cases i
  simp [eucl1Pt_def]

/-- Negation of `eucl1Pt t` negates its coordinate. -/
@[simp]
theorem eucl1Pt_neg (t : ℝ) :
    -eucl1Pt t = eucl1Pt (-t) := by
  ext i
  fin_cases i
  simp [eucl1Pt_def]

/-- Scalar multiplication on `eucl1Pt t` multiplies its coordinate. -/
@[simp]
theorem eucl1Pt_smul (c t : ℝ) :
    c • eucl1Pt t = eucl1Pt (c * t) := by
  ext i
  fin_cases i
  simp [eucl1Pt_def]

/-- `eucl1Pt` is injective. -/
theorem eucl1Pt_injective :
    Function.Injective eucl1Pt := by
  intro s t h
  simpa using congr_arg (fun v : Eucl 1 ↦ v 0) h

private lemma inner_eucl1_one (x : Eucl 1) :
    inner ℝ x (eucl1Pt 1) = x 0 := by
  conv_lhs => rw [eq_eucl1Pt x]
  rw [inner_eucl1Pt, mul_one]

private lemma inner_eucl1_neg_one (x : Eucl 1) :
    inner ℝ x (eucl1Pt (-1)) = -x 0 := by
  conv_lhs => rw [eq_eucl1Pt x]
  rw [inner_eucl1Pt]
  ring

private lemma dist_eucl1 (x y : Eucl 1) :
    dist x y = |x 0 - y 0| := by
  conv_lhs => rw [eq_eucl1Pt x, eq_eucl1Pt y]
  exact dist_eucl1Pt _ _

/-- Support-function evaluation on `Eucl 1` in terms of `eucl1Pt 1` and `eucl1Pt (-1)`. -/
private lemma innerSupportFun_eucl1Pt (K : ConvexBody (Eucl 1)) (r : ℝ) :
    K.innerSupportFun (eucl1Pt r) =
      if 0 ≤ r then r * K.innerSupportFun (eucl1Pt 1)
      else (-r) * K.innerSupportFun (eucl1Pt (-1)) := by
  split_ifs with hr
  · have hrew : eucl1Pt r = r • eucl1Pt 1 := by simp
    rw [hrew, K.innerSupportFun_smul_of_nonneg _ hr]
  · push Not at hr
    have hrew : eucl1Pt r = (-r) • eucl1Pt (-1) := by simp
    rw [hrew, K.innerSupportFun_smul_of_nonneg _ (by linarith)]

/-- Two convex bodies in `Eucl 1` are equal if and only if their inner support functions agree at
the two unit vectors `eucl1Pt 1` and `eucl1Pt (-1)`. -/
theorem convexBody_eucl1_eq_iff (A B : ConvexBody (Eucl 1)) :
    A = B ↔
      A.innerSupportFun (eucl1Pt 1) = B.innerSupportFun (eucl1Pt 1) ∧
        A.innerSupportFun (eucl1Pt (-1)) = B.innerSupportFun (eucl1Pt (-1)) := by
  refine ⟨fun h ↦ by subst h; exact ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  rw [ConvexBody.eq_iff_supportFun_eq]
  ext f
  let u : Eucl 1 := (InnerProductSpace.toDual ℝ (Eucl 1)).symm f
  have hf : f = InnerProductSpace.toDual ℝ (Eucl 1) u := by simp [u]
  rw [hf, ← A.innerSupportFun_eq_supportFun_toDual, ← B.innerSupportFun_eq_supportFun_toDual,
    eq_eucl1Pt u, innerSupportFun_eucl1Pt A (u 0), innerSupportFun_eucl1Pt B (u 0), h1, h2]

/-- The Hausdorff distance between two convex bodies in `Eucl 1` equals the maximum difference of
their inner support functions at `eucl1Pt 1` and `eucl1Pt (-1)`. -/
theorem dist_convexBody_eucl1 (A B : ConvexBody (Eucl 1)) :
    dist A B =
      max |A.innerSupportFun (eucl1Pt 1) - B.innerSupportFun (eucl1Pt 1)|
        |A.innerSupportFun (eucl1Pt (-1)) - B.innerSupportFun (eucl1Pt (-1))| := by
  refine le_antisymm ?_ (max_le
    (abs_innerSupportFun_sub_le_dist A B (by simp))
    (abs_innerSupportFun_sub_le_dist A B (by simp)))
  rw [ConvexBody.dist_eq_sSup_closedBall_abs_supportFun_sub]
  refine csSup_le ((Metric.nonempty_closedBall.mpr zero_le_one).image _) ?_
  rintro _ ⟨f, hf, rfl⟩
  dsimp only
  let u : Eucl 1 := (InnerProductSpace.toDual ℝ (Eucl 1)).symm f
  have hf_eq : f = InnerProductSpace.toDual ℝ (Eucl 1) u := by simp [u]
  have hu_le : |u 0| ≤ 1 := by
    have hnorm : ‖u‖ ≤ 1 := by simpa [u] using mem_closedBall_zero_iff.mp hf
    rwa [eq_eucl1Pt u, norm_eucl1Pt] at hnorm
  rw [hf_eq, ← A.innerSupportFun_eq_supportFun_toDual, ← B.innerSupportFun_eq_supportFun_toDual,
    eq_eucl1Pt u, innerSupportFun_eucl1Pt A (u 0), innerSupportFun_eucl1Pt B (u 0)]
  by_cases hr : 0 ≤ u 0
  · simp only [hr, ↓reduceIte, ← mul_sub]
    rw [abs_mul, abs_of_nonneg hr]
    have hr1 : u 0 ≤ 1 := by rwa [abs_of_nonneg hr] at hu_le
    exact (mul_le_of_le_one_left (abs_nonneg _) hr1).trans (le_max_left _ _)
  · simp only [hr, ↓reduceIte, ← mul_sub]
    push Not at hr
    rw [abs_mul, abs_of_nonneg (by linarith)]
    have hr1 : -u 0 ≤ 1 := by rwa [abs_of_neg hr] at hu_le
    exact (mul_le_of_le_one_left (abs_nonneg _) hr1).trans (le_max_right _ _)

/-- Two ball-bodies in `BallBody 1` are equal if and only if their inner support functions agree
at `eucl1Pt 1` and `eucl1Pt (-1)`. -/
theorem ballBody_eucl1_eq_iff (A B : BallBody 1) :
    A = B ↔
      A.1.innerSupportFun (eucl1Pt 1) = B.1.innerSupportFun (eucl1Pt 1) ∧
        A.1.innerSupportFun (eucl1Pt (-1)) = B.1.innerSupportFun (eucl1Pt (-1)) := by
  rw [Subtype.ext_iff, convexBody_eucl1_eq_iff]

/-- The Hausdorff distance between two ball-bodies in `BallBody 1` equals the maximum difference
of their inner support functions at `eucl1Pt 1` and `eucl1Pt (-1)`. -/
theorem dist_ballBody_eucl1 (A B : BallBody 1) :
    dist A B =
      max |A.1.innerSupportFun (eucl1Pt 1) - B.1.innerSupportFun (eucl1Pt 1)|
        |A.1.innerSupportFun (eucl1Pt (-1)) - B.1.innerSupportFun (eucl1Pt (-1))| :=
  dist_convexBody_eucl1 A.1 B.1

/-- Inner support function of the symmetric lens `symmLens (eucl1Pt a) ha` at `eucl1Pt 1` and
`eucl1Pt (-1)`. -/
private lemma innerSupportFun_symmLens_eucl1 (a : ℝ) (ha : ‖eucl1Pt a‖ ≤ 1) :
    (symmLens (eucl1Pt a) ha).1.innerSupportFun (eucl1Pt 1) = 1 - |a| ∧
      (symmLens (eucl1Pt a) ha).1.innerSupportFun (eucl1Pt (-1)) = 1 - |a| := by
  have ha_abs : |a| ≤ 1 := by simpa using ha
  have hmem_iff : ∀ t : ℝ, eucl1Pt t ∈ (symmLens (eucl1Pt a) ha).1 ↔ |t| ≤ 1 - |a| := by
    intro t
    change eucl1Pt t ∈ ((symmLens (eucl1Pt a) ha).1 : Set (Eucl 1)) ↔ |t| ≤ 1 - |a|
    rw [coe_symmLens, mem_inter_iff, Metric.mem_closedBall, Metric.mem_closedBall,
      eucl1Pt_neg, dist_eucl1Pt, dist_eucl1Pt]
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ht ↦ ?_⟩
    · rw [abs_le] at h1 h2 ⊢
      rcases le_total 0 a with ha0 | ha0
      · rw [abs_of_nonneg ha0]; constructor <;> linarith
      · rw [abs_of_nonpos ha0]; constructor <;> linarith
    · rw [abs_le] at ht
      rcases le_total 0 a with ha0 | ha0
      · rw [abs_of_nonneg ha0] at ht
        exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
      · rw [abs_of_nonpos ha0] at ht
        exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hpos_mem : eucl1Pt (1 - |a|) ∈ (symmLens (eucl1Pt a) ha).1 :=
    (hmem_iff _).mpr (by rw [abs_of_nonneg (by linarith)])
  have hneg_mem : eucl1Pt (-(1 - |a|)) ∈ (symmLens (eucl1Pt a) ha).1 :=
    (hmem_iff _).mpr (by rw [abs_neg, abs_of_nonneg (by linarith)])
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · refine (symmLens (eucl1Pt a) ha).1.innerSupportFun_le_iff.mpr fun y hy ↦ ?_
    have hy' : |y 0| ≤ 1 - |a| := (hmem_iff (y 0)).mp (by rwa [← eq_eucl1Pt y])
    rw [inner_eucl1_one]
    exact (le_abs_self _).trans hy'
  · simpa using (symmLens (eucl1Pt a) ha).1.inner_le_innerSupportFun (eucl1Pt 1) hpos_mem
  · refine (symmLens (eucl1Pt a) ha).1.innerSupportFun_le_iff.mpr fun y hy ↦ ?_
    have hy' : |y 0| ≤ 1 - |a| := (hmem_iff (y 0)).mp (by rwa [← eq_eucl1Pt y])
    rw [inner_eucl1_neg_one]
    linarith [neg_abs_le (y 0)]
  · simpa using (symmLens (eucl1Pt a) ha).1.inner_le_innerSupportFun (eucl1Pt (-1)) hneg_mem

/-- Every ball-body $K \in \mathcal{S}_1$ has directional width
$h_K(1) + h_K(-1) \in [0, 2]$. -/
theorem ballBody_eucl1_width_bounds (K : BallBody 1) :
    0 ≤ K.1.innerSupportFun (eucl1Pt 1) + K.1.innerSupportFun (eucl1Pt (-1)) ∧
      K.1.innerSupportFun (eucl1Pt 1) + K.1.innerSupportFun (eucl1Pt (-1)) ≤ 2 := by
  have hnonneg : ∀ B : BallBody 1,
      0 ≤ B.1.innerSupportFun (eucl1Pt 1) + B.1.innerSupportFun (eucl1Pt (-1)) := by
    intro B
    obtain ⟨x, hx⟩ := B.1.nonempty
    have h1 := B.1.inner_le_innerSupportFun (eucl1Pt 1) hx
    have h2 := B.1.inner_le_innerSupportFun (eucl1Pt (-1)) hx
    rw [inner_eucl1_one] at h1
    rw [inner_eucl1_neg_one] at h2
    linarith
  refine ⟨hnonneg K, ?_⟩
  have hdual := hnonneg K.cDual
  have hu1 : ‖eucl1Pt 1‖ = 1 := by simp
  have hu2 : ‖eucl1Pt (-1)‖ = 1 := by simp
  rw [K.innerSupportFun_cDual hu1, K.innerSupportFun_cDual hu2,
    eucl1Pt_neg, eucl1Pt_neg, neg_neg] at hdual
  linarith

/-- Every ball-body $K \in \mathcal{S}_1$ is a translate
`(symmLens (eucl1Pt (1 - r)) hr).translate (eucl1Pt c)` for some half-width $r \in [0, 1]$ and
center $c \in \mathbb{R}$. -/
theorem ballBody_eucl1_exists_symmLens_translate (K : BallBody 1) :
    ∃ (r c : ℝ) (hr : ‖eucl1Pt (1 - r)‖ ≤ 1),
      0 ≤ r ∧ r ≤ 1 ∧ K = (symmLens (eucl1Pt (1 - r)) hr).translate (eucl1Pt c) := by
  obtain ⟨hw0, hw2⟩ := ballBody_eucl1_width_bounds K
  set hp := K.1.innerSupportFun (eucl1Pt 1)
  set hm := K.1.innerSupportFun (eucl1Pt (-1))
  set r : ℝ := (hp + hm) / 2
  set c : ℝ := (hp - hm) / 2
  have hr0 : 0 ≤ r := by simp only [r]; linarith
  have hr1 : r ≤ 1 := by simp only [r]; linarith
  have hr_norm : ‖eucl1Pt (1 - r)‖ ≤ 1 := by
    rw [norm_eucl1Pt, abs_of_nonneg (by linarith)]
    linarith
  refine ⟨r, c, hr_norm, hr0, hr1, ?_⟩
  rw [ballBody_eucl1_eq_iff]
  obtain ⟨hs1, hs2⟩ := innerSupportFun_symmLens_eucl1 (1 - r) hr_norm
  rw [BallBody.innerSupportFun_translate, BallBody.innerSupportFun_translate, hs1, hs2,
    inner_eucl1Pt, inner_eucl1Pt, abs_of_nonneg (by linarith)]
  constructor <;> simp only [r, c, hp, hm] <;> ring

/-- A ball-body $K \in \mathcal{S}_1$ is a singleton if and only if its width
$h_K(1) + h_K(-1)$ equals $0$. -/
theorem ballBody_eucl1_eq_singleton_iff (K : BallBody 1) :
    (∃ p : Eucl 1, K = BallBody.singleton p) ↔
      K.1.innerSupportFun (eucl1Pt 1) + K.1.innerSupportFun (eucl1Pt (-1)) = 0 := by
  refine ⟨?_, fun hw ↦ ?_⟩
  · rintro ⟨p, rfl⟩
    rw [BallBody.val_singleton, innerSupportFun_singleton_body, innerSupportFun_singleton_body,
      inner_eucl1_one, inner_eucl1_neg_one]
    ring
  · refine ⟨eucl1Pt (K.1.innerSupportFun (eucl1Pt 1)), ?_⟩
    rw [ballBody_eucl1_eq_iff, BallBody.val_singleton, innerSupportFun_singleton_body,
      innerSupportFun_singleton_body, inner_eucl1Pt, inner_eucl1Pt]
    exact ⟨by ring, by linarith⟩

/-- A ball-body $K \in \mathcal{S}_1$ is a translated unit ball if and only if its width
$h_K(1) + h_K(-1)$ equals $2$. -/
theorem ballBody_eucl1_eq_translatedUnitBall_iff (K : BallBody 1) :
    (∃ p : Eucl 1, K = BallBody.translatedUnitBall p) ↔
      K.1.innerSupportFun (eucl1Pt 1) + K.1.innerSupportFun (eucl1Pt (-1)) = 2 := by
  refine ⟨?_, fun hw ↦ ?_⟩
  · rintro ⟨p, rfl⟩
    rw [BallBody.val_translatedUnitBall, innerSupportFun_closedBall, innerSupportFun_closedBall,
      inner_eucl1_one, inner_eucl1_neg_one, norm_eucl1Pt, norm_eucl1Pt]
    norm_num
    ring
  · refine ⟨eucl1Pt (K.1.innerSupportFun (eucl1Pt 1) - 1), ?_⟩
    rw [ballBody_eucl1_eq_iff, BallBody.val_translatedUnitBall, innerSupportFun_closedBall,
      innerSupportFun_closedBall, inner_eucl1Pt, inner_eucl1Pt, norm_eucl1Pt, norm_eucl1Pt]
    have h1 : |(1 : ℝ)| = 1 := by norm_num
    have h2 : |(-1 : ℝ)| = 1 := by norm_num
    constructor <;> linarith

/-- Any two translates $(K + x, K + y)$ of a common ball-body $K \in \mathcal{S}_1$ form an
$\mathcal{S}_1$-cute pair. -/
private lemma isSnCute_translate_self_dim_one (K : BallBody 1) (x y : Eucl 1) :
    IsSnCute (K.translate x) (K.translate y) := by
  rw [isSnCute_iff]
  intro M h0 h1
  have hd : dist (K.translate x) (K.translate y) = |x 0 - y 0| := by
    rw [BallBody.dist_translate_self, dist_eucl1]
  rw [hd, dist_ballBody_eucl1] at h0 h1
  have hx1 : |(K.translate x).1.innerSupportFun (eucl1Pt 1) -
      M.1.innerSupportFun (eucl1Pt 1)| ≤ (1 / 2 : ℝ) * |x 0 - y 0| :=
    (le_max_left _ _).trans_eq h0
  have hy1 : |(K.translate y).1.innerSupportFun (eucl1Pt 1) -
      M.1.innerSupportFun (eucl1Pt 1)| ≤ (1 / 2 : ℝ) * |x 0 - y 0| :=
    (le_max_left _ _).trans_eq h1
  have hx2 : |(K.translate x).1.innerSupportFun (eucl1Pt (-1)) -
      M.1.innerSupportFun (eucl1Pt (-1))| ≤ (1 / 2 : ℝ) * |x 0 - y 0| :=
    (le_max_right _ _).trans_eq h0
  have hy2 : |(K.translate y).1.innerSupportFun (eucl1Pt (-1)) -
      M.1.innerSupportFun (eucl1Pt (-1))| ≤ (1 / 2 : ℝ) * |x 0 - y 0| :=
    (le_max_right _ _).trans_eq h1
  have hdiff1 : |(K.translate x).1.innerSupportFun (eucl1Pt 1) -
      (K.translate y).1.innerSupportFun (eucl1Pt 1)| = |x 0 - y 0| := by
    rw [BallBody.innerSupportFun_translate, BallBody.innerSupportFun_translate,
      inner_eucl1_one, inner_eucl1_one]
    congr 1; ring
  have hdiff2 : |(K.translate x).1.innerSupportFun (eucl1Pt (-1)) -
      (K.translate y).1.innerSupportFun (eucl1Pt (-1))| = |x 0 - y 0| := by
    rw [BallBody.innerSupportFun_translate, BallBody.innerSupportFun_translate,
      inner_eucl1_neg_one, inner_eucl1_neg_one, ← abs_neg]
    congr 1; ring
  have hm1 := eq_avg_of_abs_sub_le_half (hdiff1.symm ▸ hx1) (hdiff1.symm ▸ hy1)
  have hm2 := eq_avg_of_abs_sub_le_half (hdiff2.symm ▸ hx2) (hdiff2.symm ▸ hy2)
  rw [ballBody_eucl1_eq_iff, BallBody.coe_avg, innerSupportFun_add, innerSupportFun_add,
    innerSupportFun_smul_body (by norm_num), innerSupportFun_smul_body (by norm_num),
    innerSupportFun_smul_body (by norm_num), innerSupportFun_smul_body (by norm_num)]
  exact ⟨by linarith, by linarith⟩

/-! ### Counterexample 1: Unit balls ARE $\mathcal{K}^1$-cute in dimension $n = 1$ -/

/-- In dimension $n = 1$, every pair of unit balls $(x + B_2^1, y + B_2^1)$ is
$\mathcal{K}^1$-cute because all compact convex bodies in $\mathbb{R}^1$ are closed intervals
determined by their two endpoints. -/
theorem isKnCute_closedBall_dim_one (x y : Eucl 1) :
    IsKnCute (ConvexBody.closedBall x 1 zero_le_one)
      (ConvexBody.closedBall y 1 zero_le_one) := by
  rw [isKnCute_iff]
  intro M h0 h1
  have hdiff1 : |(ConvexBody.closedBall x 1 zero_le_one).innerSupportFun (eucl1Pt 1) -
      (ConvexBody.closedBall y 1 zero_le_one).innerSupportFun (eucl1Pt 1)| = |x 0 - y 0| := by
    rw [innerSupportFun_closedBall, innerSupportFun_closedBall, inner_eucl1_one, inner_eucl1_one]
    congr 1; ring
  have hdiff2 : |(ConvexBody.closedBall x 1 zero_le_one).innerSupportFun (eucl1Pt (-1)) -
      (ConvexBody.closedBall y 1 zero_le_one).innerSupportFun (eucl1Pt (-1))| = |x 0 - y 0| := by
    rw [innerSupportFun_closedBall, innerSupportFun_closedBall, inner_eucl1_neg_one,
      inner_eucl1_neg_one, ← abs_neg]
    congr 1; ring
  have hd : dist (ConvexBody.closedBall x 1 zero_le_one)
      (ConvexBody.closedBall y 1 zero_le_one) = |x 0 - y 0| := by
    rw [dist_convexBody_eucl1, hdiff1, hdiff2, max_self]
  rw [hd, dist_convexBody_eucl1] at h0 h1
  have hx1 : |(ConvexBody.closedBall x 1 zero_le_one).innerSupportFun (eucl1Pt 1) -
      M.innerSupportFun (eucl1Pt 1)| ≤ (1 / 2 : ℝ) * |x 0 - y 0| :=
    (le_max_left _ _).trans_eq h0
  have hy1 : |(ConvexBody.closedBall y 1 zero_le_one).innerSupportFun (eucl1Pt 1) -
      M.innerSupportFun (eucl1Pt 1)| ≤ (1 / 2 : ℝ) * |x 0 - y 0| :=
    (le_max_left _ _).trans_eq h1
  have hx2 : |(ConvexBody.closedBall x 1 zero_le_one).innerSupportFun (eucl1Pt (-1)) -
      M.innerSupportFun (eucl1Pt (-1))| ≤ (1 / 2 : ℝ) * |x 0 - y 0| :=
    (le_max_right _ _).trans_eq h0
  have hy2 : |(ConvexBody.closedBall y 1 zero_le_one).innerSupportFun (eucl1Pt (-1)) -
      M.innerSupportFun (eucl1Pt (-1))| ≤ (1 / 2 : ℝ) * |x 0 - y 0| :=
    (le_max_right _ _).trans_eq h1
  have hm1 := eq_avg_of_abs_sub_le_half (hdiff1.symm ▸ hx1) (hdiff1.symm ▸ hy1)
  have hm2 := eq_avg_of_abs_sub_le_half (hdiff2.symm ▸ hx2) (hdiff2.symm ▸ hy2)
  rw [convexBody_eucl1_eq_iff, innerSupportFun_add, innerSupportFun_add,
    innerSupportFun_smul_body (by norm_num), innerSupportFun_smul_body (by norm_num),
    innerSupportFun_smul_body (by norm_num), innerSupportFun_smul_body (by norm_num)]
  exact ⟨by linarith, by linarith⟩

/-- Explicit witness in dimension $n = 1$ of distinct centers $x \neq y$ whose closed unit balls
form a $\mathcal{K}^1$-cute pair, showing that `2 ≤ n` is needed in `not_isKnCute_closedBall`. -/
theorem exists_dim_one_ne_isKnCute_closedBall :
    ∃ x y : Eucl 1, x ≠ y ∧
      IsKnCute (ConvexBody.closedBall x 1 zero_le_one) (ConvexBody.closedBall y 1 zero_le_one) :=
  ⟨eucl1Pt 0, eucl1Pt 2, fun h ↦ by linarith [eucl1Pt_injective h],
    isKnCute_closedBall_dim_one _ _⟩

/-! ### Counterexample 2: Lens average without equal-shape translates at $n = 1$ -/

/-- Translating a lens preserves `IsLens`. -/
private lemma isLens_translate {n : ℕ} {M : BallBody n} (hM : IsLens M.1) (v : Eucl n) :
    IsLens (M.translate v).1 := by
  obtain ⟨c₁, c₂, hM_eq⟩ := isLens_iff.mp hM
  refine isLens_iff.mpr ⟨c₁ + v, c₂ + v, ?_⟩
  ext y
  change y ∈ (M.translate v).1 ↔ y ∈ Metric.closedBall (c₁ + v) 1 ∩ Metric.closedBall (c₂ + v) 1
  rw [BallBody.mem_translate]
  change y - v ∈ (M.1 : Set (Eucl n)) ↔ _
  rw [hM_eq]
  simp only [mem_inter_iff, Metric.mem_closedBall, dist_eq_norm, sub_add_eq_sub_sub,
    sub_right_comm _ v]

/-- In dimension $n = 1$, $K_0 = -1 + B_2^1 = [-2, 0]$ and $K_1 = \{0\}$ have lens average
$\frac{1}{2}(K_0 + K_1) = [-1, 0] = B_2^1 \cap (-1 + B_2^1)$, yet $(K_0, K_1)$ are not translates
of $\frac{1}{2}(K_0 + K_1)$. -/
theorem counterexample_cor_both_are_lens_dim_one :
    ∃ K₀ K₁ : BallBody 1, IsLens (BallBody.avg K₀ K₁).1 ∧
      ¬ ∃ x₀ : Eucl 1, K₀ = (BallBody.avg K₀ K₁).translate x₀ ∧
        K₁ = (BallBody.avg K₀ K₁).translate (-x₀) := by
  let K₀ : BallBody 1 := BallBody.translatedUnitBall (eucl1Pt (-1))
  let K₁ : BallBody 1 := BallBody.singleton (eucl1Pt 0)
  have hhalf : ‖eucl1Pt (1 / 2 : ℝ)‖ ≤ 1 := by rw [norm_eucl1Pt]; norm_num
  let L : BallBody 1 := (symmLens (eucl1Pt (1 / 2)) hhalf).translate (eucl1Pt (-1 / 2))
  have havg_eq : BallBody.avg K₀ K₁ = L := by
    rw [ballBody_eucl1_eq_iff, BallBody.coe_avg, innerSupportFun_add, innerSupportFun_add,
      innerSupportFun_smul_body (by norm_num), innerSupportFun_smul_body (by norm_num),
      innerSupportFun_smul_body (by norm_num), innerSupportFun_smul_body (by norm_num)]
    obtain ⟨hs1, hs2⟩ := innerSupportFun_symmLens_eucl1 (1 / 2) hhalf
    simp only [K₀, K₁, L, BallBody.val_translatedUnitBall, BallBody.val_singleton,
      innerSupportFun_closedBall, innerSupportFun_singleton_body,
      BallBody.innerSupportFun_translate, hs1, hs2, inner_eucl1Pt, norm_eucl1Pt]
    norm_num
  refine ⟨K₀, K₁, havg_eq ▸ isLens_translate (isLens_symmLens _ _) _, ?_⟩
  rintro ⟨x₀, -, hK₁⟩
  have hcongr1 := congr_arg (fun B : BallBody 1 ↦ B.1.innerSupportFun (eucl1Pt 1)) hK₁
  have hcongr2 := congr_arg (fun B : BallBody 1 ↦ B.1.innerSupportFun (eucl1Pt (-1))) hK₁
  rw [havg_eq] at hcongr1 hcongr2
  obtain ⟨hs1, hs2⟩ := innerSupportFun_symmLens_eucl1 (1 / 2) hhalf
  simp only [K₁, L, BallBody.val_singleton, innerSupportFun_singleton_body,
    BallBody.innerSupportFun_translate, hs1, hs2, inner_neg_left, inner_eucl1_one,
    inner_eucl1_neg_one] at hcongr1 hcongr2
  norm_num at hcongr1 hcongr2
  linarith

/-! ### Counterexample 3: $\mathcal{S}_1$-cute proper lens translates at distance $4$ -/

/-- In dimension $n = 1$, for $x = (1/2)$ ($x \neq 0$, $\|x\| = 1/2 < 1$) and $z = (2)$
($\|z\| = 2 > 1$), the opposite translates $(L + z, L - z)$ of the proper lens
$L = (x + B_2^1) \cap (-x + B_2^1) = [-1/2, 1/2]$ form an $\mathcal{S}_1$-cute pair. -/
theorem counterexample_nocuteles_dim_one :
    ∃ (x z : Eucl 1) (hx : ‖x‖ ≤ 1),
      1 < ‖z‖ ∧ IsSnCute ((symmLens x hx).translate z) ((symmLens x hx).translate (-z)) ∧
        x ≠ 0 ∧ ‖x‖ ≠ 1 := by
  have hx : ‖eucl1Pt (1 / 2 : ℝ)‖ ≤ 1 := by rw [norm_eucl1Pt]; norm_num
  refine ⟨eucl1Pt (1 / 2), eucl1Pt 2, hx, by rw [norm_eucl1Pt]; norm_num,
    isSnCute_translate_self_dim_one _ _ _, ?_, by rw [norm_eucl1Pt]; norm_num⟩
  intro h0
  have := eucl1Pt_injective (h0.trans eucl1Pt_zero.symm)
  norm_num at this

/-- In dimension $n = 1$, there exists an $\mathcal{S}_1$-cute pair $(K_0, K_1)$ at Hausdorff
distance $\delta(K_0, K_1) \ge 4$ such that $K_0$ is neither a singleton nor a translated unit
ball. -/
theorem counterexample_prop7_dim_one :
    ∃ K₀ K₁ : BallBody 1, 4 ≤ dist K₀ K₁ ∧ IsSnCute K₀ K₁ ∧
      (∀ p : Eucl 1, K₀ ≠ BallBody.singleton p) ∧
      (∀ p : Eucl 1, K₀ ≠ BallBody.translatedUnitBall p) := by
  have hx : ‖eucl1Pt (1 / 2 : ℝ)‖ ≤ 1 := by rw [norm_eucl1Pt]; norm_num
  let L : BallBody 1 := symmLens (eucl1Pt (1 / 2)) hx
  let K₀ : BallBody 1 := L.translate (eucl1Pt 2)
  let K₁ : BallBody 1 := L.translate (-eucl1Pt 2)
  have hsum : K₀.1.innerSupportFun (eucl1Pt 1) + K₀.1.innerSupportFun (eucl1Pt (-1)) = 1 := by
    obtain ⟨hs1, hs2⟩ := innerSupportFun_symmLens_eucl1 (1 / 2) hx
    simp only [K₀, L, BallBody.innerSupportFun_translate, hs1, hs2, inner_eucl1Pt]
    norm_num
  refine ⟨K₀, K₁, ?_, isSnCute_translate_self_dim_one _ _ _, ?_, ?_⟩
  · rw [BallBody.dist_translate_self, eucl1Pt_neg, dist_eucl1Pt]
    norm_num
  · intro p hp
    have h0 := (ballBody_eucl1_eq_singleton_iff K₀).mp ⟨p, hp⟩
    linarith
  · intro p hp
    have h2 := (ballBody_eucl1_eq_translatedUnitBall_iff K₀).mp ⟨p, hp⟩
    linarith

/-! ### Planar coordinate helpers and counterexamples in dimension $n = 2$ -/

/-- Two-coordinate vector constructor $(a, b) \in \mathrm{Eucl}\ 2$. -/
private noncomputable def vec2 (a b : ℝ) : Eucl 2 :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![a, b]

@[simp]
private lemma vec2_zero (a b : ℝ) : vec2 a b 0 = a := rfl

@[simp]
private lemma vec2_one (a b : ℝ) : vec2 a b 1 = b := rfl

private lemma eq_vec2 (v : Eucl 2) : v = vec2 (v 0) (v 1) := by
  ext i
  fin_cases i <;> rfl

private lemma vec2_add (a₁ b₁ a₂ b₂ : ℝ) :
    vec2 a₁ b₁ + vec2 a₂ b₂ = vec2 (a₁ + a₂) (b₁ + b₂) := by
  ext i
  fin_cases i <;> simp

private lemma vec2_sub (a₁ b₁ a₂ b₂ : ℝ) :
    vec2 a₁ b₁ - vec2 a₂ b₂ = vec2 (a₁ - a₂) (b₁ - b₂) := by
  ext i
  fin_cases i <;> simp

private lemma vec2_neg (a b : ℝ) :
    -vec2 a b = vec2 (-a) (-b) := by
  ext i
  fin_cases i <;> simp

private lemma vec2_smul (c a b : ℝ) :
    c • vec2 a b = vec2 (c * a) (c * b) := by
  ext i
  fin_cases i <;> simp

private lemma inner_vec2 (a₁ b₁ a₂ b₂ : ℝ) :
    inner ℝ (vec2 a₁ b₁) (vec2 a₂ b₂) = a₁ * a₂ + b₁ * b₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [vec2_zero, vec2_one, RCLike.inner_apply, conj_trivial]
  ring

private lemma norm_sq_vec2 (a b : ℝ) :
    ‖vec2 a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_vec2]
  ring

private lemma norm_vec2_eq {a b r : ℝ} (hr : 0 ≤ r) (hsq : a ^ 2 + b ^ 2 = r ^ 2) :
    ‖vec2 a b‖ = r := by
  rw [← sq_eq_sq₀ (norm_nonneg _) hr, norm_sq_vec2, hsq]

private lemma norm_vec2_le {a b r : ℝ} (hr : 0 ≤ r) (hsq : a ^ 2 + b ^ 2 ≤ r ^ 2) :
    ‖vec2 a b‖ ≤ r := by
  rw [← sq_le_sq₀ (norm_nonneg _) hr, norm_sq_vec2]
  exact hsq

/-- Nearest-point distance bound from Hausdorff distance between compact convex bodies. -/
private lemma exists_mem_norm_sub_le_dist {n : ℕ} (A B : ConvexBody (Eucl n)) {p : Eucl n}
    (hp : p ∈ A) :
    ∃ w ∈ B, ‖p - w‖ ≤ dist A B := by
  obtain ⟨w, hw, hdist⟩ := B.isCompact.exists_infDist_eq_dist B.nonempty p
  refine ⟨w, hw, ?_⟩
  rw [← dist_eq_norm, ← hdist, ← ConvexBody.hausdorffDist_coe]
  exact Metric.infDist_le_hausdorffDist_of_mem hp ConvexBody.hausdorffEDist_ne_top

/-- Support function and supporting vertices of the planar lens
$L = \mathrm{symmLens}\ (1/2, 0)$ along the unit directions
$u_1 = (-1/2, \sqrt{3}/2)$ and $-u_1 = (1/2, -\sqrt{3}/2)$. -/
private lemma planar_lens_support_props (hx : ‖vec2 (1 / 2) 0‖ ≤ 1) :
    ‖vec2 (-1 / 2) (Real.sqrt 3 / 2)‖ = 1 ∧
      vec2 0 (Real.sqrt 3 / 2) ∈ (symmLens (vec2 (1 / 2) 0) hx).1 ∧
      vec2 0 (-Real.sqrt 3 / 2) ∈ (symmLens (vec2 (1 / 2) 0) hx).1 ∧
      (symmLens (vec2 (1 / 2) 0) hx).1.innerSupportFun
        (vec2 (-1 / 2) (Real.sqrt 3 / 2)) = 3 / 4 ∧
      (symmLens (vec2 (1 / 2) 0) hx).1.innerSupportFun
        (-vec2 (-1 / 2) (Real.sqrt 3 / 2)) = 3 / 4 ∧
      (symmLens (vec2 (1 / 2) 0) hx).supportPt
        (vec2 (-1 / 2) (Real.sqrt 3 / 2)) = vec2 0 (Real.sqrt 3 / 2) ∧
      (symmLens (vec2 (1 / 2) 0) hx).supportPt
        (-vec2 (-1 / 2) (Real.sqrt 3 / 2)) = vec2 0 (-Real.sqrt 3 / 2) := by
  set x : Eucl 2 := vec2 (1 / 2) 0
  set L : BallBody 2 := symmLens x hx
  set u₁ : Eucl 2 := vec2 (-1 / 2) (Real.sqrt 3 / 2)
  set vTop : Eucl 2 := vec2 0 (Real.sqrt 3 / 2)
  set vBot : Eucl 2 := vec2 0 (-Real.sqrt 3 / 2)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hu₁ : ‖u₁‖ = 1 := norm_vec2_eq zero_le_one (by linear_combination (1 / 4 : ℝ) * hs3)
  have hneg_u₁ : ‖-u₁‖ = 1 := by simpa using hu₁
  have hvTop_mem : vTop ∈ L.1 := by
    change vTop ∈ (L.1 : Set (Eucl 2))
    rw [coe_symmLens, mem_inter_iff, Metric.mem_closedBall, Metric.mem_closedBall,
      dist_eq_norm, dist_eq_norm]
    refine ⟨?_, ?_⟩
    · rw [show vTop - x = vec2 (-1 / 2) (Real.sqrt 3 / 2) by
        simp only [vTop, x, vec2_sub]; congr 1 <;> ring]
      exact norm_vec2_le zero_le_one (by linear_combination (1 / 4 : ℝ) * hs3)
    · rw [show vTop - -x = vec2 (1 / 2) (Real.sqrt 3 / 2) by
        simp only [vTop, x, vec2_neg, vec2_sub]; congr 1 <;> ring]
      exact norm_vec2_le zero_le_one (by linear_combination (1 / 4 : ℝ) * hs3)
  have hvBot_mem : vBot ∈ L.1 := by
    change vBot ∈ (L.1 : Set (Eucl 2))
    rw [coe_symmLens, mem_inter_iff, Metric.mem_closedBall, Metric.mem_closedBall,
      dist_eq_norm, dist_eq_norm]
    refine ⟨?_, ?_⟩
    · rw [show vBot - x = vec2 (-1 / 2) (-Real.sqrt 3 / 2) by
        simp only [vBot, x, vec2_sub]; congr 1 <;> ring]
      exact norm_vec2_le zero_le_one (by linear_combination (1 / 4 : ℝ) * hs3)
    · rw [show vBot - -x = vec2 (1 / 2) (-Real.sqrt 3 / 2) by
        simp only [vBot, x, vec2_neg, vec2_sub]; congr 1 <;> ring]
      exact norm_vec2_le zero_le_one (by linear_combination (1 / 4 : ℝ) * hs3)
  have hvTop_inner : inner ℝ vTop u₁ = 3 / 4 := by
    simp only [vTop, u₁, inner_vec2]
    linear_combination (1 / 4 : ℝ) * hs3
  have hvBot_inner : inner ℝ vBot (-u₁) = 3 / 4 := by
    simp only [vBot, u₁, vec2_neg, inner_vec2]
    linear_combination (1 / 4 : ℝ) * hs3
  have hsup_pos : L.1.innerSupportFun u₁ = 3 / 4 := by
    refine le_antisymm ?_ (hvTop_inner ▸ L.1.inner_le_innerSupportFun u₁ hvTop_mem)
    refine L.1.innerSupportFun_le_iff.mpr fun q hq ↦ ?_
    have hq_mem : q ∈ Metric.closedBall x 1 ∩ Metric.closedBall (-x) 1 := by
      change q ∈ (L.1 : Set (Eucl 2)) at hq
      rwa [coe_symmLens] at hq
    have hqx : ‖q - x‖ ≤ 1 := by simpa [dist_eq_norm] using hq_mem.1
    have hcs : inner ℝ (q - x) u₁ ≤ 1 := by
      calc inner ℝ (q - x) u₁ ≤ ‖q - x‖ * ‖u₁‖ := real_inner_le_norm _ _
        _ ≤ 1 * 1 := mul_le_mul hqx hu₁.le (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hx_inner : inner ℝ x u₁ = -1 / 4 := by simp [x, u₁, inner_vec2]; norm_num
    have hdecomp : inner ℝ q u₁ = inner ℝ (q - x) u₁ + inner ℝ x u₁ := by
      rw [inner_sub_left, sub_add_cancel]
    linarith
  have hsup_neg : L.1.innerSupportFun (-u₁) = 3 / 4 := by
    refine le_antisymm ?_ (hvBot_inner ▸ L.1.inner_le_innerSupportFun (-u₁) hvBot_mem)
    refine L.1.innerSupportFun_le_iff.mpr fun q hq ↦ ?_
    have hq_mem : q ∈ Metric.closedBall x 1 ∩ Metric.closedBall (-x) 1 := by
      change q ∈ (L.1 : Set (Eucl 2)) at hq
      rwa [coe_symmLens] at hq
    have hqx : ‖q - (-x)‖ ≤ 1 := by simpa [dist_eq_norm] using hq_mem.2
    have hcs : inner ℝ (q - (-x)) (-u₁) ≤ 1 := by
      calc inner ℝ (q - (-x)) (-u₁) ≤ ‖q - (-x)‖ * ‖-u₁‖ := real_inner_le_norm _ _
        _ ≤ 1 * 1 := mul_le_mul hqx hneg_u₁.le (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hx_inner : inner ℝ (-x) (-u₁) = -1 / 4 := by
      simp [x, u₁, vec2_neg, inner_vec2]; norm_num
    have hdecomp : inner ℝ q (-u₁) = inner ℝ (q - (-x)) (-u₁) + inner ℝ (-x) (-u₁) := by
      rw [inner_sub_left, sub_add_cancel]
    linarith
  exact ⟨hu₁, hvTop_mem, hvBot_mem, hsup_pos, hsup_neg,
    (L.eq_supportPt_of_inner_eq hu₁ hvTop_mem (hvTop_inner.trans hsup_pos.symm)).symm,
    (L.eq_supportPt_of_inner_eq hneg_u₁ hvBot_mem (hvBot_inner.trans hsup_neg.symm)).symm⟩

/-- In `Eucl 2`, for $x = (1/2, 0)$ ($x \neq 0$, $\|x\| < 1$), $z = (-1, \sqrt{3})$
($\|z\| = 2 > 1$), and $y = x_L(z / \|z\|) = (0, \sqrt{3}/2)$, the planar intersection
$P = \overline{B}(-y + z, \|z\|) \cap \overline{B}(y - z, \|z\|)$ contains opposite points at
distance $\sqrt{7} > 2$ and hence is not the underlying set of any ball-body in `BallBody 2`. -/
theorem not_isBallBody_planar_candidate_P :
    ∃ (x z : Eucl 2) (hx : ‖x‖ ≤ 1), x ≠ 0 ∧ ‖x‖ < 1 ∧ 1 < ‖z‖ ∧
      (let y := (symmLens x hx).supportPt (‖z‖⁻¹ • z)
       ¬ ∃ B : BallBody 2,
         (B.1 : Set (Eucl 2)) =
           Metric.closedBall (-y + z) ‖z‖ ∩ Metric.closedBall (y - z) ‖z‖) := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let x : Eucl 2 := vec2 (1 / 2) 0
  let z : Eucl 2 := vec2 (-1) (Real.sqrt 3)
  have hx_norm : ‖x‖ = 1 / 2 := norm_vec2_eq (by norm_num) (by norm_num)
  have hx : ‖x‖ ≤ 1 := by linarith
  have hz_norm : ‖z‖ = 2 := norm_vec2_eq (by norm_num) (by linear_combination hs3)
  refine ⟨x, z, hx, ?_, by linarith, by linarith, ?_⟩
  · intro h0
    have : ‖x‖ = 0 := by simp [h0]
    linarith
  · dsimp only
    obtain ⟨_, _, _, _, _, hpt_top, _⟩ := planar_lens_support_props hx
    have hunit : ‖z‖⁻¹ • z = vec2 (-1 / 2) (Real.sqrt 3 / 2) := by
      rw [hz_norm]
      simp only [z, vec2_smul]
      congr 1 <;> ring
    have hy_eq : (symmLens x hx).supportPt (‖z‖⁻¹ • z) = vec2 0 (Real.sqrt 3 / 2) := by
      rw [hunit]
      exact hpt_top
    rintro ⟨B, hB⟩
    let p₁ : Eucl 2 := vec2 (Real.sqrt 3 / 2) 1
    let p₂ : Eucl 2 := vec2 (-Real.sqrt 3 / 2) (-1)
    have hp₁_mem : p₁ ∈ (B.1 : Set (Eucl 2)) := by
      rw [hB, hy_eq, hz_norm, mem_inter_iff, Metric.mem_closedBall, Metric.mem_closedBall,
        dist_eq_norm, dist_eq_norm]
      refine ⟨?_, ?_⟩
      · rw [show p₁ - (-vec2 0 (Real.sqrt 3 / 2) + z) =
            vec2 (Real.sqrt 3 / 2 + 1) (1 - Real.sqrt 3 / 2) by
            simp only [p₁, z, vec2_neg, vec2_add, vec2_sub]; congr 1 <;> ring]
        refine norm_vec2_le (by norm_num) ?_
        have hcalc : (Real.sqrt 3 / 2 + 1) ^ 2 + (1 - Real.sqrt 3 / 2) ^ 2 = 7 / 2 := by
          linear_combination (1 / 2 : ℝ) * hs3
        linarith
      · rw [show p₁ - (vec2 0 (Real.sqrt 3 / 2) - z) =
            vec2 (Real.sqrt 3 / 2 - 1) (1 + Real.sqrt 3 / 2) by
            simp only [p₁, z, vec2_sub]; congr 1 <;> ring]
        refine norm_vec2_le (by norm_num) ?_
        have hcalc : (Real.sqrt 3 / 2 - 1) ^ 2 + (1 + Real.sqrt 3 / 2) ^ 2 = 7 / 2 := by
          linear_combination (1 / 2 : ℝ) * hs3
        linarith
    have hp₂_mem : p₂ ∈ (B.1 : Set (Eucl 2)) := by
      rw [hB, hy_eq, hz_norm, mem_inter_iff, Metric.mem_closedBall, Metric.mem_closedBall,
        dist_eq_norm, dist_eq_norm]
      refine ⟨?_, ?_⟩
      · rw [show p₂ - (-vec2 0 (Real.sqrt 3 / 2) + z) =
            vec2 (-Real.sqrt 3 / 2 + 1) (-1 - Real.sqrt 3 / 2) by
            simp only [p₂, z, vec2_neg, vec2_add, vec2_sub]; congr 1 <;> ring]
        refine norm_vec2_le (by norm_num) ?_
        have hcalc : (-Real.sqrt 3 / 2 + 1) ^ 2 + (-1 - Real.sqrt 3 / 2) ^ 2 = 7 / 2 := by
          linear_combination (1 / 2 : ℝ) * hs3
        linarith
      · rw [show p₂ - (vec2 0 (Real.sqrt 3 / 2) - z) =
            vec2 (-Real.sqrt 3 / 2 - 1) (-1 + Real.sqrt 3 / 2) by
            simp only [p₂, z, vec2_sub]; congr 1 <;> ring]
        refine norm_vec2_le (by norm_num) ?_
        have hcalc : (-Real.sqrt 3 / 2 - 1) ^ 2 + (-1 + Real.sqrt 3 / 2) ^ 2 = 7 / 2 := by
          linear_combination (1 / 2 : ℝ) * hs3
        linarith
    obtain ⟨c, hc⟩ := B.cDual.1.nonempty
    have hc_set : c ∈ cDualSet (B.1 : Set (Eucl 2)) := by
      change c ∈ (B.cDual.1 : Set (Eucl 2)) at hc
      rwa [BallBody.coe_cDual] at hc
    have hd1 : dist p₁ c ≤ 1 := mem_cDualSet.mp hc_set p₁ hp₁_mem
    have hd2 : dist p₂ c ≤ 1 := mem_cDualSet.mp hc_set p₂ hp₂_mem
    have hd12 : ‖p₁ - p₂‖ ≤ 2 := by
      rw [← dist_eq_norm]
      calc dist p₁ p₂ ≤ dist p₁ c + dist c p₂ := dist_triangle _ _ _
        _ = dist p₁ c + dist p₂ c := by rw [dist_comm c p₂]
        _ ≤ 1 + 1 := add_le_add hd1 hd2
        _ = 2 := by norm_num
    have hsq_le : ‖p₁ - p₂‖ ^ 2 ≤ 4 := by
      rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)] at hd12
      linarith
    have hsq_eq : ‖p₁ - p₂‖ ^ 2 = 7 := by
      rw [show p₁ - p₂ = vec2 (Real.sqrt 3) 2 by
        simp only [p₁, p₂, vec2_sub]; congr 1 <;> ring, norm_sq_vec2]
      linear_combination hs3
    linarith

private lemma dist_vec2_sq_le_one {u : Eucl 2} {a b : ℝ} (h : dist u (vec2 a b) ≤ 1) :
    (u 0 - a) ^ 2 + (u 1 - b) ^ 2 ≤ 1 := by
  rw [dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) zero_le_one, one_pow] at h
  conv_lhs at h => rw [eq_vec2 u]
  rwa [vec2_sub, norm_sq_vec2] at h

private lemma planar_dual_lens_ineq {c₁ c₂ w₁ w₂ : ℝ}
    (hct : (c₁ - 0) ^ 2 + (c₂ - Real.sqrt 3 / 2) ^ 2 ≤ 1)
    (hcb : (c₁ - 0) ^ 2 + (c₂ - (-Real.sqrt 3 / 2)) ^ 2 ≤ 1)
    (hwx : (w₁ - 1 / 2) ^ 2 + (w₂ - 0) ^ 2 ≤ 1)
    (hwnx : (w₁ - (-1 / 2)) ^ 2 + (w₂ - 0) ^ 2 ≤ 1) :
    (w₁ - c₁) ^ 2 + (w₂ - c₂) ^ 2 ≤ 1 ^ 2 := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hc_top : c₁ ^ 2 + c₂ ^ 2 - Real.sqrt 3 * c₂ ≤ 1 / 4 := by
    have hexp : (c₁ - 0) ^ 2 + (c₂ - Real.sqrt 3 / 2) ^ 2 =
        c₁ ^ 2 + c₂ ^ 2 - Real.sqrt 3 * c₂ + 3 / 4 := by
      linear_combination (1 / 4 : ℝ) * hs3
    linarith [hct, hexp]
  have hc_bot : c₁ ^ 2 + c₂ ^ 2 + Real.sqrt 3 * c₂ ≤ 1 / 4 := by
    have hexp : (c₁ - 0) ^ 2 + (c₂ - (-Real.sqrt 3 / 2)) ^ 2 =
        c₁ ^ 2 + c₂ ^ 2 + Real.sqrt 3 * c₂ + 3 / 4 := by
      linear_combination (1 / 4 : ℝ) * hs3
    linarith [hcb, hexp]
  have hw_pos : w₁ ^ 2 + w₂ ^ 2 - w₁ ≤ 3 / 4 := by linarith [hwx]
  have hw_neg : w₁ ^ 2 + w₂ ^ 2 + w₁ ≤ 3 / 4 := by linarith [hwnx]
  have hc₁_abs : |c₁| ≤ 1 / 2 := by
    rw [← sq_le_sq₀ (abs_nonneg _) (by norm_num), sq_abs]
    linarith [sq_nonneg c₂, hc_top, hc_bot]
  obtain ⟨hc₁_lo, hc₁_hi⟩ := abs_le.mp hc₁_abs
  have hw₂_abs : |w₂| ≤ Real.sqrt 3 / 2 := by
    rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs]
    have hs_q : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by linear_combination (1 / 4 : ℝ) * hs3
    linarith [sq_nonneg w₁, hw_pos, hw_neg, hs_q]
  obtain ⟨hw₂_lo, hw₂_hi⟩ := abs_le.mp hw₂_abs
  have hw_part : w₁ ^ 2 + w₂ ^ 2 - 2 * w₁ * c₁ ≤ 3 / 4 := by
    rcases le_total 0 w₁ with hw₁_sign | hw₁_sign
    · have hprod : 0 ≤ w₁ * (1 + 2 * c₁) := mul_nonneg hw₁_sign (by linarith [hc₁_lo])
      have hexp : w₁ * (1 + 2 * c₁) = w₁ + 2 * w₁ * c₁ := by ring
      linarith [hw_neg, hprod, hexp]
    · have hprod : 0 ≤ (-w₁) * (1 - 2 * c₁) :=
        mul_nonneg (by linarith [hw₁_sign]) (by linarith [hc₁_hi])
      have hexp : (-w₁) * (1 - 2 * c₁) = -w₁ + 2 * w₁ * c₁ := by ring
      linarith [hw_pos, hprod, hexp]
  have hc_part : c₁ ^ 2 + c₂ ^ 2 - 2 * w₂ * c₂ ≤ 1 / 4 := by
    rcases le_total 0 c₂ with hc₂_sign | hc₂_sign
    · have hprod : 0 ≤ c₂ * (Real.sqrt 3 + 2 * w₂) :=
        mul_nonneg hc₂_sign (by linarith [hw₂_lo])
      have hexp : c₂ * (Real.sqrt 3 + 2 * w₂) = Real.sqrt 3 * c₂ + 2 * w₂ * c₂ := by ring
      linarith [hc_bot, hprod, hexp]
    · have hprod : 0 ≤ (-c₂) * (Real.sqrt 3 - 2 * w₂) :=
        mul_nonneg (by linarith [hc₂_sign]) (by linarith [hw₂_hi])
      have hexp : (-c₂) * (Real.sqrt 3 - 2 * w₂) = -Real.sqrt 3 * c₂ + 2 * w₂ * c₂ := by ring
      linarith [hc_top, hprod, hexp]
  have hgoal_exp : (w₁ - c₁) ^ 2 + (w₂ - c₂) ^ 2 =
      (w₁ ^ 2 + w₂ ^ 2 - 2 * w₁ * c₁) + (c₁ ^ 2 + c₂ ^ 2 - 2 * w₂ * c₂) := by ring
  linarith [hw_part, hc_part, hgoal_exp]

/-- Core 2D cuteness proof: for $x = (1/2, 0)$ and $z = (-1, \sqrt{3})$ in `Eucl 2`, the
opposite lens translates $(L + z, L - z)$ form an $\mathcal{S}_2$-cute pair. -/
private lemma isSnCute_planar_symmLens_witness (hx : ‖vec2 (1 / 2) 0‖ ≤ 1) :
    IsSnCute ((symmLens (vec2 (1 / 2) 0) hx).translate (vec2 (-1) (Real.sqrt 3)))
      ((symmLens (vec2 (1 / 2) 0) hx).translate (-vec2 (-1) (Real.sqrt 3))) := by
  have hprops := planar_lens_support_props hx
  set x : Eucl 2 := vec2 (1 / 2) 0
  set z : Eucl 2 := vec2 (-1) (Real.sqrt 3)
  set L : BallBody 2 := symmLens x hx
  set u₁ : Eucl 2 := vec2 (-1 / 2) (Real.sqrt 3 / 2)
  set vTop : Eucl 2 := vec2 0 (Real.sqrt 3 / 2)
  set vBot : Eucl 2 := vec2 0 (-Real.sqrt 3 / 2)
  obtain ⟨hu₁, _, _, hL_pos, hL_neg, hpt_top, hpt_bot⟩ := hprops
  have hneg_u₁ : ‖-u₁‖ = 1 := by simpa using hu₁
  have hz_eq : z = (2 : ℝ) • u₁ := by
    simp only [z, u₁, vec2_smul]
    congr 1 <;> ring
  have hd_K : dist (L.translate z) (L.translate (-z)) = 4 := by
    rw [BallBody.dist_translate_self, dist_eq_norm,
      show z - -z = (4 : ℝ) • u₁ by rw [hz_eq]; module, norm_smul, hu₁]
    norm_num
  rw [isSnCute_iff]
  intro M h0 h1
  rw [hd_K] at h0 h1
  norm_num at h0 h1
  rw [L.avg_translate_sub z]
  -- Step 1: Pin `M.1.innerSupportFun` along `u₁` and `-u₁` to `3 / 4`.
  have hzu₁ : inner ℝ z u₁ = 2 := by
    rw [hz_eq, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hu₁]; norm_num
  have hM_pos : M.1.innerSupportFun u₁ = 3 / 4 := by
    have hb0 := (abs_innerSupportFun_sub_le_dist (L.translate z).1 M.1 hu₁.le).trans_eq h0
    have hb1 := (abs_innerSupportFun_sub_le_dist (L.translate (-z)).1 M.1 hu₁.le).trans_eq h1
    rw [BallBody.innerSupportFun_translate, hL_pos, hzu₁] at hb0
    rw [BallBody.innerSupportFun_translate, hL_pos, inner_neg_left, hzu₁] at hb1
    rw [abs_le] at hb0 hb1
    linarith
  have hM_neg : M.1.innerSupportFun (-u₁) = 3 / 4 := by
    have hb0 := (abs_innerSupportFun_sub_le_dist (L.translate z).1 M.1 hneg_u₁.le).trans_eq h0
    have hb1 := (abs_innerSupportFun_sub_le_dist (L.translate (-z)).1 M.1 hneg_u₁.le).trans_eq h1
    rw [BallBody.innerSupportFun_translate, hL_neg, inner_neg_right, hzu₁] at hb0
    rw [BallBody.innerSupportFun_translate, hL_neg, inner_neg_left, inner_neg_right,
      neg_neg, hzu₁] at hb1
    rw [abs_le] at hb0 hb1
    linarith
  -- Step 2: Pin the supporting points `p = M.supportPt u₁ = vTop` and
  -- `q = M.supportPt (-u₁) = vBot` via nearest points in `L - z` and `L + z`.
  set p : Eucl 2 := M.supportPt u₁
  set q : Eucl 2 := M.supportPt (-u₁)
  have hp_eq : p = vTop := by
    obtain ⟨w₁, hw₁, hpw₁⟩ := exists_mem_norm_sub_le_dist M.1 (L.translate (-z)).1
      (M.supportPt_mem hu₁)
    rw [dist_comm] at h1
    have hpw_le : ‖p - w₁‖ ≤ 2 := hpw₁.trans_eq h1
    set a : Eucl 2 := w₁ - (-z)
    have ha_mem : a ∈ L.1 := BallBody.mem_translate.mp hw₁
    have ha_inner : inner ℝ a u₁ ≤ 3 / 4 := hL_pos ▸ L.1.inner_le_innerSupportFun u₁ ha_mem
    have hp_inner : inner ℝ p u₁ = 3 / 4 := (M.inner_supportPt hu₁).trans hM_pos
    have hrew_pw : p - w₁ = (p + z) - a := by simp only [a]; abel
    rw [hrew_pw, ← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)] at hpw_le
    have hpa_rew : p - a = ((p + z) - a) - (2 : ℝ) • u₁ := by rw [hz_eq]; abel
    have hpza_inner : inner ℝ ((p + z) - a) u₁ = 11 / 4 - inner ℝ a u₁ := by
      rw [inner_sub_left, inner_add_left, hp_inner, hzu₁]; ring
    have hpa_sq : ‖p - a‖ ^ 2 ≤ 4 * (inner ℝ a u₁ - 3 / 4) := by
      rw [hpa_rew, norm_sub_sq_real, inner_smul_right, norm_smul, hu₁, hpza_inner]
      norm_num at hpw_le ⊢
      linarith
    have ha_eq_inner : inner ℝ a u₁ = 3 / 4 := by linarith [sq_nonneg ‖p - a‖]
    have hpa_zero : p - a = 0 := by
      refine norm_le_zero_iff.mp ?_
      rw [← sq_le_sq₀ (norm_nonneg _) le_rfl]
      linarith
    have ha_eq : a = vTop :=
      (L.eq_supportPt_of_inner_eq hu₁ ha_mem (ha_eq_inner.trans hL_pos.symm)).trans hpt_top
    exact (sub_eq_zero.mp hpa_zero).trans ha_eq
  have hq_eq : q = vBot := by
    obtain ⟨w₀, hw₀, hqw₀⟩ := exists_mem_norm_sub_le_dist M.1 (L.translate z).1
      (M.supportPt_mem hneg_u₁)
    rw [dist_comm] at h0
    have hqw_le : ‖q - w₀‖ ≤ 2 := hqw₀.trans_eq h0
    set b : Eucl 2 := w₀ - z
    have hb_mem : b ∈ L.1 := BallBody.mem_translate.mp hw₀
    have hb_inner : inner ℝ b (-u₁) ≤ 3 / 4 :=
      hL_neg ▸ L.1.inner_le_innerSupportFun (-u₁) hb_mem
    have hq_inner : inner ℝ q (-u₁) = 3 / 4 := (M.inner_supportPt hneg_u₁).trans hM_neg
    have hrew_qw : q - w₀ = (q - z) - b := by simp only [b]; abel
    rw [hrew_qw, ← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)] at hqw_le
    have hqb_rew : q - b = ((q - z) - b) - (2 : ℝ) • (-u₁) := by rw [hz_eq]; module
    have hqzb_inner : inner ℝ ((q - z) - b) (-u₁) = 11 / 4 - inner ℝ b (-u₁) := by
      rw [inner_sub_left, inner_sub_left, hq_inner, inner_neg_right, hzu₁]; ring
    have hqb_sq : ‖q - b‖ ^ 2 ≤ 4 * (inner ℝ b (-u₁) - 3 / 4) := by
      rw [hqb_rew, norm_sub_sq_real, inner_smul_right, norm_smul, hneg_u₁, hqzb_inner]
      norm_num at hqw_le ⊢
      linarith
    have hb_eq_inner : inner ℝ b (-u₁) = 3 / 4 := by linarith [sq_nonneg ‖q - b‖]
    have hqb_zero : q - b = 0 := by
      refine norm_le_zero_iff.mp ?_
      rw [← sq_le_sq₀ (norm_nonneg _) le_rfl]
      linarith
    have hb_eq : b = vBot :=
      (L.eq_supportPt_of_inner_eq hneg_u₁ hb_mem (hb_eq_inner.trans hL_neg.symm)).trans hpt_bot
    exact (sub_eq_zero.mp hqb_zero).trans hb_eq
  -- Step 3: Both `x` and `-x` lie in `M.cDual`, giving `M ⊆ L`; conversely, `vTop, vBot ∈ M`
  -- forces every `c ∈ M.cDual` to lie in `B(vTop, 1) ∩ B(vBot, 1)`, which in `ℝ^2` equals `L^c`,
  -- giving `L ⊆ M`.
  have hx_cDual : x ∈ (M.cDual.1 : Set (Eucl 2)) := by
    have hc : p - u₁ ∈ (M.cDual.1 : Set (Eucl 2)) := M.supportPt_sub_mem_cDual hu₁
    have hrew : p - u₁ = x := by
      rw [hp_eq]
      simp only [vTop, u₁, x, vec2_sub]
      congr 1 <;> ring
    rwa [hrew] at hc
  have hnx_cDual : -x ∈ (M.cDual.1 : Set (Eucl 2)) := by
    have hc : q - (-u₁) ∈ (M.cDual.1 : Set (Eucl 2)) := M.supportPt_sub_mem_cDual hneg_u₁
    have hrew : q - (-u₁) = -x := by
      rw [hq_eq]
      simp only [vBot, u₁, x, vec2_neg, vec2_sub]
      congr 1 <;> ring
    rwa [hrew] at hc
  have hvTop_M : vTop ∈ (M.1 : Set (Eucl 2)) := hp_eq ▸ M.supportPt_mem hu₁
  have hvBot_M : vBot ∈ (M.1 : Set (Eucl 2)) := hq_eq ▸ M.supportPt_mem hneg_u₁
  have hcc : (M.1 : Set (Eucl 2)) = cDualSet (M.cDual.1 : Set (Eucl 2)) := by
    rw [BallBody.coe_cDual]
    exact ((isBallBody_iff_cDualSet M.1).mp M.2).2
  apply BallBody.ext
  ext w
  rw [show (L.1 : Set (Eucl 2)) = Metric.closedBall x 1 ∩ Metric.closedBall (-x) 1 from
    coe_symmLens x hx, mem_inter_iff, Metric.mem_closedBall, Metric.mem_closedBall]
  refine ⟨fun hw ↦ ?_, fun ⟨hw1, hw2⟩ ↦ ?_⟩
  · have hw_cc : w ∈ cDualSet (M.cDual.1 : Set (Eucl 2)) := hcc ▸ hw
    have hd1 : dist w x ≤ 1 := by
      rw [dist_comm]
      exact mem_cDualSet.mp hw_cc x hx_cDual
    have hd2 : dist w (-x) ≤ 1 := by
      rw [dist_comm]
      exact mem_cDualSet.mp hw_cc (-x) hnx_cDual
    exact ⟨hd1, hd2⟩
  · rw [hcc, mem_cDualSet]
    intro c hc
    have hc_set : c ∈ cDualSet (M.1 : Set (Eucl 2)) := by
      rwa [BallBody.coe_cDual] at hc
    have hct : (c 0 - 0) ^ 2 + (c 1 - Real.sqrt 3 / 2) ^ 2 ≤ 1 := by
      have hd : dist c vTop ≤ 1 := by
        rw [dist_comm]
        exact mem_cDualSet.mp hc_set vTop hvTop_M
      exact dist_vec2_sq_le_one hd
    have hcb : (c 0 - 0) ^ 2 + (c 1 - (-Real.sqrt 3 / 2)) ^ 2 ≤ 1 := by
      have hd : dist c vBot ≤ 1 := by
        rw [dist_comm]
        exact mem_cDualSet.mp hc_set vBot hvBot_M
      exact dist_vec2_sq_le_one hd
    have hwx : (w 0 - 1 / 2) ^ 2 + (w 1 - 0) ^ 2 ≤ 1 := dist_vec2_sq_le_one hw1
    have hwnx : (w 0 - (-1 / 2)) ^ 2 + (w 1 - 0) ^ 2 ≤ 1 := by
      have hw2' : dist w (vec2 (-1 / 2) 0) ≤ 1 := by
        rwa [show -x = vec2 (-1 / 2) 0 by simp only [x, vec2_neg]; congr 1 <;> ring] at hw2
      exact dist_vec2_sq_le_one hw2'
    rw [dist_comm, dist_eq_norm]
    have hsub : w - c = vec2 (w 0 - c 0) (w 1 - c 1) := by
      conv_lhs => rw [eq_vec2 w, eq_vec2 c]
      exact vec2_sub _ _ _ _
    rw [hsub]
    exact norm_vec2_le zero_le_one (planar_dual_lens_ineq hct hcb hwx hwnx)

/-- In dimension $n = 2$, for $x = (1/2, 0)$ ($x \neq 0$, $\|x\| = 1/2 \neq 1$) and
$z = (-1, \sqrt{3})$ ($\|z\| = 2 > 1$), the opposite lens translates $(L + z, L - z)$ form an
$\mathcal{S}_2$-cute pair. -/
theorem counterexample_nocuteles_dim_two :
    ∃ (x z : Eucl 2) (hx : ‖x‖ ≤ 1),
      1 < ‖z‖ ∧ IsSnCute ((symmLens x hx).translate z) ((symmLens x hx).translate (-z)) ∧
        x ≠ 0 ∧ ‖x‖ ≠ 1 := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let x : Eucl 2 := vec2 (1 / 2) 0
  let z : Eucl 2 := vec2 (-1) (Real.sqrt 3)
  have hx_norm : ‖x‖ = 1 / 2 := norm_vec2_eq (by norm_num) (by norm_num)
  have hx : ‖x‖ ≤ 1 := by linarith
  have hz_norm : ‖z‖ = 2 := norm_vec2_eq (by norm_num) (by linear_combination hs3)
  refine ⟨x, z, hx, by linarith, isSnCute_planar_symmLens_witness hx, ?_, by linarith⟩
  intro h0
  have : ‖x‖ = 0 := by simp [h0]
  linarith

/-- In dimension $n = 2$, there exists an $\mathcal{S}_2$-cute pair $(K_0, K_1)$ at Hausdorff
distance $\delta(K_0, K_1) \ge 4$ such that $K_0$ is neither a singleton nor a translated unit
ball. -/
theorem counterexample_prop7_dim_two :
    ∃ K₀ K₁ : BallBody 2, 4 ≤ dist K₀ K₁ ∧ IsSnCute K₀ K₁ ∧
      (∀ p : Eucl 2, K₀ ≠ BallBody.singleton p) ∧
      (∀ p : Eucl 2, K₀ ≠ BallBody.translatedUnitBall p) := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hx_norm : ‖vec2 (1 / 2) 0‖ = 1 / 2 := norm_vec2_eq (by norm_num) (by norm_num)
  have hx : ‖vec2 (1 / 2) 0‖ ≤ 1 := by linarith
  obtain ⟨hu₁, _, _, hL_pos, hL_neg, _, _⟩ := planar_lens_support_props hx
  set x : Eucl 2 := vec2 (1 / 2) 0
  set z : Eucl 2 := vec2 (-1) (Real.sqrt 3)
  set u₁ : Eucl 2 := vec2 (-1 / 2) (Real.sqrt 3 / 2)
  set L : BallBody 2 := symmLens x hx
  set K₀ : BallBody 2 := L.translate z
  set K₁ : BallBody 2 := L.translate (-z)
  have hsum : K₀.1.innerSupportFun u₁ + K₀.1.innerSupportFun (-u₁) = 3 / 2 := by
    change (L.translate z).1.innerSupportFun u₁ + (L.translate z).1.innerSupportFun (-u₁) = 3 / 2
    rw [BallBody.innerSupportFun_translate, BallBody.innerSupportFun_translate,
      inner_neg_right, hL_pos, hL_neg]
    ring
  refine ⟨K₀, K₁, ?_, isSnCute_planar_symmLens_witness hx, ?_, ?_⟩
  · rw [BallBody.dist_translate_self, dist_eq_norm,
      show z - -z = vec2 (-2) (2 * Real.sqrt 3) by
        simp only [z, vec2_neg, vec2_sub]; congr 1 <;> ring]
    have hnorm4 : ‖vec2 (-2) (2 * Real.sqrt 3)‖ = 4 :=
      norm_vec2_eq (by norm_num) (by linear_combination 4 * hs3)
    linarith
  · intro p hp
    have h1 := congr_arg (fun B : BallBody 2 ↦
      B.1.innerSupportFun u₁ + B.1.innerSupportFun (-u₁)) hp
    rw [hsum, BallBody.val_singleton, innerSupportFun_singleton_body,
      innerSupportFun_singleton_body, inner_neg_right] at h1
    linarith
  · intro p hp
    have h1 := congr_arg (fun B : BallBody 2 ↦
      B.1.innerSupportFun u₁ + B.1.innerSupportFun (-u₁)) hp
    rw [hsum, BallBody.val_translatedUnitBall, innerSupportFun_closedBall,
      innerSupportFun_closedBall, inner_neg_right, norm_neg, hu₁] at h1
    linarith

end Papers.arxiv_2503_02599
