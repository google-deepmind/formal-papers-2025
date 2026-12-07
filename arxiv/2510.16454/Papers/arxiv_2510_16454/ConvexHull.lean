module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Kucherov, Yakov Nekrich, "Online
   computation of normalized substring complexity", arXiv:2510.16454,
   https://arxiv.org/abs/2510.16454. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Papers.arxiv_2510_16454.OnlineUpdate

import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convex Hull Reduction, Vertical-Shift Invariance, and Upper-Hull Bridges

This module formalizes Section 5.2 (Lemma 5 / `lem3`), the vertical-shift tangent invariance
(Lemma `lemma:shift1`, together with a counterexample to the literal horizontal-shift typo at
`main.tex:426`), and the exact integer upper-chain geometry (`IsUpperChain`, `IsBelowUpperChain`,
tangent slope optimality, bridge-merge correctness, and existence of strict upper bridges) used by
the persistent AVL upper-hull tree in `HullTree.lean`.

## Main definitions

* `Papers.«arxiv-2510.16454».pointSet`: the planar point set
  $\{(k, c_w[k]) \mid 1 \le k \le R(w)\} \subseteq \mathbb{R} \times \mathbb{R}$.
* `Papers.«arxiv-2510.16454».IsUpperTangentFrom`: tangency of a point $p \in \mathrm{conv}(S)$
  maximizing slope from an external query point $q$ strictly to the left of $S$.
* `Papers.«arxiv-2510.16454».verticalShift`: the vertical $d$-shift $(x, y) \mapsto (x, y - d)$.
* `Papers.«arxiv-2510.16454».cross`: exact 2D integer cross product on
  $\mathbb{Z} \times \mathbb{Z}$.
* `Papers.«arxiv-2510.16454».IsUpperChain`, `Papers.«arxiv-2510.16454».IsBelowUpperChain`:
  strictly $x$-increasing concave upper-hull chains and the supporting-line below relation.

## Main results

* `Papers.«arxiv-2510.16454».lemma5_convexHull_tangent`: Lemma 5 (`lem3`) — $\delta(w) = c_w[k']/k'$
  at every tangency point $(k', c_w[k'])$ from the origin to `convexHull ℝ (pointSet w)`, and such
  a tangency point always exists in $[1..R(w)]$.
* `Papers.«arxiv-2510.16454».lemma_shift1_vertical_tangent`: Lemma `lemma:shift1` — vertical
  $d$-shift invariance of tangency points.
* `Papers.«arxiv-2510.16454».shift1_literal_horizontal_typo_false`: counterexample showing the
  literal horizontal shift $(x - d, y)$ written at `main.tex:426` violates Lemma `lemma:shift1`.
* `Papers.«arxiv-2510.16454».IsUpperChain.tangent_maximizes_slope`, `bridge_merge_correct`,
  `exists_strict_bridge`: exact discrete upper-hull tangent optimality and bridge-merge theorems.

## References

* G. Kucherov and Y. Nekrich, *Online computation of normalized substring complexity*,
  arXiv:2510.16454 (2025).
* M. H. Overmars and J. van Leeuwen, *Maintenance of configurations in the plane*,
  J. Comput. System Sci. 23(2):166–204 (1981).
-/

namespace Papers.arxiv_2510_16454

public section

variable {α : Type*}

/-! ### Section 5.2: Lemma 5 (`lem3`) on `convexHull ℝ` -/

/-- The planar point set $\mathcal{P} = \{(k, c_w[k]) \mid 1 \le k \le R(w)\}$ associated with
the truncated substring-count array of `w` (`main.tex:296`). -/
@[expose] def pointSet [DecidableEq α] (w : List α) : Set (ℝ × ℝ) :=
  { p | ∃ k, 1 ≤ k ∧ k ≤ rightBorder w ∧ p = ((k : ℝ), (substrCount w k : ℝ)) }

/-- A point `p ∈ convexHull ℝ S` is an upper tangency point from `q` to `convexHull ℝ S` if
`q.1 < p.1` and every `r ∈ convexHull ℝ S` with `q.1 < r.1` has slope from `q` at most the slope
from `q` to `p`. -/
@[expose] def IsUpperTangentFrom (q : ℝ × ℝ) (S : Set (ℝ × ℝ)) (p : ℝ × ℝ) : Prop :=
  p ∈ convexHull ℝ S ∧ q.1 < p.1 ∧
  ∀ r ∈ convexHull ℝ S, q.1 < r.1 → (r.2 - q.2) / (r.1 - q.1) ≤ (p.2 - q.2) / (p.1 - q.1)

/-- Every point in `convexHull ℝ (pointSet w)` lies in the half-plane `y ≤ δ(w) * x` and has
strictly positive `x`-coordinate. -/
lemma mem_convexHull_pointSet_slope_le [DecidableEq α] (w : List α)
    {r : ℝ × ℝ} (hr : r ∈ convexHull ℝ (pointSet w)) :
    0 < r.1 ∧ r.2 ≤ normSubstrComplexity w * r.1 := by
  have hconv : Convex ℝ { p : ℝ × ℝ | 0 < p.1 ∧ p.2 ≤ normSubstrComplexity w * p.1 } := by
    intro a ha b hb u v hu hv huv
    refine ⟨?_, ?_⟩
    · change 0 < u * a.1 + v * b.1
      have h1 : 0 ≤ u * a.1 := mul_nonneg hu (le_of_lt ha.1)
      have h2 : 0 ≤ v * b.1 := mul_nonneg hv (le_of_lt hb.1)
      by_cases hu0 : u = 0
      · have hv1 : v = 1 := by linarith
        rw [hu0, hv1]; simp [hb.1]
      · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
        linarith [mul_pos hu_pos ha.1]
    · change u * a.2 + v * b.2 ≤ normSubstrComplexity w * (u * a.1 + v * b.1)
      have h1 : u * a.2 ≤ u * (normSubstrComplexity w * a.1) :=
        mul_le_mul_of_nonneg_left ha.2 hu
      have h2 : v * b.2 ≤ v * (normSubstrComplexity w * b.1) :=
        mul_le_mul_of_nonneg_left hb.2 hv
      linarith
  have hsub : pointSet w ⊆ { p : ℝ × ℝ | 0 < p.1 ∧ p.2 ≤ normSubstrComplexity w * p.1 } := by
    rintro p ⟨k, hk1, hkR, rfl⟩
    have hkn : k ≤ w.length := le_trans hkR (rightBorder_le_length w)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    refine ⟨hk_pos, ?_⟩
    have hle := div_le_normSubstrComplexity hk1 hkn
    exact (div_le_iff₀ hk_pos).mp hle
  exact convexHull_min hsub hconv hr

/-- **Lemma 5 (`lem3`)**: For any non-empty word `w`:
1. There exists $k' \in [1..R(w)]$ such that $(k', c_w[k'])$ is a tangency point from $(0, 0)$
   to `convexHull ℝ (pointSet w)`.
2. For *every* $k' \in [1..R(w)]$ such that $(k', c_w[k'])$ is a tangency point from $(0, 0)$
   to `convexHull ℝ (pointSet w)`, $\delta(w) = c_w[k'] / k'$. -/
theorem lemma5_convexHull_tangent [DecidableEq α] (w : List α) (hw : 1 ≤ w.length) :
    (∃ k', 1 ≤ k' ∧ k' ≤ rightBorder w ∧
      IsUpperTangentFrom (0, 0) (pointSet w) ((k' : ℝ), (substrCount w k' : ℝ))) ∧
    (∀ k', 1 ≤ k' → k' ≤ rightBorder w →
      IsUpperTangentFrom (0, 0) (pointSet w) ((k' : ℝ), (substrCount w k' : ℝ)) →
      normSubstrComplexity w = (substrCount w k' : ℝ) / (k' : ℝ)) := by
  obtain ⟨k₀, hk0_max⟩ := exists_isMaxComplexityLen hw
  have hk0_le_L : k₀ ≤ leftBorder w := (corollary_maxComplexityLen_le_leftBorder hk0_max).2
  have hk0_le_R : k₀ ≤ rightBorder w := le_trans hk0_le_L (leftBorder_le_rightBorder w)
  have hk0_pos : 1 ≤ k₀ := hk0_max.1
  have hk0_eq : (substrCount w k₀ : ℝ) / (k₀ : ℝ) = normSubstrComplexity w := hk0_max.2.2
  have hk0_mem : ((k₀ : ℝ), (substrCount w k₀ : ℝ)) ∈ convexHull ℝ (pointSet w) :=
    subset_convexHull ℝ (pointSet w) ⟨k₀, hk0_pos, hk0_le_R, rfl⟩
  constructor
  · refine ⟨k₀, hk0_pos, hk0_le_R, hk0_mem, by positivity, ?_⟩
    intro r hr _
    obtain ⟨hr1, hr2⟩ := mem_convexHull_pointSet_slope_le w hr
    simp only [sub_zero]
    rw [hk0_eq, div_le_iff₀ hr1]
    exact hr2
  · intro k' hk'1 hk'R ⟨_, _, htan⟩
    have hkn : k' ≤ w.length := le_trans hk'R (rightBorder_le_length w)
    have hle : (substrCount w k' : ℝ) / (k' : ℝ) ≤ normSubstrComplexity w :=
      div_le_normSubstrComplexity hk'1 hkn
    have hge : normSubstrComplexity w ≤ (substrCount w k' : ℝ) / (k' : ℝ) := by
      have h := htan ((k₀ : ℝ), (substrCount w k₀ : ℝ)) hk0_mem (by positivity)
      simp only [sub_zero] at h
      rwa [hk0_eq] at h
    exact le_antisymm hge hle

/-! ### Lemma `lemma:shift1`: Vertical Shift Invariance & Disproof of Horizontal Typo -/

/-- The vertical $d$-shift of a planar point set $S$: $(x, y) \mapsto (x, y - d)$. -/
@[expose] def verticalShift (d : ℝ) (S : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  (fun p : ℝ × ℝ => (p.1, p.2 - d)) '' S

private def verticalShiftAffine (d : ℝ) : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) :=
  { toFun := fun p => (p.1, p.2 - d)
    linear := LinearMap.id
    map_vadd' := fun p v => by
      ext <;> simp [sub_eq_add_neg, add_assoc] }

lemma convexHull_verticalShift (d : ℝ) (S : Set (ℝ × ℝ)) :
    convexHull ℝ (verticalShift d S) = verticalShift d (convexHull ℝ S) := by
  exact (AffineMap.image_convexHull (verticalShiftAffine d) S).symm

/-- **Lemma `lemma:shift1` (`main.tex:431-434`)**: Under the vertical $d$-shift
$(x, y) \mapsto (x, y - d)$, the tangent from $q = (\bar x, \bar y)$ to `convexHull ℝ P` passes
through $p = (x, y)$ if and only if the tangent from $q' = (\bar x, \bar y - d)$ to
`convexHull ℝ (verticalShift d P)` passes through $p' = (x, y - d)$. -/
theorem lemma_shift1_vertical_tangent (P : Set (ℝ × ℝ)) (q p : ℝ × ℝ) (d : ℝ) :
    IsUpperTangentFrom q P p ↔
    IsUpperTangentFrom (q.1, q.2 - d) (verticalShift d P) (p.1, p.2 - d) := by
  unfold IsUpperTangentFrom
  rw [convexHull_verticalShift]
  constructor
  · rintro ⟨hp, hqp, hmax⟩
    refine ⟨⟨p, hp, rfl⟩, hqp, ?_⟩
    rintro _ ⟨r, hr, rfl⟩ hqr
    have h := hmax r hr hqr
    simpa [sub_sub_sub_cancel_right] using h
  · rintro ⟨⟨p₀, hp₀, hp₀_eq⟩, hqp, hmax⟩
    have hp_eq : p₀ = p := by
      have hpair : (p₀.1, p₀.2 - d) = (p.1, p.2 - d) := hp₀_eq
      rcases Prod.mk.inj hpair with ⟨h1, h2⟩
      exact Prod.ext h1 (by linarith)
    subst hp_eq
    refine ⟨hp₀, hqp, ?_⟩
    intro r hr hqr
    have h := hmax (r.1, r.2 - d) ⟨r, hr, rfl⟩ hqr
    simpa [sub_sub_sub_cancel_right] using h

/-- The literal horizontal shift $p' = (x - d, y)$ printed at `main.tex:426`. -/
@[expose] def literalHorizontalShift (d : ℝ) (S : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  (fun p : ℝ × ℝ => (p.1 - d, p.2)) '' S

/-- **Counterexample to the literal `main.tex:426` horizontal-shift typo**: if `P'` is defined
by the
literal horizontal shift $(x - d, y)$ from `main.tex:426`, then Lemma `lemma:shift1` is false —
even for the two-point set $P = \{(1, 1), (2, 3)\}$, $q = (0, 0)$, $p = (2, 3)$, $d = 1$, where
$p = (2, 3)$ is the unique tangent point from $q$ to `convexHull ℝ P`, yet $(2, 3 - 1) = (2, 2)$
does not even belong to `convexHull ℝ (literalHorizontalShift 1 P)`. -/
theorem shift1_literal_horizontal_typo_false :
    ∃ (P : Set (ℝ × ℝ)) (q p : ℝ × ℝ) (d : ℝ), 0 < d ∧
      IsUpperTangentFrom q P p ∧
      ¬ IsUpperTangentFrom (q.1, q.2 - d) (literalHorizontalShift d P) (p.1, p.2 - d) := by
  refine ⟨{((1 : ℝ), (1 : ℝ)), ((2 : ℝ), (3 : ℝ))}, (0, 0), (2, 3), 1, by norm_num, ?_, ?_⟩
  · refine ⟨subset_convexHull ℝ _ (by simp), by norm_num, ?_⟩
    intro r hr hrx
    have hconv : Convex ℝ { s : ℝ × ℝ | s.2 ≤ (3 / 2 : ℝ) * s.1 } := by
      intro a ha b hb u v hu hv _
      have ha' : a.2 ≤ (3 / 2 : ℝ) * a.1 := ha
      have hb' : b.2 ≤ (3 / 2 : ℝ) * b.1 := hb
      change u * a.2 + v * b.2 ≤ (3 / 2 : ℝ) * (u * a.1 + v * b.1)
      nlinarith
    have hsub : ({((1 : ℝ), (1 : ℝ)), ((2 : ℝ), (3 : ℝ))} : Set (ℝ × ℝ)) ⊆
        { s : ℝ × ℝ | s.2 ≤ (3 / 2 : ℝ) * s.1 } := by
      intro s hs
      rcases hs with rfl | rfl <;> norm_num
    have hr_le : r.2 ≤ (3 / 2 : ℝ) * r.1 := convexHull_min hsub hconv hr
    simp only [sub_zero]
    rw [div_le_iff₀ hrx]
    linarith
  · intro htan
    have hmem := htan.1
    have hconv : Convex ℝ { s : ℝ × ℝ | s.1 ≤ 1 } := by
      intro a ha b hb u v hu hv huv
      have ha' : a.1 ≤ 1 := ha
      have hb' : b.1 ≤ 1 := hb
      change u * a.1 + v * b.1 ≤ 1
      nlinarith
    have hsub : literalHorizontalShift 1 {((1 : ℝ), (1 : ℝ)), ((2 : ℝ), (3 : ℝ))} ⊆
        { s : ℝ × ℝ | s.1 ≤ 1 } := by
      rintro s ⟨t, ht, rfl⟩
      rcases ht with rfl | rfl <;> norm_num
    have hle : (2 : ℝ) ≤ 1 := convexHull_min hsub hconv hmem
    norm_num at hle

/-! ### Exact 2D Integer Geometry & Upper Convex Hull Chains -/

/-- Exact 2D cross product `(a - o) × (b - o)` on integer points. -/
@[expose] def cross (o a b : ℤ × ℤ) : ℤ :=
  (a.1 - o.1) * (b.2 - o.2) - (a.2 - o.2) * (b.1 - o.1)

lemma cross_eq_det (o a b : ℤ × ℤ) :
    cross o a b = (a.1 - o.1) * (b.2 - o.2) - (a.2 - o.2) * (b.1 - o.1) := rfl

lemma cross_anticomm (o a b : ℤ × ℤ) : cross o a b = - cross o b a := by
  unfold cross; ring

lemma cross_cycle (o a b : ℤ × ℤ) : cross o a b = cross a b o := by
  unfold cross; ring

lemma cross_shift_y (d : ℤ) (o a b : ℤ × ℤ) :
    cross (o.1, o.2 - d) (a.1, a.2 - d) (b.1, b.2 - d) = cross o a b := by
  unfold cross; ring

/-- Key 2D determinant transitivity lemma: if `x_a < x_b < x_c`, `cross a b d ≤ 0`, and
`cross b c d ≤ 0`... more directly, if `x_o < x_a < x_b`, `cross o a b < 0`, `x_b < x_c`, and
`cross a b c < 0`, then `cross o a c < 0` and `cross o b c < 0`. -/
lemma cross_trans_lt {o a b c : ℤ × ℤ} (hoa : o.1 < a.1) (hab : a.1 < b.1) (hbc : b.1 < c.1)
    (h1 : cross o a b < 0) (h2 : cross a b c < 0) :
    cross o a c < 0 ∧ cross o b c < 0 := by
  unfold cross at h1 h2 ⊢
  constructor <;> nlinarith

lemma cross_trans_le {o a b c : ℤ × ℤ} (hoa : o.1 < a.1) (hab : a.1 < b.1) (hbc : b.1 < c.1)
    (h1 : cross o a b ≤ 0) (h2 : cross a b c ≤ 0) :
    cross o a c ≤ 0 ∧ cross o b c ≤ 0 := by
  unfold cross at h1 h2 ⊢
  constructor <;> nlinarith

/-- A strictly $x$-increasing, strictly concave (upper-hull) chain of integer points. -/
@[expose] def IsUpperChain (pts : List (ℤ × ℤ)) : Prop :=
  pts.Pairwise (fun p q => p.1 < q.1) ∧
  ∀ i (hi : i + 2 < pts.length), cross pts[i] pts[i + 1] pts[i + 2] < 0

/-- For any strictly concave chain `pts` and indices `i < j < k`,
`cross pts[i] pts[j] pts[k] < 0`. -/
lemma IsUpperChain.cross_lt {pts : List (ℤ × ℤ)} (hc : IsUpperChain pts) :
    ∀ {i j k : ℕ} (hi : i < j) (hj : j < k) (hk : k < pts.length),
      cross pts[i] pts[j] pts[k] < 0 := by
  have hx : ∀ {a b : ℕ} (hab : a < b) (hb : b < pts.length), pts[a].1 < pts[b].1 :=
    fun hab hb => List.pairwise_iff_getElem.mp hc.1 _ _ (lt_trans hab hb) hb hab
  -- First prove for consecutive (i, j, j + 1) by induction on j - i, then extend k!
  have hstep1 : ∀ (d : ℕ) (i : ℕ) (h : i + d + 2 < pts.length),
      cross pts[i] pts[i + d + 1] pts[i + d + 2] < 0 := by
    intro d
    induction d with
    | zero => intro i h; exact hc.2 i h
    | succ d ih =>
      intro i h
      have h1 := ih i (by omega)
      have h2 := hc.2 (i + d + 1) (by omega)
      have htr := cross_trans_lt (hx (by omega) (by omega)) (hx (by omega) (by omega))
        (hx (by omega) (by omega)) h1 h2
      exact htr.2
  have hstep2 : ∀ (e : ℕ) (i j : ℕ) (hij : i < j) (h : j + e + 1 < pts.length),
      cross pts[i] pts[j] pts[j + e + 1] < 0 := by
    intro e
    induction e with
    | zero =>
      intro i j hij h
      have h1 := hstep1 (j - i - 1) i (by omega)
      have heq1 : i + (j - i - 1) + 1 = j := by omega
      have heq2 : i + (j - i - 1) + 2 = j + 1 := by omega
      simpa only [heq1, heq2] using h1
    | succ e ih =>
      intro i j hij h
      have h1 := ih i j hij (by omega)
      have h2 := hstep1 e j (by omega)
      have htr := cross_trans_lt (hx hij (by omega)) (hx (by omega) (by omega))
        (hx (by omega) (by omega)) h1 h2
      exact htr.1
  intro i j k hij hjk hk
  have hres := hstep2 (k - j - 1) i j hij (by omega)
  have heq : j + (k - j - 1) + 1 = k := by omega
  simpa only [heq] using hres

/-- A point `r` lies on or below the upper convex hull chain `hull`: its $x$-coordinate lies in
the horizontal span of `hull`, and it lies on or below every edge line of `hull` (or below the
unique point when `hull` is a singleton). -/
@[expose] def IsBelowUpperChain (r : ℤ × ℤ) (hull : List (ℤ × ℤ)) : Prop :=
  match hull with
  | [] => False
  | [p] => r.1 = p.1 ∧ r.2 ≤ p.2
  | p :: q :: rest =>
      p.1 ≤ r.1 ∧ r.1 ≤ ((p :: q :: rest).getLast (by simp)).1 ∧
      ∀ i (hi : i + 1 < (p :: q :: rest).length),
        cross (p :: q :: rest)[i] (p :: q :: rest)[i + 1] r ≤ 0

lemma isBelowUpperChain_nil_iff (r : ℤ × ℤ) : IsBelowUpperChain r [] ↔ False := Iff.rfl

lemma isBelowUpperChain_singleton_iff (r a : ℤ × ℤ) :
    IsBelowUpperChain r [a] ↔ r.1 = a.1 ∧ r.2 ≤ a.2 := Iff.rfl

lemma isBelowUpperChain_bounds {hull : List (ℤ × ℤ)} {r : ℤ × ℤ}
    (hr : IsBelowUpperChain r hull) (hne : 0 < hull.length) :
    hull[0].1 ≤ r.1 ∧ r.1 ≤ hull[hull.length - 1].1 := by
  cases hull with
  | nil => simp at hne
  | cons a rest =>
    cases rest with
    | nil => exact ⟨le_of_eq hr.1.symm, le_of_eq hr.1⟩
    | cons b rest' =>
      refine ⟨hr.1, ?_⟩
      have h := hr.2.1
      rw [List.getLast_eq_getElem] at h
      exact h

lemma isBelowUpperChain_edge {hull : List (ℤ × ℤ)} {r : ℤ × ℤ}
    (hr : IsBelowUpperChain r hull) {idx : ℕ} (hidx : idx + 1 < hull.length) :
    cross hull[idx] hull[idx + 1] r ≤ 0 := by
  cases hull with
  | nil => simp at hidx
  | cons a rest =>
    cases rest with
    | nil => simp at hidx
    | cons b rest' => exact hr.2.2 idx hidx

private lemma cross_edge_below_of_right {u v a b r : ℤ × ℤ}
    (huv : u.1 < v.1) (hab : a.1 < b.1) (hrv : r.1 < v.1)
    (hbridge : cross u v r ≤ 0) (hc_v : cross a b v ≤ 0)
    (hslope : (v.2 - u.2) * (b.1 - a.1) ≥ (b.2 - a.2) * (v.1 - u.1)) :
    cross a b r ≤ 0 := by
  unfold cross at hbridge hc_v ⊢
  have hid : (v.1 - u.1) * ((b.1 - a.1) * (r.2 - a.2) - (b.2 - a.2) * (r.1 - a.1)) =
      (b.1 - a.1) * ((v.1 - u.1) * (r.2 - u.2) - (v.2 - u.2) * (r.1 - u.1)) +
      (v.1 - u.1) * ((b.1 - a.1) * (v.2 - a.2) - (b.2 - a.2) * (v.1 - a.1)) -
      (v.1 - r.1) * ((v.2 - u.2) * (b.1 - a.1) - (b.2 - a.2) * (v.1 - u.1)) := by
    ring
  have h1 : (b.1 - a.1) * ((v.1 - u.1) * (r.2 - u.2) - (v.2 - u.2) * (r.1 - u.1)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by omega) hbridge
  have h2 : (v.1 - u.1) * ((b.1 - a.1) * (v.2 - a.2) - (b.2 - a.2) * (v.1 - a.1)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by omega) hc_v
  have h3 : 0 ≤ (v.1 - r.1) * ((v.2 - u.2) * (b.1 - a.1) - (b.2 - a.2) * (v.1 - u.1)) :=
    mul_nonneg (by omega) (by omega)
  nlinarith

private lemma cross_edge_below_of_left {u v a b r : ℤ × ℤ}
    (huv : u.1 < v.1) (hab : a.1 < b.1) (hur : u.1 < r.1)
    (hbridge : cross u v r ≤ 0) (hc_u : cross a b u ≤ 0)
    (hslope : (b.2 - a.2) * (v.1 - u.1) ≥ (v.2 - u.2) * (b.1 - a.1)) :
    cross a b r ≤ 0 := by
  unfold cross at hbridge hc_u ⊢
  have hid : (v.1 - u.1) * ((b.1 - a.1) * (r.2 - a.2) - (b.2 - a.2) * (r.1 - a.1)) =
      (b.1 - a.1) * ((v.1 - u.1) * (r.2 - u.2) - (v.2 - u.2) * (r.1 - u.1)) +
      (v.1 - u.1) * ((b.1 - a.1) * (u.2 - a.2) - (b.2 - a.2) * (u.1 - a.1)) -
      (r.1 - u.1) * ((b.2 - a.2) * (v.1 - u.1) - (v.2 - u.2) * (b.1 - a.1)) := by
    ring
  have h1 : (b.1 - a.1) * ((v.1 - u.1) * (r.2 - u.2) - (v.2 - u.2) * (r.1 - u.1)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by omega) hbridge
  have h2 : (v.1 - u.1) * ((b.1 - a.1) * (u.2 - a.2) - (b.2 - a.2) * (u.1 - a.1)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by omega) hc_u
  have h3 : 0 ≤ (r.1 - u.1) * ((b.2 - a.2) * (v.1 - u.1) - (v.2 - u.2) * (b.1 - a.1)) :=
    mul_nonneg (by omega) (by omega)
  nlinarith

lemma IsUpperChain.mem_isBelowUpperChain {hull : List (ℤ × ℤ)} (hc : IsUpperChain hull)
    {r : ℤ × ℤ} (hr : r ∈ hull) : IsBelowUpperChain r hull := by
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hr
  have hx : ∀ {a b : ℕ} (hab : a < b) (hb : b < hull.length), hull[a].1 < hull[b].1 :=
    fun hab hb => List.pairwise_iff_getElem.mp hc.1 _ _ (lt_trans hab hb) hb hab
  cases hull with
  | nil => simp at hidx
  | cons p rest =>
    cases rest with
    | nil =>
      simp only [List.length_singleton] at hidx
      have : idx = 0 := by omega
      subst this
      exact ⟨rfl, le_rfl⟩
    | cons q rest' =>
      refine ⟨?_, ?_, ?_⟩
      · by_cases h0 : idx = 0
        · subst h0; exact le_rfl
        · exact le_of_lt (hx (by omega : 0 < idx) hidx)
      · rw [List.getLast_eq_getElem]
        by_cases hlast : idx = (p :: q :: rest').length - 1
        · simp [hlast]
        · exact le_of_lt (hx (by omega : idx < (p :: q :: rest').length - 1) (by simp))
      · intro i hi
        by_cases h1 : idx = i
        · subst h1; unfold cross; ring_nf; omega
        · by_cases h2 : idx = i + 1
          · subst h2; unfold cross; ring_nf; omega
          · by_cases hlt : idx < i
            · have hlt' := hc.cross_lt hlt (by omega : i < i + 1) hi
              rw [cross_cycle] at hlt'
              exact le_of_lt hlt'
            · have hgt : i + 1 < idx := by omega
              exact le_of_lt (hc.cross_lt (by omega : i < i + 1) hgt hidx)

/-- **Tangent optimality on an upper chain**: if `hull` is an `IsUpperChain`, `q` lies strictly to
the left of `hull`, and index `k` satisfies the local tangent conditions (increasing up to `k`,
non-increasing after `k`), then `hull[k]` maximizes slope from `q` over EVERY point `r` with
`IsBelowUpperChain r hull`! -/
theorem IsUpperChain.tangent_maximizes_slope {hull : List (ℤ × ℤ)} (hc : IsUpperChain hull)
    (q : ℤ × ℤ) {k : ℕ} (hk : k < hull.length)
    (hqx : ∀ p ∈ hull, q.1 < p.1)
    (hleft : ∀ (h0 : 0 < k), 0 ≤ cross q hull[k - 1] hull[k])
    (hright : ∀ (h1 : k + 1 < hull.length), cross q hull[k] hull[k + 1] ≤ 0)
    {r : ℤ × ℤ} (hr : IsBelowUpperChain r hull) :
    q.1 < r.1 ∧ cross q r hull[k] ≥ 0 := by
  have hx : ∀ {a b : ℕ} (hab : a < b) (hb : b < hull.length), hull[a].1 < hull[b].1 :=
    fun hab hb => List.pairwise_iff_getElem.mp hc.1 _ _ (lt_trans hab hb) hb hab
  cases hull with
  | nil => simp at hk
  | cons p rest =>
    cases rest with
    | nil =>
      simp only [List.length_singleton] at hk
      have hk0 : k = 0 := by omega
      subst hk0
      rcases hr with ⟨hr1, hr2⟩
      have hqp : q.1 < p.1 := hqx p (List.mem_cons_self ..)
      refine ⟨by omega, ?_⟩
      simp only [List.getElem_cons_zero]
      unfold cross
      rw [hr1]
      nlinarith
    | cons p₂ rest' =>
      set L := p :: p₂ :: rest'
      rcases hr with ⟨hr_lo, hr_hi, hbelow⟩
      have hqp0 : q.1 < p.1 := hqx p (List.mem_cons_self ..)
      have hqr : q.1 < r.1 := lt_of_lt_of_le hqp0 hr_lo
      refine ⟨hqr, ?_⟩
      have hqk : q.1 < L[k].1 := hqx L[k] (List.getElem_mem hk)
      rcases lt_trichotomy r.1 L[k].1 with hlt | heq | hgt
      · -- r.1 < L[k].1: hence k > 0, and r lies below (L[k-1], L[k]) below (q, L[k])!
        have hkpos : 0 < k := by
          by_contra hk0
          have : k = 0 := by omega
          subst this
          simp only [L, List.getElem_cons_zero] at hlt
          omega
        have hql := hleft hkpos
        have hbl := hbelow (k - 1) (by omega)
        have hsub : k - 1 + 1 = k := by omega
        simp only [hsub] at hbl
        have hxk : L[k - 1].1 < L[k].1 := hx (by omega) hk
        have hqkm1 : q.1 < L[k - 1].1 := hqx L[k - 1] (List.getElem_mem (by omega))
        unfold cross at hql hbl ⊢
        nlinarith
      · -- r.1 = L[k].1: show r.2 ≤ L[k].2 using an adjacent edge of L[k]!
        have hr2_le : r.2 ≤ L[k].2 := by
          by_cases hk0 : 0 < k
          · have hbl := hbelow (k - 1) (by omega)
            have hsub : k - 1 + 1 = k := by omega
            simp only [hsub] at hbl
            have hxk : L[k - 1].1 < L[k].1 := hx (by omega) hk
            unfold cross at hbl
            rw [heq] at hbl
            nlinarith
          · have hk_eq : k = 0 := by omega
            subst hk_eq
            have h1len : 1 < L.length := by simp [L]
            have hbl := hbelow 0 h1len
            have hxk : L[0].1 < L[1].1 := hx (by omega : 0 < 1) h1len
            unfold cross at hbl
            rw [heq] at hbl
            nlinarith
        unfold cross
        rw [heq]
        nlinarith
      · -- L[k].1 < r.1: hence k + 1 < L.length, and r lies below (L[k], L[k+1]) below (q, L[k])!
        have hk1 : k + 1 < L.length := by
          by_contra hge
          have hklast : k = L.length - 1 := by omega
          rw [List.getLast_eq_getElem] at hr_hi
          have hr_hi' : r.1 ≤ L[L.length - 1].1 := hr_hi
          have hkeq_el : L[k] = L[L.length - 1] := by congr 1
          rw [hkeq_el] at hgt
          omega
        have hqr' := hright hk1
        have hbr := hbelow k hk1
        have hxk : L[k].1 < L[k + 1].1 := hx (by omega) hk1
        have hqk1 : q.1 < L[k + 1].1 := hqx L[k + 1] (List.getElem_mem hk1)
        unfold cross at hqr' hbr ⊢
        nlinarith

/-- If every point of a non-empty `IsUpperChain` `hull` lies on or below line `(u, v)` with
`u.1 < v.1`, then every point `r` with `IsBelowUpperChain r hull` also lies on or below `(u, v)`. -/
lemma isBelowUpperChain_cross_le {hull : List (ℤ × ℤ)} (hc : IsUpperChain hull)
    {u v r : ℤ × ℤ} (huv : u.1 < v.1)
    (hall : ∀ p ∈ hull, cross u v p ≤ 0)
    (hr : IsBelowUpperChain r hull) :
    cross u v r ≤ 0 := by
  have hx : ∀ {a b : ℕ} (hab : a < b) (hb : b < hull.length), hull[a].1 < hull[b].1 :=
    fun hab hb => List.pairwise_iff_getElem.mp hc.1 _ _ (lt_trans hab hb) hb hab
  cases hull with
  | nil => exact hr.elim
  | cons p rest =>
    cases rest with
    | nil =>
      rcases hr with ⟨hr1, hr2⟩
      have hp := hall p (List.mem_cons_self ..)
      unfold cross at hp ⊢
      rw [hr1]
      nlinarith
    | cons p₂ rest' =>
      set L := p :: p₂ :: rest'
      rcases hr with ⟨hr_lo, hr_hi, hbelow⟩
      -- Find adjacent bracket L[i].1 ≤ r.1 ≤ L[i+1].1!
      have hbrack : ∃ i, ∃ (hi : i + 1 < L.length), L[i].1 ≤ r.1 ∧ r.1 ≤ L[i + 1].1 := by
        have haux : ∀ (m : ℕ) (hm : m < L.length), r.1 ≤ L[m].1 →
            ∃ i, ∃ (hi : i + 1 < L.length), L[i].1 ≤ r.1 ∧ r.1 ≤ L[i + 1].1 := by
          intro m
          induction m with
          | zero =>
            intro _ hr0
            refine ⟨0, by simp [L], hr_lo, le_trans hr0 (le_of_lt (hx (by omega) (by simp [L])))⟩
          | succ m ih =>
            intro hm hrm
            by_cases hle : r.1 ≤ L[m].1
            · exact ih (by omega) hle
            · exact ⟨m, hm, by omega, hrm⟩
        rw [List.getLast_eq_getElem] at hr_hi
        exact haux (L.length - 1) (by simp [L]) hr_hi
      obtain ⟨i, hi, hlo, hhi⟩ := hbrack
      have h1 := hall L[i] (List.getElem_mem (by omega))
      have h2 := hall L[i + 1] (List.getElem_mem hi)
      have hb := hbelow i hi
      have hxi : L[i].1 < L[i + 1].1 := hx (by omega) hi
      unfold cross at h1 h2 hb ⊢
      -- Convex combination: since L[i].1 ≤ r.1 ≤ L[i+1].1 and (L[i+1].1 - L[i].1) > 0,
      -- (r.1 - L[i].1) ≥ 0 and (L[i+1].1 - r.1) ≥ 0, with
      -- (L[i+1].1 - L[i].1) * cross u v r =
      --   (L[i+1].1 - r.1) * cross u v L[i] + (r.1 - L[i].1) * cross u v L[i+1]
      --   + (v.1 - u.1) * cross L[i] L[i+1] r ≤ 0!
      have hid : (L[i + 1].1 - L[i].1) *
          ((v.1 - u.1) * (r.2 - u.2) - (v.2 - u.2) * (r.1 - u.1)) =
          (L[i + 1].1 - r.1) *
            ((v.1 - u.1) * (L[i].2 - u.2) - (v.2 - u.2) * (L[i].1 - u.1)) +
          (r.1 - L[i].1) *
            ((v.1 - u.1) * (L[i + 1].2 - u.2) - (v.2 - u.2) * (L[i + 1].1 - u.1)) +
          (v.1 - u.1) *
            ((L[i + 1].1 - L[i].1) * (r.2 - L[i].2) - (L[i + 1].2 - L[i].2) * (r.1 - L[i].1)) := by
        ring
      have hprod : (L[i + 1].1 - L[i].1) *
          ((v.1 - u.1) * (r.2 - u.2) - (v.2 - u.2) * (r.1 - u.1)) ≤ 0 := by
        rw [hid]
        have t1 : (L[i + 1].1 - r.1) *
            ((v.1 - u.1) * (L[i].2 - u.2) - (v.2 - u.2) * (L[i].1 - u.1)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by omega) h1
        have t2 : (r.1 - L[i].1) *
            ((v.1 - u.1) * (L[i + 1].2 - u.2) - (v.2 - u.2) * (L[i + 1].1 - u.1)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by omega) h2
        have t3 : (v.1 - u.1) *
            ((L[i + 1].1 - L[i].1) * (r.2 - L[i].2) - (L[i + 1].2 - L[i].2) * (r.1 - L[i].1)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by omega) hb
        linarith
      nlinarith

private lemma cross_slope_of_turns {p0 p1 p2 p3 : ℤ × ℤ}
    (a1 : p0.1 < p1.1) (a2 : p1.1 < p2.1) (a3 : p2.1 < p3.1)
    (c1 : cross p0 p1 p2 < 0) (c2 : cross p1 p2 p3 < 0) :
    (p1.2 - p0.2) * (p3.1 - p2.1) ≥ (p3.2 - p2.2) * (p1.1 - p0.1) := by
  unfold cross at c1 c2
  have t1 : (p1.2 - p0.2) * (p2.1 - p1.1) > (p2.2 - p1.2) * (p1.1 - p0.1) := by nlinarith
  have t2 : (p2.2 - p1.2) * (p3.1 - p2.1) > (p3.2 - p2.2) * (p2.1 - p1.1) := by nlinarith
  nlinarith

private lemma isBelowUpperChain_of_edges {M : List (ℤ × ℤ)} (hM_ge2 : 2 ≤ M.length)
    {r : ℤ × ℤ} (hlo : M[0].1 ≤ r.1) (hhi : r.1 ≤ M[M.length - 1].1)
    (hcross : ∀ idx (hidx : idx + 1 < M.length), cross M[idx] M[idx + 1] r ≤ 0) :
    IsBelowUpperChain r M := by
  cases M with
  | nil => simp at hM_ge2
  | cons a rest =>
    cases rest with
    | nil => simp at hM_ge2
    | cons b rest' =>
      refine ⟨hlo, ?_, hcross⟩
      rw [List.getLast_eq_getElem]
      exact hhi

private lemma bridge_merge_below_right {L R M : List (ℤ × ℤ)} (hR : IsUpperChain R)
    (hsep : ∀ p ∈ L, ∀ q ∈ R, p.1 < q.1) {i j : ℕ} (hi : i < L.length) (hj : j < R.length)
    (hR_below : ∀ q ∈ R, cross L[i] R[j] q ≤ 0)
    (hM_chain : IsUpperChain M) (hMlen : M.length = (i + 1) + (R.length - j))
    (hM_get_L : ∀ (idx : ℕ) (hidx : idx < i + 1), M[idx]'(by omega) = L[idx]'(by omega))
    (hM_get_R : ∀ (idx : ℕ) (hge : i + 1 ≤ idx) (hlt : idx < M.length),
      M[idx]'hlt = R[j + (idx - (i + 1))]'(by omega))
    {r : ℤ × ℤ} (hr : IsBelowUpperChain r R) :
    IsBelowUpperChain r M := by
  have hM_ge2 : 2 ≤ M.length := by omega
  have hM_x : ∀ {a b : ℕ} (hab : a < b) (hb : b < M.length), M[a].1 < M[b].1 :=
    fun hab hb => List.pairwise_iff_getElem.mp hM_chain.1 _ _ (lt_trans hab hb) hb hab
  have hM_head : M[0]'(by omega) = L[0]'(by omega) := hM_get_L 0 (by omega)
  have hM_last : M[M.length - 1]'(by omega) = R[R.length - 1]'(by omega) := by
    rw [hM_get_R (M.length - 1) (by omega) (by omega)]; congr 1; omega
  have hsep_ij : L[i].1 < R[j].1 := hsep L[i] (List.getElem_mem hi) R[j] (List.getElem_mem hj)
  obtain ⟨hr_lo_R, hr_hi⟩ := isBelowUpperChain_bounds hr (by omega)
  have hr_lo : L[0].1 ≤ r.1 :=
    le_of_lt (lt_of_lt_of_le
      (hsep L[0] (List.getElem_mem (by omega)) R[0] (List.getElem_mem (by omega))) hr_lo_R)
  have hr_bridge : cross L[i] R[j] r ≤ 0 := isBelowUpperChain_cross_le hR hsep_ij hR_below hr
  apply isBelowUpperChain_of_edges hM_ge2 (by rwa [hM_head]) (by rwa [hM_last])
  intro idx hidx
  by_cases h1 : i + 1 ≤ idx
  · rw [hM_get_R idx h1 (by omega), hM_get_R (idx + 1) (by omega) hidx]
    have hsub := isBelowUpperChain_edge hr (idx := j + (idx - (i + 1))) (by omega)
    simp only [show j + (idx + 1 - (i + 1)) = j + (idx - (i + 1)) + 1 by omega]
    exact hsub
  · by_cases h2 : idx = i
    · subst h2
      rw [hM_get_L idx (by omega), hM_get_R (idx + 1) le_rfl hidx]
      simpa using hr_bridge
    · have hr_gt_Li : L[i].1 < r.1 :=
        lt_of_lt_of_le (hsep L[i] (List.getElem_mem hi) R[0] (List.getElem_mem (by omega))) hr_lo_R
      have hM_i : M[i]'(by omega) = L[i] := hM_get_L i (by omega)
      have hM_i1 : M[i + 1]'(by omega) = R[j] := by
        rw [hM_get_R (i + 1) le_rfl (by omega)]; simp
      have hc_Li : cross M[idx] M[idx + 1] L[i] ≤ 0 := by
        rw [← hM_i]
        by_cases heq : idx + 1 = i
        · subst heq; unfold cross; ring_nf; omega
        · exact le_of_lt (hM_chain.cross_lt (by omega : idx < idx + 1) (by omega) (by omega))
      have hx_edge : M[idx].1 < M[idx + 1].1 := hM_x (by omega) hidx
      have hslope_le : (M[idx + 1].2 - M[idx].2) * (R[j].1 - L[i].1) ≥
          (R[j].2 - L[i].2) * (M[idx + 1].1 - M[idx].1) := by
        by_cases heq : idx + 1 = i
        · have htr := hM_chain.cross_lt (by omega : idx < i) (by omega : i < i + 1) (by omega)
          have hMid : M[idx + 1]'(by omega) = L[i] := by simp only [heq]; exact hM_i
          rw [hM_i, hM_i1] at htr
          rw [hMid]
          unfold cross at htr; nlinarith
        · have htr1 := hM_chain.cross_lt (by omega : idx < idx + 1) (by omega : idx + 1 < i)
            (by omega)
          have htr2 := hM_chain.cross_lt (by omega : idx + 1 < i) (by omega : i < i + 1)
            (by omega)
          rw [hM_i] at htr1
          rw [hM_i, hM_i1] at htr2
          have hxi1 : M[idx + 1].1 < L[i].1 := by rw [← hM_i]; exact hM_x (by omega) (by omega)
          exact cross_slope_of_turns hx_edge hxi1 hsep_ij htr1 htr2
      exact cross_edge_below_of_left hsep_ij hx_edge hr_gt_Li hr_bridge hc_Li hslope_le

/-- **Upper-bridge merge correctness**: Given two horizontally separated upper-hull chains
`L` and `R` (all $x$ in `L` strictly less than all $x$ in `R`) and bridge indices `i < L.length`,
`j < R.length` such that every point of `L` and `R` lies on or below line `(L[i], R[j])`, and
the bridge makes strict right turns at `L[i]` (when `i > 0`) and `R[j]` (when `j + 1 < R.length`),
the merged list `M = L.take (i + 1) ++ R.drop j` is an `IsUpperChain` dominating `L` and `R`. -/
theorem bridge_merge_correct {L R : List (ℤ × ℤ)} (hL : IsUpperChain L) (hR : IsUpperChain R)
    (hsep : ∀ p ∈ L, ∀ q ∈ R, p.1 < q.1)
    {i j : ℕ} (hi : i < L.length) (hj : j < R.length)
    (hL_below : ∀ p ∈ L, cross L[i] R[j] p ≤ 0)
    (hR_below : ∀ q ∈ R, cross L[i] R[j] q ≤ 0)
    (hL_turn : ∀ (h0 : 0 < i), cross L[i - 1] L[i] R[j] < 0)
    (hR_turn : ∀ (h1 : j + 1 < R.length), cross L[i] R[j] R[j + 1] < 0) :
    let M := L.take (i + 1) ++ R.drop j
    IsUpperChain M ∧
    (∀ r, IsBelowUpperChain r L → IsBelowUpperChain r M) ∧
    (∀ r, IsBelowUpperChain r R → IsBelowUpperChain r M) ∧
    (∀ p ∈ M, p ∈ L ∨ p ∈ R) := by
  intro M
  have hLlen : (L.take (i + 1)).length = i + 1 := by rw [List.length_take]; omega
  have hRlen : (R.drop j).length = R.length - j := List.length_drop
  have hMlen : M.length = (i + 1) + (R.length - j) := by
    simp only [M, List.length_append, hLlen, hRlen]
  have hL_x : ∀ {a b : ℕ} (hab : a < b) (hb : b < L.length), L[a].1 < L[b].1 :=
    fun hab hb => List.pairwise_iff_getElem.mp hL.1 _ _ (lt_trans hab hb) hb hab
  have hR_x : ∀ {a b : ℕ} (hab : a < b) (hb : b < R.length), R[a].1 < R[b].1 :=
    fun hab hb => List.pairwise_iff_getElem.mp hR.1 _ _ (lt_trans hab hb) hb hab
  have hM_get_L : ∀ (idx : ℕ) (hidx : idx < i + 1),
      M[idx]'(by omega) = L[idx]'(by omega) := by
    intro idx hidx
    simp only [M]
    rw [List.getElem_append_left (by omega), List.getElem_take]
  have hM_get_R : ∀ (idx : ℕ) (hge : i + 1 ≤ idx) (hlt : idx < M.length),
      M[idx]'hlt = R[j + (idx - (i + 1))]'(by omega) := by
    intro idx hge hlt
    simp only [M]
    rw [List.getElem_append_right (by omega), List.getElem_drop]
    congr 1; omega
  have hM_pw : M.Pairwise (fun p q => p.1 < q.1) := by
    rw [List.pairwise_append]
    refine ⟨hL.1.sublist (List.take_sublist _ _), hR.1.sublist (List.drop_sublist _ _),
      fun p hp q hq => ?_⟩
    exact hsep p (List.mem_of_mem_take hp) q (List.mem_of_mem_drop hq)
  have hM_chain : IsUpperChain M := by
    refine ⟨hM_pw, fun idx hidx => ?_⟩
    by_cases h1 : idx + 2 < i + 1
    · rw [hM_get_L idx (by omega), hM_get_L (idx + 1) (by omega), hM_get_L (idx + 2) h1]
      exact hL.2 idx (by omega)
    · by_cases h2 : idx + 1 < i + 1
      · have hidx_eq : idx = i - 1 := by omega
        have hi0 : 0 < i := by omega
        rw [hM_get_L idx (by omega), hM_get_L (idx + 1) h2, hM_get_R (idx + 2) (by omega) hidx]
        simp only [show idx = i - 1 by omega, show i - 1 + 1 = i by omega,
          show j + (i - 1 + 2 - (i + 1)) = j by omega]
        exact hL_turn hi0
      · by_cases h3 : idx < i + 1
        · have hidx_eq : idx = i := by omega
          rw [hM_get_L idx h3, hM_get_R (idx + 1) (by omega) (by omega),
            hM_get_R (idx + 2) (by omega) hidx]
          simp only [hidx_eq, show j + (i + 1 - (i + 1)) = j by omega,
            show j + (i + 2 - (i + 1)) = j + 1 by omega]
          exact hR_turn (by omega)
        · rw [hM_get_R idx (by omega) (by omega), hM_get_R (idx + 1) (by omega) (by omega),
            hM_get_R (idx + 2) (by omega) hidx]
          have hlt := hR.2 (j + (idx - (i + 1))) (by omega)
          simp only [show j + (idx + 1 - (i + 1)) = j + (idx - (i + 1)) + 1 by omega,
            show j + (idx + 2 - (i + 1)) = j + (idx - (i + 1)) + 2 by omega]
          exact hlt
  have hM_ge2 : 2 ≤ M.length := by omega
  have hM_x : ∀ {a b : ℕ} (hab : a < b) (hb : b < M.length), M[a].1 < M[b].1 :=
    fun hab hb => List.pairwise_iff_getElem.mp hM_pw _ _ (lt_trans hab hb) hb hab
  have hM_head : M[0]'(by omega) = L[0]'(by omega) := hM_get_L 0 (by omega)
  have hM_last : M[M.length - 1]'(by omega) = R[R.length - 1]'(by omega) := by
    rw [hM_get_R (M.length - 1) (by omega) (by omega)]
    congr 1; omega
  have hsep_ij : L[i].1 < R[j].1 := hsep L[i] (List.getElem_mem hi) R[j] (List.getElem_mem hj)
  refine ⟨hM_chain, ?_, fun r hr =>
      bridge_merge_below_right hR hsep hi hj hR_below hM_chain hMlen hM_get_L hM_get_R hr, ?_⟩
  · -- Every r below L is below M!
    intro r hr
    obtain ⟨hr_lo, hr_hi_L⟩ := isBelowUpperChain_bounds hr (by omega)
    have hr_hi : r.1 ≤ R[R.length - 1].1 :=
      le_of_lt (lt_of_le_of_lt hr_hi_L
        (hsep L[L.length - 1] (List.getElem_mem (by omega))
          R[R.length - 1] (List.getElem_mem (by omega))))
    have hr_bridge : cross L[i] R[j] r ≤ 0 :=
      isBelowUpperChain_cross_le hL hsep_ij hL_below hr
    apply isBelowUpperChain_of_edges hM_ge2 (by rwa [hM_head]) (by rwa [hM_last])
    intro idx hidx
    by_cases h1 : idx + 1 < i + 1
    · rw [hM_get_L idx (by omega), hM_get_L (idx + 1) h1]
      exact isBelowUpperChain_edge hr (by omega)
    · by_cases h2 : idx < i + 1
      · have hidx_eq : idx = i := by omega
        rw [hM_get_L idx h2, hM_get_R (idx + 1) (by omega) hidx]
        simp only [hidx_eq, show j + (i + 1 - (i + 1)) = j by omega]
        exact hr_bridge
      · have hr_lt_Rj : r.1 < R[j].1 :=
          lt_of_le_of_lt hr_hi_L (hsep L[L.length - 1] (List.getElem_mem (by omega))
            R[j] (List.getElem_mem hj))
        have hM_i : M[i]'(by omega) = L[i] := hM_get_L i (by omega)
        have hM_i1 : M[i + 1]'(by omega) = R[j] := by
          rw [hM_get_R (i + 1) le_rfl (by omega)]; simp
        have hc_Rj : cross M[idx] M[idx + 1] R[j] ≤ 0 := by
          rw [← hM_i1]
          by_cases heq : i + 1 = idx
          · subst heq; unfold cross; ring_nf; omega
          · rw [cross_cycle, cross_cycle]
            exact le_of_lt (hM_chain.cross_lt (by omega : i + 1 < idx) (by omega) hidx)
        have hx_edge : M[idx].1 < M[idx + 1].1 := hM_x (by omega) hidx
        have hslope_ge : (R[j].2 - L[i].2) * (M[idx + 1].1 - M[idx].1) ≥
            (M[idx + 1].2 - M[idx].2) * (R[j].1 - L[i].1) := by
          by_cases hidx_eq : i + 1 = idx
          · subst hidx_eq
            have htr := hM_chain.cross_lt (by omega : i < i + 1) (by omega : i + 1 < i + 1 + 1) hidx
            rw [hM_i, hM_i1] at htr
            rw [hM_i1]
            unfold cross at htr; nlinarith
          · have htr1 := hM_chain.cross_lt (by omega : i < i + 1) (by omega : i + 1 < idx)
              (by omega)
            have htr2 := hM_chain.cross_lt (by omega : i + 1 < idx) (by omega : idx < idx + 1) hidx
            rw [hM_i, hM_i1] at htr1
            rw [hM_i1] at htr2
            have hxi1 : R[j].1 < M[idx].1 := by rw [← hM_i1]; exact hM_x (by omega) (by omega)
            exact cross_slope_of_turns hsep_ij hxi1 hx_edge htr1 htr2
        exact cross_edge_below_of_right hsep_ij hx_edge hr_lt_Rj hr_bridge hc_Rj hslope_ge
  · intro p hp
    rcases List.mem_append.mp hp with hpL | hpR
    · exact Or.inl (List.mem_of_mem_take hpL)
    · exact Or.inr (List.mem_of_mem_drop hpR)

/-- **Existence of a strict upper bridge**: for any two non-empty strictly $x$-increasing concave
upper chains `L` and `R` with `∀ p ∈ L, ∀ q ∈ R, p.1 < q.1`, there exist indices `i < L.length`
and `j < R.length` satisfying all four hypotheses of `bridge_merge_correct`. -/
theorem exists_strict_bridge {L R : List (ℤ × ℤ)} (hL : IsUpperChain L) (hR : IsUpperChain R)
    (hLne : L ≠ []) (hRne : R ≠ []) (hsep : ∀ p ∈ L, ∀ q ∈ R, p.1 < q.1) :
    ∃ (i j : ℕ) (hi : i < L.length) (hj : j < R.length),
      (∀ p ∈ L, cross L[i] R[j] p ≤ 0) ∧
      (∀ q ∈ R, cross L[i] R[j] q ≤ 0) ∧
      (∀ (h0 : 0 < i), cross L[i - 1] L[i] R[j] < 0) ∧
      (∀ (h1 : j + 1 < R.length), cross L[i] R[j] R[j + 1] < 0) := by
  have hLx : ∀ {a b : ℕ} (hab : a < b) (hb : b < L.length), L[a].1 < L[b].1 :=
    fun hab hb => List.pairwise_iff_getElem.mp hL.1 _ _ (lt_trans hab hb) hb hab
  have hRx : ∀ {a b : ℕ} (hab : a < b) (hb : b < R.length), R[a].1 < R[b].1 :=
    fun hab hb => List.pairwise_iff_getElem.mp hR.1 _ _ (lt_trans hab hb) hb hab
  have hstepL : ∀ {a b c x : ℤ × ℤ},
      a.1 < b.1 → b.1 < x.1 → x.1 < c.1 →
      0 ≤ cross a b c → cross b c x ≤ 0 → cross a c x ≤ 0 := by
    intro a b c x hab hbx hxc hc1 hc2
    unfold cross at hc1 hc2 ⊢
    have hid : (c.1 - b.1) * ((c.1 - a.1) * (x.2 - a.2) - (c.2 - a.2) * (x.1 - a.1)) =
        (c.1 - a.1) * ((c.1 - b.1) * (x.2 - b.2) - (c.2 - b.2) * (x.1 - b.1)) -
        (c.1 - x.1) * ((b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)) := by ring
    nlinarith
  have hstepR : ∀ {a b c x : ℤ × ℤ},
      a.1 < x.1 → x.1 < b.1 → b.1 < c.1 →
      0 ≤ cross a b c → cross a b x ≤ 0 → cross a c x ≤ 0 := by
    intro a b c x hax hxb hbc hc1 hc2
    unfold cross at hc1 hc2 ⊢
    have hid : (b.1 - a.1) * ((c.1 - a.1) * (x.2 - a.2) - (c.2 - a.2) * (x.1 - a.1)) =
        (c.1 - a.1) * ((b.1 - a.1) * (x.2 - a.2) - (b.2 - a.2) * (x.1 - a.1)) -
        (x.1 - a.1) * ((b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)) := by ring
    nlinarith
  have hbelowL : ∀ {a b c x : ℤ × ℤ},
      x.1 ≤ a.1 → a.1 < b.1 → b.1 < c.1 →
      cross a b x ≤ 0 → cross a b c < 0 → cross b c x ≤ 0 := by
    intro a b c x hxa hab hbc h1 h2
    unfold cross at h1 h2 ⊢
    have hid : (b.1 - a.1) * ((c.1 - b.1) * (x.2 - b.2) - (c.2 - b.2) * (x.1 - b.1)) =
        (c.1 - b.1) * ((b.1 - a.1) * (x.2 - a.2) - (b.2 - a.2) * (x.1 - a.1)) +
        (b.1 - x.1) * ((b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)) := by ring
    nlinarith
  have hbelowR : ∀ {a b c x : ℤ × ℤ},
      a.1 < b.1 → b.1 < c.1 → c.1 ≤ x.1 →
      cross b c x ≤ 0 → cross a b c < 0 → cross a b x ≤ 0 := by
    intro a b c x hab hbc hcx h1 h2
    unfold cross at h1 h2 ⊢
    have hid : (c.1 - b.1) * ((b.1 - a.1) * (x.2 - a.2) - (b.2 - a.2) * (x.1 - a.1)) =
        (b.1 - a.1) * ((c.1 - b.1) * (x.2 - b.2) - (c.2 - b.2) * (x.1 - b.1)) +
        (x.1 - b.1) * ((b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)) := by ring
    nlinarith
  have aux : ∀ (fuel : ℕ) (i j : ℕ) (hi : i < L.length) (hj : j < R.length),
      i + (R.length - 1 - j) ≤ fuel →
      (∀ k (hk : k < L.length), i < k → cross L[i] R[j] L[k] ≤ 0) →
      (∀ l (hl : l < R.length), l < j → cross L[i] R[j] R[l] ≤ 0) →
      ∃ (i' j' : ℕ) (hi' : i' < L.length) (hj' : j' < R.length),
        (∀ p ∈ L, cross L[i'] R[j'] p ≤ 0) ∧
        (∀ q ∈ R, cross L[i'] R[j'] q ≤ 0) ∧
        (∀ (h0 : 0 < i'), cross L[i' - 1] L[i'] R[j'] < 0) ∧
        (∀ (h1 : j' + 1 < R.length), cross L[i'] R[j'] R[j' + 1] < 0) := by
    intro fuel
    induction fuel with
    | zero =>
      intro i j hi hj hfuel hLgt hRlt
      have hi0 : i = 0 := by omega
      have hjlast : j = R.length - 1 := by omega
      refine ⟨i, j, hi, hj, ?_, ?_, fun h0 => by omega, fun h1 => by omega⟩
      · intro p hp
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
        by_cases hki : k = i
        · subst hki; unfold cross; ring_nf; omega
        · exact hLgt k hk (by omega)
      · intro q hq
        obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hq
        by_cases hlj : l = j
        · subst hlj; unfold cross; ring_nf; omega
        · exact hRlt l hl (by omega)
    | succ fuel ih =>
      intro i j hi hj hfuel hLgt hRlt
      by_cases hLmv : ∃ h0 : 0 < i, 0 ≤ cross L[i - 1] L[i] R[j]
      · rcases hLmv with ⟨h0, hcr⟩
        refine ih (i - 1) j (by omega) hj (by omega) ?_ ?_
        · intro k hk hik
          by_cases hkeq : k = i
          · subst hkeq; unfold cross at hcr ⊢; linarith
          · exact hstepL (hLx (by omega) hi) (hLx (by omega) hk)
              (hsep L[k] (List.getElem_mem hk) R[j] (List.getElem_mem hj)) hcr
              (hLgt k hk (by omega))
        · intro l hl hlj
          exact hstepL (hLx (by omega) hi)
            (hsep L[i] (List.getElem_mem hi) R[l] (List.getElem_mem hl))
            (hRx hlj hj) hcr (hRlt l hl hlj)
      · push Not at hLmv
        by_cases hRmv : ∃ h1 : j + 1 < R.length, 0 ≤ cross L[i] R[j] R[j + 1]
        · rcases hRmv with ⟨h1, hcr⟩
          refine ih i (j + 1) hi h1 (by omega) ?_ ?_
          · intro k hk hik
            exact hstepR (hLx hik hk)
              (hsep L[k] (List.getElem_mem hk) R[j] (List.getElem_mem hj))
              (hRx (by omega) h1) hcr (hLgt k hk hik)
          · intro l hl hlj
            by_cases hleq : l = j
            · subst hleq; unfold cross at hcr ⊢; linarith
            · exact hstepR (hsep L[i] (List.getElem_mem hi) R[l] (List.getElem_mem hl))
                (hRx (by omega) hj) (hRx (by omega) h1) hcr (hRlt l hl (by omega))
        · push Not at hRmv
          refine ⟨i, j, hi, hj, ?_, ?_, hLmv, hRmv⟩
          · intro p hp
            obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
            rcases lt_trichotomy k i with hlt | rfl | hgt
            · have hi0 : 0 < i := by omega
              have hLk_below : cross L[i - 1] L[i] L[k] ≤ 0 := by
                by_cases hkeq : k = i - 1
                · subst hkeq; unfold cross; ring_nf; omega
                · have hlt' := hL.cross_lt (by omega : k < i - 1) (by omega : i - 1 < i) hi
                  rw [cross_cycle] at hlt'
                  exact le_of_lt hlt'
              have hx_le : L[k].1 ≤ L[i - 1].1 := by
                by_cases hkeq : k = i - 1
                · subst hkeq; exact le_rfl
                · exact le_of_lt (hLx (by omega) (by omega))
              exact hbelowL hx_le (hLx (by omega) hi)
                (hsep L[i] (List.getElem_mem hi) R[j] (List.getElem_mem hj))
                hLk_below (hLmv hi0)
            · unfold cross; ring_nf; omega
            · exact hLgt k hk hgt
          · intro q hq
            obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hq
            rcases lt_trichotomy l j with hlt | rfl | hgt
            · exact hRlt l hl hlt
            · unfold cross; ring_nf; omega
            · have hj1 : j + 1 < R.length := by omega
              have hRl_below : cross R[j] R[j + 1] R[l] ≤ 0 := by
                by_cases hleq : l = j + 1
                · subst hleq; unfold cross; ring_nf; omega
                · exact le_of_lt (hR.cross_lt (by omega : j < j + 1) (by omega : j + 1 < l) hl)
              have hx_ge : R[j + 1].1 ≤ R[l].1 := by
                by_cases hleq : l = j + 1
                · subst hleq; exact le_rfl
                · exact le_of_lt (hRx (by omega) hl)
              exact hbelowR (hsep L[i] (List.getElem_mem hi) R[j] (List.getElem_mem hj))
                (hRx (by omega) hj1) hx_ge hRl_below (hRmv hj1)
  have hLp : 0 < L.length := List.length_pos_of_ne_nil hLne
  have hRp : 0 < R.length := List.length_pos_of_ne_nil hRne
  exact aux (L.length - 1 + (R.length - 1)) (L.length - 1) 0 (by omega) hRp (by omega)
    (fun k hk hgt => by omega) (fun l _ hlt => by omega)

end

end Papers.arxiv_2510_16454
