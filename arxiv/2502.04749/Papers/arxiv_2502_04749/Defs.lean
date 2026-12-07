module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind Rameshwar, Anshoo Tandon,
   "Bounding User Contributions for User-Level Differentially Private Mean Estimation",
   arXiv:2502.04749 (v5), https://arxiv.org/abs/2502.04749v5. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Notation, Simplex/Annulus Geometry, and User-Level Datasets

This module formalizes Subsections II-A and II-B (`prelim.tex`) of V. Arvind Rameshwar and Anshoo
Tandon, *Bounding User Contributions for User-Level Differentially Private Mean Estimation*
(`arXiv:2502.04749v5`):

1. **Notation and simplex/annulus geometry** (Subsection II-A):
   - scalar interval projection $\Pi_{[a,b]}(x) := \min\{\max\{x, a\}, b\}$ (`intervalProj`);
   - vector $\ell_1$, $\ell_p$, and $\ell_\infty$ norms on $\mathbb{R}^d$ (`Fin d → ℝ`:
     `l1Norm`, `lpNorm`, `linfNorm`);
   - the $\ell_1$-projection relation $\mathbf{y} \in \arg\min_{\mathbf{b} \in \mathcal{X}}
     \lVert \mathbf{a} - \mathbf{b}\rVert_1$ (`IsL1Projection`);
   - the $d$-simplex $\Delta_M$ (`simplex`), its boundary $\delta_M$ (`simplexBoundary`), and the
     simplex annulus $\mathsf{A}_{\alpha,\beta} := (\Delta_\beta \setminus \Delta_\alpha) \cup
     \delta_\alpha$ (`annulus`).
2. **Problem formulation** (Subsection II-B):
   - heterogeneous user contribution counts $\{m_\ell : \ell \in [L]\}$ with maximum
     $m^\star = \max_\ell m_\ell$ (`maxContrib`), minimum $m_\star = \min_\ell m_\ell$
     (`minContrib`), and total sample count $\sum_{\ell=1}^L m_\ell$ (`totalSamples`);
   - bounded user-level datasets $\mathcal{D} = \{(\ell, \mathbf{x}_j^{(\ell)}) : \ell \in [L],
     j \in [m_\ell]\}$ (`Dataset`) with samples $\mathbf{x}_j^{(\ell)} \in \Delta_U$
     (`ValidDataset`), and the true sample mean
     $f(\mathcal{D}) = \frac{1}{\sum_{\ell'=1}^L m_{\ell'}} \sum_{\ell=1}^L \sum_{j=1}^{m_\ell}
     \mathbf{x}_j^{(\ell)}$ (`sampleMean`).

## Main declarations

- `Papers.arxiv_2502_04749.intervalProj`, `Papers.arxiv_2502_04749.l1Norm`,
  `Papers.arxiv_2502_04749.lpNorm`, `Papers.arxiv_2502_04749.linfNorm`,
  `Papers.arxiv_2502_04749.IsL1Projection`
- `Papers.arxiv_2502_04749.simplex`, `Papers.arxiv_2502_04749.simplexBoundary`,
  `Papers.arxiv_2502_04749.annulus`
- `Papers.arxiv_2502_04749.Dataset`, `Papers.arxiv_2502_04749.ValidDataset`,
  `Papers.arxiv_2502_04749.totalSamples`, `Papers.arxiv_2502_04749.maxContrib`,
  `Papers.arxiv_2502_04749.minContrib`, `Papers.arxiv_2502_04749.sampleMean`

## Source correspondence

- `prelim.tex:9` (Notation $\Pi_{[a,b]}$, $\lVert\cdot\rVert_p$, $\mathcal{X}(\mathbf{a})$,
  $\Delta_M$, $\delta_M$, $\mathsf{A}_{\alpha,\beta}$): `intervalProj`, `l1Norm`, `lpNorm`,
  `linfNorm`, `IsL1Projection`, `simplex`, `simplexBoundary`, `annulus`.
- `prelim.tex:30-39`: `Dataset`, `ValidDataset`,
  `totalSamples`, `maxContrib`, `minContrib`, `sampleMean`.

## Formalization Notes

None in Subsections II-A and II-B.
-/

public section

open Set
open scoped BigOperators

namespace Papers.arxiv_2502_04749

/-! ### Subsection II-A: Notation, norms, simplex, annulus, and $\ell_1$-projections -/

/-- Scalar interval projection $\Pi_{[a,b]}(x) := \min\{\max\{x, a\}, b\}$ onto $[a, b]$. -/
def intervalProj (a b x : ℝ) : ℝ :=
  min (max x a) b

/-- Unfolding formula for `intervalProj`. -/
lemma intervalProj_def (a b x : ℝ) : intervalProj a b x = min (max x a) b := by
  unfold intervalProj; rfl

/-- When $a \le b$, $\Pi_{[a,b]}(x)$ lies in the closed interval $[a, b]$. -/
lemma intervalProj_mem_Icc {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    intervalProj a b x ∈ Icc a b := by
  rw [intervalProj_def, mem_Icc]
  exact ⟨le_min (le_max_right x a) hab, min_le_right (max x a) b⟩

/-- Lower bound $a \le \Pi_{[a,b]}(x)$ for $a \le b$. -/
lemma le_intervalProj {a b : ℝ} (hab : a ≤ b) (x : ℝ) : a ≤ intervalProj a b x :=
  (intervalProj_mem_Icc hab x).1

/-- Upper bound $\Pi_{[a,b]}(x) \le b$. -/
lemma intervalProj_le (a b x : ℝ) : intervalProj a b x ≤ b :=
  min_le_right (max x a) b

/-- If $x \in [a, b]$, then $\Pi_{[a,b]}(x) = x$. -/
@[simp]
lemma intervalProj_eq_self {a b x : ℝ} (hx : x ∈ Icc a b) :
    intervalProj a b x = x := by
  rw [intervalProj_def, max_eq_left hx.1, min_eq_left hx.2]

/-- If $x \le a \le b$, then $\Pi_{[a,b]}(x) = a$. -/
lemma intervalProj_of_le_left {a b x : ℝ} (hab : a ≤ b) (hx : x ≤ a) :
    intervalProj a b x = a := by
  rw [intervalProj_def, max_eq_right hx, min_eq_left hab]

/-- If $a \le b \le x$, then $\Pi_{[a,b]}(x) = b$. -/
lemma intervalProj_of_right_le {a b x : ℝ} (hx : b ≤ x) :
    intervalProj a b x = b := by
  rw [intervalProj_def, min_eq_right (le_trans hx (le_max_left x a))]

/-- For $0 \le a \le b \le U$ and $x \in [0, U]$, the signed clipping error $x - \Pi_{[a,b]}(x)$
lies in $[-a, U - b]$. -/
lemma sub_intervalProj_mem_Icc {a b U x : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbU : b ≤ U)
    (hx : x ∈ Icc 0 U) :
    x - intervalProj a b x ∈ Icc (-a) (U - b) := by
  rw [mem_Icc]
  rcases lt_or_ge x a with hxa | hax
  · rw [intervalProj_of_le_left hab hxa.le]
    exact ⟨by linarith [hx.1], by linarith [hxa.le, hab, hbU]⟩
  · rcases le_or_gt x b with hxb | hbx
    · rw [intervalProj_eq_self ⟨hax, hxb⟩, sub_self]
      exact ⟨by linarith, by linarith⟩
    · rw [intervalProj_of_right_le hbx.le]
      exact ⟨by linarith [ha, hbx.le], by linarith [hx.2]⟩

/-- For $0 \le a \le b \le U$ and $x \in [0, U]$, $|x - \Pi_{[a,b]}(x)| \le \max\{a, U - b\}$. -/
lemma abs_sub_intervalProj_le {a b U x : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbU : b ≤ U)
    (hx : x ∈ Icc 0 U) :
    |x - intervalProj a b x| ≤ max a (U - b) := by
  have hmem := sub_intervalProj_mem_Icc ha hab hbU hx
  rw [abs_le]
  exact ⟨by linarith [le_max_left a (U - b), hmem.1],
    by linarith [le_max_right a (U - b), hmem.2]⟩

/-- The $\ell_1$-norm $\lVert \mathbf{x}\rVert_1 := \sum_{i=1}^d |x_i|$ on $\mathbb{R}^d$
(`Fin d → ℝ`). -/
def l1Norm {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, |x i|

/-- Unfolding formula for `l1Norm`. -/
lemma l1Norm_def {d : ℕ} (x : Fin d → ℝ) : l1Norm x = ∑ i : Fin d, |x i| := by
  unfold l1Norm; rfl

/-- The $\ell_p$-norm $\lVert \mathbf{x}\rVert_p := (\sum_{i=1}^d |x_i|^p)^{1/p}$ on
$\mathbb{R}^d$. -/
noncomputable def lpNorm {d : ℕ} (p : ℕ) (x : Fin d → ℝ) : ℝ :=
  (∑ i : Fin d, |x i| ^ p) ^ (1 / (p : ℝ))

/-- Unfolding formula for `lpNorm`. -/
lemma lpNorm_def {d : ℕ} (p : ℕ) (x : Fin d → ℝ) :
    lpNorm p x = (∑ i : Fin d, |x i| ^ p) ^ (1 / (p : ℝ)) := by
  unfold lpNorm; rfl

/-- For $p = 1$, `lpNorm 1 x` coincides with `l1Norm x`. -/
@[simp]
lemma lpNorm_one {d : ℕ} (x : Fin d → ℝ) : lpNorm 1 x = l1Norm x := by
  simp [lpNorm_def, l1Norm_def]

/-- The $\ell_\infty$-norm $\lVert \mathbf{x}\rVert_\infty := \max_{1 \le i \le d} |x_i|$ on
$\mathbb{R}^d$. -/
noncomputable def linfNorm {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  ⨆ i : Fin d, |x i|

/-- Unfolding formula for `linfNorm`. -/
lemma linfNorm_def {d : ℕ} (x : Fin d → ℝ) : linfNorm x = ⨆ i : Fin d, |x i| := by
  unfold linfNorm; rfl

/-- Nonnegativity of the $\ell_1$-norm. -/
lemma l1Norm_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ l1Norm x := by
  rw [l1Norm_def]
  exact Finset.sum_nonneg fun i _ ↦ abs_nonneg (x i)

/-- The $\ell_1$-norm of the zero vector is $0$. -/
@[simp]
lemma l1Norm_zero {d : ℕ} : l1Norm (0 : Fin d → ℝ) = 0 := by
  simp [l1Norm_def]

/-- Symmetry of the $\ell_1$-norm under negation. -/
@[simp]
lemma l1Norm_neg {d : ℕ} (x : Fin d → ℝ) : l1Norm (-x) = l1Norm x := by
  simp [l1Norm_def]

/-- Symmetry of $\ell_1$-distance: $\lVert \mathbf{x} - \mathbf{y}\rVert_1 =
\lVert \mathbf{y} - \mathbf{x}\rVert_1$. -/
lemma l1Norm_sub_comm {d : ℕ} (x y : Fin d → ℝ) : l1Norm (x - y) = l1Norm (y - x) := by
  simp_rw [l1Norm_def, Pi.sub_apply, abs_sub_comm]

/-- Homogeneity of the $\ell_1$-norm under scalar multiplication. -/
lemma l1Norm_smul {d : ℕ} (c : ℝ) (x : Fin d → ℝ) : l1Norm (c • x) = |c| * l1Norm x := by
  simp_rw [l1Norm_def, Pi.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum]

/-- Triangle inequality for the $\ell_1$-norm. -/
lemma l1Norm_add_le {d : ℕ} (x y : Fin d → ℝ) : l1Norm (x + y) ≤ l1Norm x + l1Norm y := by
  rw [l1Norm_def, l1Norm_def, l1Norm_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ abs_add_le (x i) (y i)

/-- Triangle inequality for $\ell_1$-distances:
$\lVert \mathbf{x} - \mathbf{z}\rVert_1 \le \lVert \mathbf{x} - \mathbf{y}\rVert_1 +
\lVert \mathbf{y} - \mathbf{z}\rVert_1$. -/
lemma l1Norm_sub_le {d : ℕ} (x y z : Fin d → ℝ) :
    l1Norm (x - z) ≤ l1Norm (x - y) + l1Norm (y - z) := by
  have h : x - z = (x - y) + (y - z) := (sub_add_sub_cancel x y z).symm
  rw [h]
  exact l1Norm_add_le (x - y) (y - z)

/-- Finite-sum triangle inequality for the $\ell_1$-norm. -/
lemma l1Norm_sum_le {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → (Fin d → ℝ)) :
    l1Norm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l1Norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (l1Norm_add_le (f a) (∑ i ∈ s, f i)).trans (add_le_add_right ih _)

/-- Positive definiteness of the $\ell_1$-norm: $\lVert \mathbf{x}\rVert_1 = 0 \leftrightarrow
\mathbf{x} = 0$. -/
@[simp]
lemma l1Norm_eq_zero_iff {d : ℕ} (x : Fin d → ℝ) : l1Norm x = 0 ↔ x = 0 := by
  rw [l1Norm_def, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ abs_nonneg (x i))]
  simp [funext_iff]

/-- For a coordinatewise nonnegative vector $\mathbf{x} \in \mathbb{R}^d$,
$\lVert \mathbf{x}\rVert_1 = \sum_{i=1}^d x_i$. -/
lemma l1Norm_eq_sum_of_nonneg {d : ℕ} {x : Fin d → ℝ} (hx : ∀ i, 0 ≤ x i) :
    l1Norm x = ∑ i : Fin d, x i := by
  rw [l1Norm_def]
  exact Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hx i)

/-- The $\ell_1$-projection relation $\mathbf{y} = \mathcal{X}(\mathbf{a}) \in
\arg\min_{\mathbf{b} \in \mathcal{X}} \lVert \mathbf{a} - \mathbf{b}\rVert_1$. -/
def IsL1Projection {d : ℕ} (X : Set (Fin d → ℝ)) (a y : Fin d → ℝ) : Prop :=
  y ∈ X ∧ ∀ b ∈ X, l1Norm (a - y) ≤ l1Norm (a - b)

/-- Unfolding formula for `IsL1Projection`. -/
lemma isL1Projection_def {d : ℕ} (X : Set (Fin d → ℝ)) (a y : Fin d → ℝ) :
    IsL1Projection X a y = (y ∈ X ∧ ∀ b ∈ X, l1Norm (a - y) ≤ l1Norm (a - b)) := by
  unfold IsL1Projection; rfl

/-- Characterization of `IsL1Projection`. -/
@[simp, grind =]
lemma isL1Projection_iff {d : ℕ} (X : Set (Fin d → ℝ)) (a y : Fin d → ℝ) :
    IsL1Projection X a y ↔ y ∈ X ∧ ∀ b ∈ X, l1Norm (a - y) ≤ l1Norm (a - b) := by
  rw [isL1Projection_def]

/-- Constructor for `IsL1Projection` without unfolding `IsL1Projection`. -/
lemma isL1Projection_mk {d : ℕ} {X : Set (Fin d → ℝ)} {a y : Fin d → ℝ}
    (hmem : y ∈ X) (hle : ∀ b ∈ X, l1Norm (a - y) ≤ l1Norm (a - b)) :
    IsL1Projection X a y :=
  (isL1Projection_iff X a y).mpr ⟨hmem, hle⟩

/-- An $\ell_1$-projection onto $\mathcal{X}$ belongs to $\mathcal{X}$. -/
lemma isL1Projection_mem {d : ℕ} {X : Set (Fin d → ℝ)} {a y : Fin d → ℝ}
    (h : IsL1Projection X a y) : y ∈ X := (isL1Projection_iff _ _ _).mp h |>.1

/-- An $\ell_1$-projection minimizes $\ell_1$-distance to $\mathbf{a}$ over $\mathcal{X}$. -/
lemma isL1Projection_le {d : ℕ} {X : Set (Fin d → ℝ)} {a y b : Fin d → ℝ}
    (h : IsL1Projection X a y) (hb : b ∈ X) : l1Norm (a - y) ≤ l1Norm (a - b) :=
  ((isL1Projection_iff _ _ _).mp h).2 b hb

/-- If $\mathbf{a} \in \mathcal{X}$, then $\mathbf{y}$ is an $\ell_1$-projection of $\mathbf{a}$
onto $\mathcal{X}$ if and only if $\mathbf{y} = \mathbf{a}$. -/
lemma isL1Projection_of_mem_iff {d : ℕ} {X : Set (Fin d → ℝ)} {a y : Fin d → ℝ} (ha : a ∈ X) :
    IsL1Projection X a y ↔ y = a := by
  constructor
  · intro h
    have hle := isL1Projection_le h ha
    rw [sub_self, l1Norm_zero] at hle
    have h0 : l1Norm (a - y) = 0 := le_antisymm hle (l1Norm_nonneg (a - y))
    exact (sub_eq_zero.mp ((l1Norm_eq_zero_iff (a - y)).mp h0)).symm
  · rintro rfl
    exact isL1Projection_mk ha fun b _ ↦ by rw [sub_self, l1Norm_zero]; exact l1Norm_nonneg (y - b)

/-- The $d$-simplex $\Delta_M := \{\mathbf{a} \in \mathbb{R}^d : \sum_{i=1}^d a_i \le M,\
a_i \ge 0 \text{ for all } i \in [d]\}$. -/
def simplex (d : ℕ) (M : ℝ) : Set (Fin d → ℝ) :=
  {a | (∀ i : Fin d, 0 ≤ a i) ∧ ∑ i : Fin d, a i ≤ M}

/-- The simplex boundary $\delta_M := \{\mathbf{a} \in \mathbb{R}^d : \sum_{i=1}^d a_i = M,\
a_i \ge 0 \text{ for all } i \in [d]\}$. -/
def simplexBoundary (d : ℕ) (M : ℝ) : Set (Fin d → ℝ) :=
  {a | (∀ i : Fin d, 0 ≤ a i) ∧ ∑ i : Fin d, a i = M}

/-- The simplex annulus $\mathsf{A}_{\alpha,\beta} := (\Delta_\beta \setminus \Delta_\alpha) \cup
\delta_\alpha$ for $0 \le \alpha \le \beta$. -/
def annulus (d : ℕ) (α β : ℝ) : Set (Fin d → ℝ) :=
  (simplex d β \ simplex d α) ∪ simplexBoundary d α

/-- Membership characterization for `simplex d M`. -/
@[simp, grind =]
lemma mem_simplex_iff {d : ℕ} {M : ℝ} {a : Fin d → ℝ} :
    a ∈ simplex d M ↔ (∀ i : Fin d, 0 ≤ a i) ∧ ∑ i : Fin d, a i ≤ M := by
  unfold simplex; rfl

/-- Membership characterization for `simplexBoundary d M`. -/
@[simp, grind =]
lemma mem_simplexBoundary_iff {d : ℕ} {M : ℝ} {a : Fin d → ℝ} :
    a ∈ simplexBoundary d M ↔ (∀ i : Fin d, 0 ≤ a i) ∧ ∑ i : Fin d, a i = M := by
  unfold simplexBoundary; rfl

/-- Coordinatewise nonnegativity for points in `simplex d M`. -/
lemma simplex_nonneg {d : ℕ} {M : ℝ} {a : Fin d → ℝ} (ha : a ∈ simplex d M) (i : Fin d) :
    0 ≤ a i :=
  ((mem_simplex_iff).mp ha).1 i

/-- Sum bound for points in `simplex d M`. -/
lemma simplex_sum_le {d : ℕ} {M : ℝ} {a : Fin d → ℝ} (ha : a ∈ simplex d M) :
    ∑ i : Fin d, a i ≤ M :=
  ((mem_simplex_iff).mp ha).2

/-- Constructor for membership in `simplex d M`. -/
lemma mem_simplex_mk {d : ℕ} {M : ℝ} {a : Fin d → ℝ}
    (h1 : ∀ i : Fin d, 0 ≤ a i) (h2 : ∑ i : Fin d, a i ≤ M) : a ∈ simplex d M :=
  mem_simplex_iff.mpr ⟨h1, h2⟩

/-- Coordinatewise nonnegativity for points in `simplexBoundary d M`. -/
lemma simplexBoundary_nonneg {d : ℕ} {M : ℝ} {a : Fin d → ℝ} (ha : a ∈ simplexBoundary d M)
    (i : Fin d) : 0 ≤ a i :=
  ((mem_simplexBoundary_iff).mp ha).1 i

/-- Sum equality for points in `simplexBoundary d M`. -/
lemma simplexBoundary_sum_eq {d : ℕ} {M : ℝ} {a : Fin d → ℝ} (ha : a ∈ simplexBoundary d M) :
    ∑ i : Fin d, a i = M :=
  ((mem_simplexBoundary_iff).mp ha).2

/-- Constructor for membership in `simplexBoundary d M`. -/
lemma mem_simplexBoundary_mk {d : ℕ} {M : ℝ} {a : Fin d → ℝ}
    (h1 : ∀ i : Fin d, 0 ≤ a i) (h2 : ∑ i : Fin d, a i = M) : a ∈ simplexBoundary d M :=
  mem_simplexBoundary_iff.mpr ⟨h1, h2⟩

/-- Unfolding formula for `annulus`. -/
lemma annulus_def (d : ℕ) (α β : ℝ) :
    annulus d α β = (simplex d β \ simplex d α) ∪ simplexBoundary d α := by
  unfold annulus; rfl

/-- When $\alpha \le \beta$, $\mathbf{a} \in \mathsf{A}_{\alpha,\beta}$ if and only if
$a_i \ge 0$ for all $i$ and $\alpha \le \sum_{i=1}^d a_i \le \beta$. -/
@[simp]
lemma mem_annulus_iff {d : ℕ} {α β : ℝ} (hαβ : α ≤ β) {a : Fin d → ℝ} :
    a ∈ annulus d α β ↔ (∀ i : Fin d, 0 ≤ a i) ∧ α ≤ ∑ i : Fin d, a i ∧ ∑ i : Fin d, a i ≤ β := by
  simp only [annulus_def, mem_union, mem_sdiff, mem_simplex_iff, mem_simplexBoundary_iff, not_and,
    not_le]
  constructor
  · rintro (⟨⟨hpos, hle⟩, hgt⟩ | ⟨hpos, heq⟩)
    · exact ⟨hpos, (hgt hpos).le, hle⟩
    · exact ⟨hpos, heq.ge, heq.trans_le hαβ⟩
  · rintro ⟨hpos, hge, hle⟩
    rcases eq_or_lt_of_le hge with heq | hgt
    · exact Or.inr ⟨hpos, heq.symm⟩
    · exact Or.inl ⟨⟨hpos, hle⟩, fun _ ↦ hgt⟩

/-- For $\mathbf{a} \in \Delta_M$, $\lVert \mathbf{a}\rVert_1 = \sum_{i=1}^d a_i$. -/
lemma l1Norm_eq_sum_of_mem_simplex {d : ℕ} {M : ℝ} {a : Fin d → ℝ} (ha : a ∈ simplex d M) :
    l1Norm a = ∑ i : Fin d, a i :=
  l1Norm_eq_sum_of_nonneg ha.1

/-- For $\mathbf{a} \in \Delta_M$, $\lVert \mathbf{a}\rVert_1 \le M$. -/
lemma l1Norm_le_of_mem_simplex {d : ℕ} {M : ℝ} {a : Fin d → ℝ} (ha : a ∈ simplex d M) :
    l1Norm a ≤ M := by
  rw [l1Norm_eq_sum_of_mem_simplex ha]
  exact ha.2

/-- For $\mathbf{a} \in \delta_M$, $\lVert \mathbf{a}\rVert_1 = M$. -/
lemma l1Norm_eq_of_mem_simplexBoundary {d : ℕ} {M : ℝ} {a : Fin d → ℝ}
    (ha : a ∈ simplexBoundary d M) : l1Norm a = M := by
  rw [l1Norm_eq_sum_of_nonneg ha.1, ha.2]

/-- The simplex boundary $\delta_M$ is contained in $\Delta_M$. -/
lemma simplexBoundary_subset_simplex {d : ℕ} {M : ℝ} :
    simplexBoundary d M ⊆ simplex d M := fun _ ha ↦ ⟨ha.1, ha.2.le⟩

/-- Monotonicity of $\Delta_M$ in $M$. -/
lemma simplex_mono {d : ℕ} {M₁ M₂ : ℝ} (hM : M₁ ≤ M₂) :
    simplex d M₁ ⊆ simplex d M₂ := fun _ ha ↦ ⟨ha.1, ha.2.trans hM⟩

/-- For $\alpha \le \beta$, $\mathsf{A}_{\alpha,\beta} \subseteq \Delta_\beta$. -/
lemma annulus_subset_simplex {d : ℕ} {α β : ℝ} (hαβ : α ≤ β) :
    annulus d α β ⊆ simplex d β := by
  intro a ha
  rw [mem_annulus_iff hαβ] at ha
  exact ⟨ha.1, ha.2.2⟩

/-- For $\alpha \le \beta$, $\delta_\alpha \subseteq \mathsf{A}_{\alpha,\beta}$. -/
lemma simplexBoundary_left_subset_annulus {d : ℕ} {α β : ℝ} :
    simplexBoundary d α ⊆ annulus d α β := by
  rw [annulus_def]
  exact subset_union_right

/-- For $\alpha \le \beta$, $\delta_\beta \subseteq \mathsf{A}_{\alpha,\beta}$. -/
lemma simplexBoundary_right_subset_annulus {d : ℕ} {α β : ℝ} (hαβ : α ≤ β) :
    simplexBoundary d β ⊆ annulus d α β := by
  intro a ha
  rw [mem_annulus_iff hαβ]
  exact ⟨ha.1, ha.2.symm ▸ hαβ, ha.2.le⟩

/-- For $M \ge 0$, the zero vector lies in $\Delta_M$. -/
lemma zero_mem_simplex {d : ℕ} {M : ℝ} (hM : 0 ≤ M) : (0 : Fin d → ℝ) ∈ simplex d M := by
  simp [hM]

/-- The $d$-simplex $\Delta_M$ is convex. -/
lemma convex_simplex (d : ℕ) (M : ℝ) : Convex ℝ (simplex d M) := by
  intro x hx y hy u v hu hv huv
  refine ⟨fun i ↦ add_nonneg (mul_nonneg hu (hx.1 i)) (mul_nonneg hv (hy.1 i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  calc
    u * ∑ i : Fin d, x i + v * ∑ i : Fin d, y i ≤ u * M + v * M :=
      add_le_add (mul_le_mul_of_nonneg_left hx.2 hu) (mul_le_mul_of_nonneg_left hy.2 hv)
    _ = (u + v) * M := by ring
    _ = M := by rw [huv, one_mul]

/-- The simplex boundary $\delta_M$ is convex. -/
lemma convex_simplexBoundary (d : ℕ) (M : ℝ) : Convex ℝ (simplexBoundary d M) := by
  intro x hx y hy u v hu hv huv
  refine ⟨fun i ↦ add_nonneg (mul_nonneg hu (hx.1 i)) (mul_nonneg hv (hy.1 i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hx.2, hy.2]
  calc
    u * M + v * M = (u + v) * M := by ring
    _ = M := by rw [huv, one_mul]

/-! ### Subsection II-B: Problem formulation and sample mean -/

/-- A user-level dataset with $L$ users, where user $\ell \in \mathrm{Fin}\,L$ contributes
$m_\ell$ vectors in $\mathbb{R}^d$. -/
abbrev Dataset (L d : ℕ) (m : Fin L → ℕ) : Type :=
  ∀ l : Fin L, Fin (m l) → (Fin d → ℝ)

/-- The universal set $\mathsf{D}$ of valid bounded datasets in which every sample
$\mathbf{x}_j^{(\ell)}$ lies in the $d$-simplex $\Delta_U$. -/
def ValidDataset (L d : ℕ) (m : Fin L → ℕ) (U : ℝ) : Set (Dataset L d m) :=
  {D | ∀ l : Fin L, ∀ j : Fin (m l), D l j ∈ simplex d U}

/-- Membership characterization for `ValidDataset`. -/
@[simp, grind =]
lemma mem_validDataset_iff {L d : ℕ} {m : Fin L → ℕ} {U : ℝ} {D : Dataset L d m} :
    D ∈ ValidDataset L d m U ↔ ∀ l : Fin L, ∀ j : Fin (m l), D l j ∈ simplex d U := by
  unfold ValidDataset; rfl

/-- For $U \ge 0$, the zero dataset belongs to `ValidDataset L d m U`. -/
lemma zero_mem_validDataset {L d : ℕ} {m : Fin L → ℕ} {U : ℝ} (hU : 0 ≤ U) :
    (0 : Dataset L d m) ∈ ValidDataset L d m U :=
  fun _ _ ↦ zero_mem_simplex hU

/-- For $U \ge 0$, `ValidDataset L d m U` is nonempty. -/
lemma validDataset_nonempty {L d : ℕ} {m : Fin L → ℕ} {U : ℝ} (hU : 0 ≤ U) :
    (ValidDataset L d m U).Nonempty :=
  ⟨0, zero_mem_validDataset hU⟩

/-- Total number of records $\sum_{\ell=1}^L m_\ell$ across all users in the dataset. -/
def totalSamples {L : ℕ} (m : Fin L → ℕ) : ℕ :=
  ∑ l : Fin L, m l

/-- Unfolding formula for `totalSamples`. -/
lemma totalSamples_def {L : ℕ} (m : Fin L → ℕ) : totalSamples m = ∑ l : Fin L, m l := by
  unfold totalSamples; rfl

/-- When $L \ge 1$ and every user contributes at least one record ($m_\ell \ge 1$), the total
number of samples is strictly positive. -/
lemma totalSamples_pos {L : ℕ} [NeZero L] {m : Fin L → ℕ} (hm : ∀ l : Fin L, 0 < m l) :
    0 < totalSamples m := by
  rw [totalSamples_def]
  have h0 : (0 : Fin L) ∈ Finset.univ := Finset.mem_univ 0
  exact Finset.sum_pos (fun l _ ↦ hm l) ⟨0, h0⟩

/-- Maximum number of records $m^\star := \max_{\ell \in [L]} m_\ell$ contributed by a single
user. -/
def maxContrib {L : ℕ} (m : Fin L → ℕ) : ℕ :=
  Finset.univ.sup m

/-- Unfolding formula for `maxContrib`. -/
lemma maxContrib_def {L : ℕ} (m : Fin L → ℕ) : maxContrib m = Finset.univ.sup m := by
  unfold maxContrib; rfl

/-- Every user's contribution count $m_\ell$ is at most $m^\star$. -/
lemma le_maxContrib {L : ℕ} (m : Fin L → ℕ) (l : Fin L) : m l ≤ maxContrib m := by
  rw [maxContrib_def]
  exact Finset.le_sup (Finset.mem_univ l)

/-- Minimum number of records $m_\star := \min_{\ell \in [L]} m_\ell$ contributed by a single
user (for $L \ge 1$). -/
def minContrib {L : ℕ} [NeZero L] (m : Fin L → ℕ) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty m

/-- Unfolding formula for `minContrib`. -/
lemma minContrib_def {L : ℕ} [NeZero L] (m : Fin L → ℕ) :
    minContrib m = Finset.univ.inf' Finset.univ_nonempty m := by
  unfold minContrib; rfl

/-- Every user's contribution count $m_\ell$ is at least $m_\star$. -/
lemma minContrib_le {L : ℕ} [NeZero L] (m : Fin L → ℕ) (l : Fin L) : minContrib m ≤ m l := by
  rw [minContrib_def]
  exact Finset.inf'_le m (Finset.mem_univ l)

/-- The true sample mean
$f(\mathcal{D}) := \frac{1}{\sum_{\ell'=1}^L m_{\ell'}} \sum_{\ell=1}^L \sum_{j=1}^{m_\ell}
\mathbf{x}_j^{(\ell)}$. -/
noncomputable def sampleMean {L d : ℕ} (m : Fin L → ℕ) (D : Dataset L d m) : Fin d → ℝ :=
  ((totalSamples m : ℝ)⁻¹) • ∑ l : Fin L, ∑ j : Fin (m l), D l j

/-- Unfolding formula for `sampleMean`. -/
lemma sampleMean_def {L d : ℕ} (m : Fin L → ℕ) (D : Dataset L d m) :
    sampleMean m D = ((totalSamples m : ℝ)⁻¹) • ∑ l : Fin L, ∑ j : Fin (m l), D l j := by
  unfold sampleMean; rfl

/-- Coordinate evaluation of `sampleMean`. -/
@[simp]
lemma sampleMean_apply {L d : ℕ} (m : Fin L → ℕ) (D : Dataset L d m) (i : Fin d) :
    sampleMean m D i = (∑ l : Fin L, ∑ j : Fin (m l), D l j i) / (totalSamples m : ℝ) := by
  simp [sampleMean_def, div_eq_inv_mul]

/-- A collection of clipping parameters $\{a_j^{(\ell)}, b_j^{(\ell)}\}$ for $L$ users with sample
counts $m_\ell$ and bound $U$, satisfying $0 \le a_j^{(\ell)} \le b_j^{(\ell)} \le U$ for all
$\ell \in [L]$ and $j \in [m_\ell]$. -/
@[ext]
structure ClippingParams (L : ℕ) (m : Fin L → ℕ) (U : ℝ) where
  /-- Lower annulus radii $a_j^{(\ell)}$. -/
  a : ∀ l : Fin L, Fin (m l) → ℝ
  /-- Upper annulus radii $b_j^{(\ell)}$. -/
  b : ∀ l : Fin L, Fin (m l) → ℝ
  /-- Nonnegativity $0 \le a_j^{(\ell)}$. -/
  a_nonneg : ∀ l j, 0 ≤ a l j
  /-- Ordering $a_j^{(\ell)} \le b_j^{(\ell)}$. -/
  a_le_b : ∀ l j, a l j ≤ b l j
  /-- Upper bound $b_j^{(\ell)} \le U$. -/
  b_le_U : ∀ l j, b l j ≤ U

/-- For any valid `ClippingParams`, $0 \le b_j^{(\ell)}$. -/
lemma ClippingParams.b_nonneg {L : ℕ} {m : Fin L → ℕ} {U : ℝ} (P : ClippingParams L m U)
    (l : Fin L) (j : Fin (m l)) : 0 ≤ P.b l j :=
  (P.a_nonneg l j).trans (P.a_le_b l j)

/-- For any valid `ClippingParams`, $a_j^{(\ell)} \le U$. -/
lemma ClippingParams.a_le_U {L : ℕ} {m : Fin L → ℕ} {U : ℝ} (P : ClippingParams L m U)
    (l : Fin L) (j : Fin (m l)) : P.a l j ≤ U :=
  (P.a_le_b l j).trans (P.b_le_U l j)

end Papers.arxiv_2502_04749
