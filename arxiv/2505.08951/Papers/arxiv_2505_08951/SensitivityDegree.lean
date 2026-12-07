module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sara Asensio, Yuval Filmus, Ignacio
   García-Marco, Kolja Knauer, "Sensitivity and Hamming graphs", arXiv:2505.08951v1,
   https://arxiv.org/abs/2505.08951v1, DOI: https://doi.org/10.1002/jgt.70034. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import PaperLib.RingTheory.MvPolynomial.GridInterpolation

import PaperLib.Combinatorics.BooleanFunction.Tribes

/-!
# Lower Bounding Sensitivity by Degree on Cartesian Real Grids

This module formalizes Theorem 1.2 and Section 4 (*Lower bounding sensitivity by degree*) of
Sara Asensio, Yuval Filmus, Ignacio García-Marco, and Kolja Knauer, *Sensitivity and Hamming
graphs* (`arXiv:2505.08951v1`), establishing polynomial degree complexity, local and global Hamming
sensitivity, the general real-grid Sensitivity Theorem, its $m$-ary specialization, and the
Kronecker-delta polarized square-tribes sharpness construction for functions $f : A^n \to B$
between finite subsets $A, B \subseteq \mathbb{R}$:

1. **Polynomial representation, uniqueness, and degree minimality on $A^n \to B$**:
   `RepresentsOnGrid`, the canonical Cartesian-grid Lagrange interpolant `gridPoly`, uniqueness
   among polynomials of coordinate degree at most $|A| - 1$
   (`eq_gridPoly_of_degreeOf_lt_of_representsOnGrid`,
   `eq_gridPoly_of_degreeOf_le_of_representsOnGrid`,
   `existsUnique_poly_degreeOf_le_representsOnGrid`), total-degree minimality
   (`totalDegree_gridPoly_le_of_representsOnGrid`), and the exact grid polynomial degree
   `gridDegree` (`gridDegree_le_totalDegree_of_representsOnGrid`, `gridDegree_le_pred_card_mul`,
   `gridDegree_eq_zero_of_card_le_one`).
2. **Hamming distance, local sensitivity, and global sensitivity on $A^n \to B$**:
   pointwise sensitivity `gridLocalSensitivity` and global sensitivity `gridSensitivity`, graph
   neighbor and shortest-path distance bridges to `SimpleGraph.hammingGraph (Fin n) A`
   (`gridLocalSensitivity_eq_card_neighborFinset_filter`,
   `gridLocalSensitivity_eq_card_dist_eq_one_filter`), attainment and `sSup` characterizations on
   nonempty alphabets (`exists_gridLocalSensitivity_eq_gridSensitivity`,
   `gridSensitivity_eq_sSup_range`), and the maximum-degree upper bound
   `gridSensitivity_le_pred_card_mul`.
3. **General Real-Grid and $m$-ary Sensitivity Theorems**:
   Kronecker-delta range decomposition over $B$, uniform-grid support-size extraction, two-point
   Boolean subcube multilinear reduction, and upstream
   `Cslib.QueryComplexity.degree_le_sensitivity_sq` (via
   `PaperLib.BooleanFunction.totalDegree_multilinearExtension_le_sensitivity_sq`) yield the
   unconditional quadratic bound `gridDegree_le_pred_card_mul_sq_gridSensitivity`, the exact
   radical inequality `thm_sensitivityConjecture` ($\sqrt{\deg(f) / (|A| - 1)} \le s(f)$ for
   $|A| \ge 2$), and its specialization `thm_mArySensitivityConjecture` on `mAryAlphabet m`
   ($m \ge 2$).
4. **Kronecker-delta lifted square-tribes sharpness family and intended-domain witness**:
   `liftedSquareTribes` polarizes the $s \times s$ disjoint-block tribes function
   `PaperLib.BooleanFunction.blockTribes` so maximum sensitivity is attained at $(1, \dots, 1)$
   and lifts it along coordinate nodal indicators $[x_j = a]$, achieving
   $\deg(F) = (|A| - 1) s^2$ and $s(F) = (|A| - 1) s = \sqrt{(|A| - 1) \deg(F)}$
   (`exists_gridFunction_deg_and_sensitivity_eq`, `prop_ub`, `prop_ub_of_nonempty`), together with
   the concrete ternary 4-variable joint witness `ternary_four_sensitivity_degree_witness`
   ($\deg(F) = 8$, $s(F) = 4$).

## Main definitions

* `Papers.arxiv_2505_08951.RepresentsOnGrid`, `Papers.arxiv_2505_08951.gridPoly`,
  `Papers.arxiv_2505_08951.gridDegree`: polynomial representation, canonical Lagrange interpolant,
  and exact degree on $A^n \to B$.
* `Papers.arxiv_2505_08951.gridLocalSensitivity`, `Papers.arxiv_2505_08951.gridSensitivity`:
  pointwise and global Hamming sensitivity on $A^n \to B$.
* `Papers.arxiv_2505_08951.mAryAlphabet`: canonical $m$-ary alphabet
  $\{0, \dots, m - 1\} \subseteq \mathbb{R}$.
* `Papers.arxiv_2505_08951.liftedSquareTribes`: Kronecker-delta lifted polarized $s \times s$
  tribes function on $A^n \to B$.

## Main results

* `Papers.arxiv_2505_08951.existsUnique_poly_degreeOf_le_representsOnGrid`,
  `Papers.arxiv_2505_08951.totalDegree_gridPoly_le_of_representsOnGrid`: uniqueness and
  total-degree minimality of `gridPoly`.
* `Papers.arxiv_2505_08951.gridDegree_le_pred_card_mul_sq_gridSensitivity`,
  `Papers.arxiv_2505_08951.thm_sensitivityConjecture`,
  `Papers.arxiv_2505_08951.thm_mArySensitivityConjecture`: Theorem 1.2 (restated in Section 4) and
  its $m$-ary specialization (`main2.tex:109-111, 572-608`).
* `Papers.arxiv_2505_08951.gridDegree_liftedSquareTribes`,
  `Papers.arxiv_2505_08951.gridSensitivity_liftedSquareTribes`,
  `Papers.arxiv_2505_08951.exists_gridFunction_deg_and_sensitivity_eq`,
  `Papers.arxiv_2505_08951.prop_ub`, `Papers.arxiv_2505_08951.prop_ub_of_nonempty`,
  `Papers.arxiv_2505_08951.ternary_four_sensitivity_degree_witness`: Proposition 4.3
  (`main2.tex:614-628`) and concrete ternary 4-variable joint witness.
-/

public section

namespace Papers.arxiv_2505_08951

open Cslib Cslib.BitString
open _root_.SimpleGraph

/-! ### 1. Polynomial Representation, Uniqueness, and Degree Minimality on $A^n \to B$ -/

section GridDegree

/-- A real multivariate polynomial $p \in \mathbb{R}[X_1, \dots, X_n]$ represents a grid function
$f : A^n \to B$ if $p(x_1, \dots, x_n) = f(x)$ holds at every point $x \in A^n$. -/
def RepresentsOnGrid {n : ℕ} {A B : Finset ℝ} (p : MvPolynomial (Fin n) ℝ)
    (f : (Fin n → A) → B) : Prop :=
  ∀ x : Fin n → A, p.eval (fun i ↦ (x i : ℝ)) = (f x : ℝ)

/-- `RepresentsOnGrid p f` holds if and only if $p$ evaluates to $f(x)$ at every $x \in A^n$. -/
lemma representsOnGrid_iff {n : ℕ} {A B : Finset ℝ} {p : MvPolynomial (Fin n) ℝ}
    {f : (Fin n → A) → B} :
    RepresentsOnGrid p f ↔ ∀ x : Fin n → A, p.eval (fun i ↦ (x i : ℝ)) = (f x : ℝ) :=
  Iff.rfl

/-- Canonical multivariate Lagrange interpolating polynomial in $\mathbb{R}[X_1, \dots, X_n]$
representing $f : A^n \to B$ with individual coordinate degree at most $|A| - 1$. -/
noncomputable def gridPoly {n : ℕ} {A B : Finset ℝ} (f : (Fin n → A) → B) :
    MvPolynomial (Fin n) ℝ :=
  PaperLib.MvPolynomial.gridInterpPoly (fun _ ↦ A) (fun x ↦ (f x : ℝ))

/-- Evaluating `gridPoly f` at any grid point $x \in A^n$ recovers $f(x)$. -/
@[simp]
lemma eval_gridPoly {n : ℕ} {A B : Finset ℝ} (f : (Fin n → A) → B) (x : Fin n → A) :
    (gridPoly f).eval (fun i ↦ (x i : ℝ)) = (f x : ℝ) :=
  PaperLib.MvPolynomial.eval_gridInterpPoly (fun _ ↦ A) (fun y ↦ (f y : ℝ)) x

/-- `gridPoly f` represents $f$ on the Cartesian grid $A^n$. -/
lemma representsOnGrid_gridPoly {n : ℕ} {A B : Finset ℝ} (f : (Fin n → A) → B) :
    RepresentsOnGrid (gridPoly f) f :=
  fun x ↦ eval_gridPoly f x

/-- Every coordinate degree of `gridPoly f` is at most $|A| - 1$. -/
lemma degreeOf_gridPoly_le {n : ℕ} {A B : Finset ℝ} (f : (Fin n → A) → B) (i : Fin n) :
    (gridPoly f).degreeOf i ≤ A.card - 1 :=
  PaperLib.MvPolynomial.degreeOf_gridInterpPoly_le (fun _ ↦ A) (fun y ↦ (f y : ℝ)) i

/-- When $A$ is nonempty, every coordinate degree of `gridPoly f` is strictly less than $|A|$. -/
lemma degreeOf_gridPoly_lt {n : ℕ} {A B : Finset ℝ} (hA : A.Nonempty) (f : (Fin n → A) → B)
    (i : Fin n) :
    (gridPoly f).degreeOf i < A.card :=
  PaperLib.MvPolynomial.degreeOf_gridInterpPoly_lt (fun y ↦ (f y : ℝ)) (i := i) hA

/-- Any polynomial $p \in \mathbb{R}[X_1, \dots, X_n]$ with individual coordinate degree strictly
less than $|A|$ that represents $f : A^n \to B$ coincides with `gridPoly f`. -/
theorem eq_gridPoly_of_degreeOf_lt_of_representsOnGrid {n : ℕ} {A B : Finset ℝ}
    {p : MvPolynomial (Fin n) ℝ} {f : (Fin n → A) → B}
    (hdeg : ∀ i : Fin n, p.degreeOf i < A.card) (hrep : RepresentsOnGrid p f) :
    p = gridPoly f :=
  PaperLib.MvPolynomial.eq_gridInterpPoly_of_degreeOf_lt_of_eval_eq hdeg hrep

/-- Over a nonempty finite set $A \subseteq \mathbb{R}$, any polynomial
$p \in \mathbb{R}[X_1, \dots, X_n]$ of coordinate degree at most $|A| - 1$ representing
$f : A^n \to B$ equals `gridPoly f`. -/
theorem eq_gridPoly_of_degreeOf_le_of_representsOnGrid {n : ℕ} {A B : Finset ℝ}
    {p : MvPolynomial (Fin n) ℝ} {f : (Fin n → A) → B} (hA : A.Nonempty)
    (hdeg : ∀ i : Fin n, p.degreeOf i ≤ A.card - 1) (hrep : RepresentsOnGrid p f) :
    p = gridPoly f := by
  have hpos : 0 < A.card := Finset.card_pos.mpr hA
  exact eq_gridPoly_of_degreeOf_lt_of_representsOnGrid
    (fun i ↦ (hdeg i).trans_lt (Nat.sub_lt hpos Nat.zero_lt_one)) hrep

/-- Over a nonempty finite set $A \subseteq \mathbb{R}$, every function $f : A^n \to B$ is
represented by a unique polynomial $p \in \mathbb{R}[X_1, \dots, X_n]$ of degree at most
$|A| - 1$ in each variable. -/
theorem existsUnique_poly_degreeOf_le_representsOnGrid {n : ℕ} {A B : Finset ℝ}
    (hA : A.Nonempty) (f : (Fin n → A) → B) :
    ∃! p : MvPolynomial (Fin n) ℝ,
      (∀ i : Fin n, p.degreeOf i ≤ A.card - 1) ∧ RepresentsOnGrid p f :=
  ⟨gridPoly f, ⟨degreeOf_gridPoly_le f, representsOnGrid_gridPoly f⟩,
    fun _ ⟨hdeg, hrep⟩ ↦ eq_gridPoly_of_degreeOf_le_of_representsOnGrid hA hdeg hrep⟩

/-- Over a nonempty finite set $A \subseteq \mathbb{R}$, `gridPoly f` minimizes total degree among
all polynomials $p \in \mathbb{R}[X_1, \dots, X_n]$ representing $f : A^n \to B$. -/
theorem totalDegree_gridPoly_le_of_representsOnGrid {n : ℕ} {A B : Finset ℝ}
    {p : MvPolynomial (Fin n) ℝ} {f : (Fin n → A) → B} (hA : A.Nonempty)
    (hrep : RepresentsOnGrid p f) :
    (gridPoly f).totalDegree ≤ p.totalDegree :=
  PaperLib.MvPolynomial.totalDegree_gridInterpPoly_le (fun _ ↦ hA) hrep

/-- Exact polynomial degree $\deg(f)$ of a grid function $f : A^n \to B$, defined as the total
degree of its canonical Lagrange interpolant `gridPoly f`. -/
noncomputable def gridDegree {n : ℕ} {A B : Finset ℝ} (f : (Fin n → A) → B) : ℕ :=
  (gridPoly f).totalDegree

/-- Every constant function on $A^n \to B$ has polynomial degree $0$. -/
@[simp]
lemma gridDegree_const {n : ℕ} {A B : Finset ℝ} (b : B) :
    gridDegree (fun _ : Fin n → A ↦ b) = 0 := by
  unfold gridDegree gridPoly
  rcases A.eq_empty_or_nonempty with rfl | hA
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [PaperLib.MvPolynomial.gridInterpPoly_const (fun i : Fin 0 ↦ i.elim0),
        MvPolynomial.totalDegree_C]
    · let _ : IsEmpty (Fin n → (∅ : Finset ℝ)) :=
        ⟨fun x ↦ Finset.notMem_empty _ (x ⟨0, hn⟩).2⟩
      rw [PaperLib.MvPolynomial.gridInterpPoly_of_isEmpty, MvPolynomial.totalDegree_zero]
  · rw [PaperLib.MvPolynomial.gridInterpPoly_const (fun _ ↦ hA), MvPolynomial.totalDegree_C]

/-- Over a nonempty finite set $A \subseteq \mathbb{R}$, the degree `gridDegree f` is at most the
total degree of any polynomial representing $f$ on $A^n$. -/
theorem gridDegree_le_totalDegree_of_representsOnGrid {n : ℕ} {A B : Finset ℝ}
    {p : MvPolynomial (Fin n) ℝ} {f : (Fin n → A) → B} (hA : A.Nonempty)
    (hrep : RepresentsOnGrid p f) :
    gridDegree f ≤ p.totalDegree :=
  totalDegree_gridPoly_le_of_representsOnGrid hA hrep

/-- For every function $f : A^n \to B$, the degree `gridDegree f` is at most $(|A| - 1) n$. -/
theorem gridDegree_le_pred_card_mul {n : ℕ} {A B : Finset ℝ} (f : (Fin n → A) → B) :
    gridDegree f ≤ (A.card - 1) * n := by
  rw [gridDegree, MvPolynomial.totalDegree]
  refine Finset.sup_le fun m hm ↦ ?_
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
  calc
    (∑ i : Fin n, m i) ≤ ∑ i : Fin n, (gridPoly f).degreeOf i :=
      Finset.sum_le_sum fun i _ ↦ MvPolynomial.le_degreeOf_of_mem_support i hm
    _ ≤ ∑ _i : Fin n, (A.card - 1) :=
      Finset.sum_le_sum fun i _ ↦ degreeOf_gridPoly_le f i
    _ = (A.card - 1) * n := by simp [mul_comm]

/-- For $n \ge 1$ and $|A| \le 1$, every function $f : A^n \to B$ has `gridDegree f = 0`. -/
theorem gridDegree_eq_zero_of_card_le_one {n : ℕ} {A B : Finset ℝ} (hn : 1 ≤ n)
    (hA : A.card ≤ 1) (f : (Fin n → A) → B) :
    gridDegree f = 0 := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · let _ : IsEmpty (Fin n → (∅ : Finset ℝ)) :=
      ⟨fun x ↦ Finset.notMem_empty _ (x ⟨0, hn⟩).2⟩
    rw [gridDegree, gridPoly, PaperLib.MvPolynomial.gridInterpPoly_of_isEmpty,
      MvPolynomial.totalDegree_zero]
  · have hsub : ∀ x : Fin n → A, x = fun _ ↦ ⟨a, ha⟩ := fun x ↦ funext fun i ↦
      Subtype.ext (Finset.card_le_one.mp hA (x i).1 (x i).2 a ha)
    have hconst : f = fun _ ↦ f (fun _ ↦ ⟨a, ha⟩) := funext fun x ↦ congrArg f (hsub x)
    rw [hconst, gridDegree_const]

end GridDegree

/-! ### 2. Hamming Distance, Local Sensitivity, and Global Sensitivity on $A^n \to B$ -/

section GridSensitivity

/-- Local sensitivity $s_x(f)$ of a grid function $f : A^n \to B$ at a point $x \in A^n$: the
number of points $y \in A^n$ at Hamming distance $1$ from $x$ such that $f(y) \ne f(x)$. -/
noncomputable def gridLocalSensitivity {n : ℕ} {A B : Finset ℝ} (f : (Fin n → A) → B)
    (x : Fin n → A) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin n → A)).filter
    (fun y ↦ hammingDist x y = 1 ∧ f y ≠ f x)).card

/-- Global sensitivity $s(f) := \max_{x \in A^n} s_x(f)$ of a grid function $f : A^n \to B$,
defined as the supremum of `gridLocalSensitivity f` over $A^n$. -/
noncomputable def gridSensitivity {n : ℕ} {A B : Finset ℝ} (f : (Fin n → A) → B) : ℕ :=
  (Finset.univ : Finset (Fin n → A)).sup (gridLocalSensitivity f)

/-- Explicit filter-cardinality formula for `gridLocalSensitivity` under arbitrary decidability
instances. -/
lemma gridLocalSensitivity_eq_card_filter {n : ℕ} {A B : Finset ℝ} [DecidableEq A] [DecidableEq B]
    (f : (Fin n → A) → B) (x : Fin n → A) :
    gridLocalSensitivity f x =
      ((Finset.univ : Finset (Fin n → A)).filter
        (fun y ↦ hammingDist x y = 1 ∧ f y ≠ f x)).card := by
  unfold gridLocalSensitivity
  congr 1
  ext y
  simp [hammingDist]

/-- In the Hamming graph `SimpleGraph.hammingGraph (Fin n) A`, the local sensitivity $s_x(f)$
equals the number of graph neighbors $y$ of $x$ satisfying $f(y) \ne f(x)$. -/
theorem gridLocalSensitivity_eq_card_neighborFinset_filter {n : ℕ} {A B : Finset ℝ}
    [DecidableEq A] [DecidableEq B] (f : (Fin n → A) → B) (x : Fin n → A) :
    gridLocalSensitivity f x =
      (((hammingGraph (Fin n) A).neighborFinset x).filter (fun y ↦ f y ≠ f x)).card := by
  rw [gridLocalSensitivity_eq_card_filter]
  congr 1
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_neighborFinset,
    hammingGraph_adj_iff_hammingDist_eq_one]

/-- In `SimpleGraph.hammingGraph (Fin n) A`, the local sensitivity $s_x(f)$ equals the number of
vertices $y \in A^n$ at shortest-path graph distance $1$ from $x$ satisfying $f(y) \ne f(x)$. -/
theorem gridLocalSensitivity_eq_card_dist_eq_one_filter {n : ℕ} {A B : Finset ℝ}
    [DecidableEq B] (f : (Fin n → A) → B) (x : Fin n → A) :
    gridLocalSensitivity f x =
      ((Finset.univ : Finset (Fin n → A)).filter
        (fun y ↦ (hammingGraph (Fin n) A).dist x y = 1 ∧ f y ≠ f x)).card := by
  classical
  rw [gridLocalSensitivity_eq_card_filter]
  congr 1
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, dist_hammingGraph]

/-- Every constant function on $A^n \to B$ has local sensitivity $0$ at every point. -/
@[simp]
lemma gridLocalSensitivity_const {n : ℕ} {A B : Finset ℝ} (b : B) (x : Fin n → A) :
    gridLocalSensitivity (fun _ : Fin n → A ↦ b) x = 0 := by
  classical
  simp [gridLocalSensitivity_eq_card_filter]

/-- Every constant function on $A^n \to B$ has global sensitivity $0$. -/
@[simp]
lemma gridSensitivity_const {n : ℕ} {A B : Finset ℝ} (b : B) :
    gridSensitivity (fun _ : Fin n → A ↦ b) = 0 :=
  Nat.eq_zero_of_le_zero (Finset.sup_le fun x _ ↦ (gridLocalSensitivity_const b x).le)

/-- At every point $x \in A^n$, `gridLocalSensitivity f x` is bounded above by
`gridSensitivity f`. -/
lemma gridLocalSensitivity_le_gridSensitivity {n : ℕ} {A B : Finset ℝ} (f : (Fin n → A) → B)
    (x : Fin n → A) :
    gridLocalSensitivity f x ≤ gridSensitivity f :=
  Finset.le_sup (f := gridLocalSensitivity f) (Finset.mem_univ x)

/-- `gridSensitivity f ≤ k` holds if and only if `gridLocalSensitivity f x ≤ k` for all
$x \in A^n$. -/
lemma gridSensitivity_le_iff {n : ℕ} {A B : Finset ℝ} {f : (Fin n → A) → B} {k : ℕ} :
    gridSensitivity f ≤ k ↔ ∀ x : Fin n → A, gridLocalSensitivity f x ≤ k := by
  rw [gridSensitivity, Finset.sup_le_iff]
  exact ⟨fun h x ↦ h x (Finset.mem_univ x), fun h x _ ↦ h x⟩

/-- Over a nonempty finite set $A \subseteq \mathbb{R}$, some point $x \in A^n$ attains the global
sensitivity: $s_x(f) = s(f)$. -/
theorem exists_gridLocalSensitivity_eq_gridSensitivity {n : ℕ} {A B : Finset ℝ}
    (hA : A.Nonempty) (f : (Fin n → A) → B) :
    ∃ x : Fin n → A, gridLocalSensitivity f x = gridSensitivity f := by
  obtain ⟨a, ha⟩ := hA
  have hne : (Finset.univ : Finset (Fin n → A)).Nonempty :=
    ⟨fun _ ↦ ⟨a, ha⟩, Finset.mem_univ _⟩
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_eq_sup Finset.univ hne (gridLocalSensitivity f)
  exact ⟨x, hx.symm⟩

/-- Over a nonempty finite set $A \subseteq \mathbb{R}$, `gridSensitivity f` coincides with the
supremum `sSup (Set.range (gridLocalSensitivity f))` of the nonempty finite range of local
sensitivities. -/
theorem gridSensitivity_eq_sSup_range {n : ℕ} {A B : Finset ℝ} (hA : A.Nonempty)
    (f : (Fin n → A) → B) :
    gridSensitivity f = sSup (Set.range (gridLocalSensitivity f)) := by
  obtain ⟨x₀, hx₀⟩ := exists_gridLocalSensitivity_eq_gridSensitivity hA f
  have hbdd : BddAbove (Set.range (gridLocalSensitivity f)) :=
    ⟨gridSensitivity f, by rintro _ ⟨x, rfl⟩; exact gridLocalSensitivity_le_gridSensitivity f x⟩
  refine le_antisymm ?_ ?_
  · rw [← hx₀]
    exact le_csSup hbdd ⟨x₀, rfl⟩
  · exact csSup_le ⟨gridLocalSensitivity f x₀, x₀, rfl⟩ <| by
      rintro _ ⟨x, rfl⟩
      exact gridLocalSensitivity_le_gridSensitivity f x

/-- At every point $x \in A^n$, the local sensitivity $s_x(f)$ is at most $(|A| - 1) n$. -/
theorem gridLocalSensitivity_le_pred_card_mul {n : ℕ} {A B : Finset ℝ} (f : (Fin n → A) → B)
    (x : Fin n → A) :
    gridLocalSensitivity f x ≤ (A.card - 1) * n := by
  classical
  rw [gridLocalSensitivity_eq_card_neighborFinset_filter]
  calc
    (((hammingGraph (Fin n) A).neighborFinset x).filter (fun y ↦ f y ≠ f x)).card ≤
        ((hammingGraph (Fin n) A).neighborFinset x).card :=
      Finset.card_filter_le _ _
    _ = (hammingGraph (Fin n) A).degree x :=
      (hammingGraph (Fin n) A).card_neighborFinset_eq_degree x
    _ = (A.card - 1) * n := by simp

/-- For every function $f : A^n \to B$, the global sensitivity $s(f)$ is at most $(|A| - 1) n$. -/
theorem gridSensitivity_le_pred_card_mul {n : ℕ} {A B : Finset ℝ} (f : (Fin n → A) → B) :
    gridSensitivity f ≤ (A.card - 1) * n :=
  gridSensitivity_le_iff.mpr (gridLocalSensitivity_le_pred_card_mul f)

end GridSensitivity

/-! ### 3. General Real-Grid Sensitivity Theorem and $m$-ary Specialization -/

section SensitivityBound

private lemma gridPoly_eq_sum_smul_indicator {n : ℕ} {A B : Finset ℝ} [DecidableEq ℝ]
    (f : (Fin n → A) → B) :
    gridPoly f =
      ∑ b ∈ B, b • PaperLib.MvPolynomial.gridInterpPoly (fun _ ↦ A)
        (fun x ↦ bitVal ℝ (decide ((f x : ℝ) = b))) := by
  have hfun : (fun x : Fin n → A ↦ (f x : ℝ)) =
      ∑ b ∈ B, b • (fun x : Fin n → A ↦ bitVal ℝ (decide ((f x : ℝ) = b))) := by
    ext x
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, bitVal]
    rw [Finset.sum_eq_single (f x : ℝ)
      (fun b _ hne ↦ by simp [hne.symm])
      (fun hnot ↦ absurd (f x).2 hnot)]
    simp
  rw [gridPoly, hfun, PaperLib.MvPolynomial.gridInterpPoly_sum]
  exact Finset.sum_congr rfl fun b _ ↦ PaperLib.MvPolynomial.gridInterpPoly_smul _ _ _

private lemma exists_mem_range_gridDegree_le_indicator {n : ℕ} {A B : Finset ℝ} [DecidableEq ℝ]
    {f : (Fin n → A) → B} (hd : 1 ≤ gridDegree f) :
    ∃ b ∈ B,
      gridDegree f ≤
        (PaperLib.MvPolynomial.gridInterpPoly (fun _ ↦ A)
          (fun x ↦ bitVal ℝ (decide ((f x : ℝ) = b)))).totalDegree := by
  let P_ind : ℝ → MvPolynomial (Fin n) ℝ := fun b ↦
    PaperLib.MvPolynomial.gridInterpPoly (fun _ ↦ A)
      (fun x ↦ bitVal ℝ (decide ((f x : ℝ) = b)))
  have hsup : gridDegree f ≤ B.sup (fun b ↦ (P_ind b).totalDegree) := by
    rw [gridDegree, gridPoly_eq_sum_smul_indicator]
    refine (MvPolynomial.totalDegree_finsetSum B _).trans (Finset.sup_le fun b hb ↦ ?_)
    have hsmul : (b • P_ind b).totalDegree ≤ (P_ind b).totalDegree := by
      rw [MvPolynomial.smul_eq_C_mul]
      exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
    exact hsmul.trans (Finset.le_sup (f := fun c ↦ (P_ind c).totalDegree) hb)
  have hBne : B.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : gridDegree f ≤ 0 := by simpa [hemp] using hsup
    omega
  obtain ⟨b, hb, hmax⟩ := Finset.exists_mem_eq_sup B hBne (fun c ↦ (P_ind c).totalDegree)
  exact ⟨b, hb, hmax ▸ hsup⟩

private lemma update_comp_equiv {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (w : β → γ) (k : β) (v : γ) :
    Function.update w k v ∘ e = Function.update (w ∘ e) (e.symm k) v := by
  ext j
  by_cases hj : j = e.symm k
  · subst hj; simp
  · have hej : e j ≠ k := fun h ↦ hj (by rw [← h, Equiv.symm_apply_apply])
    simp [hj, hej]

private lemma sensitivity_subcube_indicator_le_gridSensitivity {n : ℕ} {A B : Finset ℝ}
    [DecidableEq ℝ] (f : (Fin n → A) → B) (b : ℝ) (I : Finset (Fin n)) (e : I ≃ Fin I.card)
    (x₀ x₁ : Fin n → A) (hx_ne : ∀ i ∈ I, (x₁ i : ℝ) ≠ (x₀ i : ℝ)) :
    sensitivity
      (fun w : BitString I.card ↦
        decide ((f (PaperLib.MvPolynomial.boolSubcubeEmb I x₀ x₁ (w ∘ e)) : ℝ) = b)) ≤
      gridSensitivity f := by
  classical
  set hFin : BooleanFunction I.card :=
    fun w ↦ decide ((f (PaperLib.MvPolynomial.boolSubcubeEmb I x₀ x₁ (w ∘ e)) : ℝ) = b)
  refine Finset.sup_le fun w _ ↦ ?_
  set x : Fin n → A := PaperLib.MvPolynomial.boolSubcubeEmb I x₀ x₁ (w ∘ e)
  let φ : Fin I.card → (Fin n → A) := fun k ↦
    PaperLib.MvPolynomial.boolSubcubeEmb I x₀ x₁ (Function.update w k (!w k) ∘ e)
  have hφ_upd : ∀ k : Fin I.card,
      φ k = Function.update x (e.symm k).1
        (if !w k then x₁ (e.symm k).1 else x₀ (e.symm k).1) := fun k ↦ by
    dsimp [φ, x]
    rw [update_comp_equiv e w k (!w k), PaperLib.MvPolynomial.boolSubcubeEmb_update]
  have hφ_coord_ne : ∀ k : Fin I.card,
      (if !w k then x₁ (e.symm k).1 else x₀ (e.symm k).1) ≠ x (e.symm k).1 := fun k ↦ by
    have hxk : x (e.symm k).1 = if w k then x₁ (e.symm k).1 else x₀ (e.symm k).1 := by
      have hm := PaperLib.MvPolynomial.boolSubcubeEmb_of_mem I x₀ x₁ (w ∘ e) (e.symm k).2
      have hidx : e ⟨(e.symm k).1, (e.symm k).2⟩ = k := e.apply_symm_apply k
      simpa only [x, Function.comp_apply, hidx] using hm
    have hneA : x₁ (e.symm k).1 ≠ x₀ (e.symm k).1 :=
      fun h ↦ hx_ne (e.symm k).1 (e.symm k).2 (congrArg Subtype.val h)
    rw [hxk]
    cases w k <;> simp [hneA, hneA.symm]
  have hφ_inj : Function.Injective φ := fun k₁ k₂ h ↦ by
    by_contra hne
    have hj_ne : (e.symm k₁).1 ≠ (e.symm k₂).1 :=
      fun hv ↦ hne (e.symm.injective (Subtype.ext hv))
    have hval := congrFun h (e.symm k₁).1
    rw [hφ_upd k₁, hφ_upd k₂, Function.update_self, Function.update_of_ne hj_ne] at hval
    exact hφ_coord_ne k₁ hval
  have hsub : (sensitiveCoords hFin w).image φ ⊆
      (Finset.univ : Finset (Fin n → A)).filter
        (fun y ↦ hammingDist x y = 1 ∧ f y ≠ f x) := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [← hammingGraph_adj_iff_hammingDist_eq_one, hφ_upd k]
      exact adj_hammingGraph_update x (e.symm k).1 (hφ_coord_ne k)
    · have hsens : hFin (Function.update w k (!w k)) ≠ hFin w :=
        mem_sensitiveCoords.mp hk
      intro hfeq
      exact hsens (by dsimp [hFin, φ, x] at hfeq ⊢; rw [hfeq])
  calc
    sensitivityAt hFin w = ((sensitiveCoords hFin w).image φ).card :=
      (Finset.card_image_of_injective _ hφ_inj).symm
    _ ≤ ((Finset.univ : Finset (Fin n → A)).filter
          (fun y ↦ hammingDist x y = 1 ∧ f y ≠ f x)).card :=
      Finset.card_le_card hsub
    _ = gridLocalSensitivity f x := (gridLocalSensitivity_eq_card_filter f x).symm
    _ ≤ gridSensitivity f := gridLocalSensitivity_le_gridSensitivity f x

private lemma degreeOf_rename_equiv_le {σ τ R : Type*} [CommSemiring R] (e : σ ≃ τ)
    (p : MvPolynomial σ R) (k : τ) :
    (MvPolynomial.rename e p).degreeOf k ≤ p.degreeOf (e.symm k) := by
  classical
  rw [MvPolynomial.degreeOf_eq_sup]
  refine Finset.sup_le fun m hm ↦ ?_
  have hm_ne : (MvPolynomial.rename e p).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  have heq_m : Finsupp.mapDomain e (Finsupp.mapDomain e.symm m) = m := by
    rw [← Finsupp.mapDomain_comp, show (e : σ → τ) ∘ e.symm = id from funext e.apply_symm_apply,
      Finsupp.mapDomain_id]
  have hm'_mem : Finsupp.mapDomain e.symm m ∈ p.support := by
    rw [MvPolynomial.mem_support_iff]
    rw [← heq_m, MvPolynomial.coeff_rename_mapDomain _ e.injective] at hm_ne
    exact hm_ne
  have hval : (Finsupp.mapDomain e.symm m) (e.symm k) = m k := by
    rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
    simp only [Finsupp.single_apply, e.symm.injective.eq_iff, Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · exact (Finsupp.notMem_support_iff.mp h).symm
  rw [← hval]
  exact MvPolynomial.le_degreeOf_of_mem_support (e.symm k) hm'_mem

/-- **Quadratic Real-Grid Sensitivity Bound**: for every dimension $n \in \mathbb{N}$, finite sets
$A, B \subseteq \mathbb{R}$, and function $f : A^n \to B$,
$\deg(f) \le (|A| - 1)\, s(f)^2$. -/
theorem gridDegree_le_pred_card_mul_sq_gridSensitivity {n : ℕ} (A B : Finset ℝ)
    (f : (Fin n → A) → B) :
    gridDegree f ≤ (A.card - 1) * gridSensitivity f ^ 2 := by
  classical
  rcases Nat.eq_zero_or_pos (gridDegree f) with hd0 | hdpos
  · rw [hd0]
    exact Nat.zero_le _
  · obtain ⟨b, _hb, hd_le⟩ := exists_mem_range_gridDegree_le_indicator hdpos
    set g : (Fin n → A) → ℝ := fun x ↦ bitVal ℝ (decide ((f x : ℝ) = b))
    have hg_pos : 1 ≤ (PaperLib.MvPolynomial.gridInterpPoly (fun _ ↦ A) g).totalDegree :=
      Nat.le_trans hdpos hd_le
    obtain ⟨hA2, μ, hμ, _hcard, _htot, hbound⟩ :=
      PaperLib.MvPolynomial.exists_mem_support_gridInterpPoly_mul_card_ge hg_pos
    have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x₀, x₁, hx_ne, q, hq_deg, hq_eval, _hq_top, hq_tot⟩ :=
      PaperLib.MvPolynomial.exists_boolSubcube_multilinear_top_coeff_ne_zero (fun _ ↦ hAne) g hμ
    let e : μ.support ≃ Fin μ.support.card := μ.support.equivFin
    set hFin : BooleanFunction μ.support.card := fun w ↦
      decide ((f (PaperLib.MvPolynomial.boolSubcubeEmb μ.support x₀ x₁ (w ∘ e)) : ℝ) = b)
    set qFin : MvPolynomial (Fin μ.support.card) ℝ := MvPolynomial.rename e q
    have hqFin_deg : ∀ k : Fin μ.support.card, qFin.degreeOf k ≤ 1 := fun k ↦
      (degreeOf_rename_equiv_le e q k).trans (hq_deg (e.symm k))
    have hqFin_eval : ∀ w : BitString μ.support.card,
        qFin.eval (fun k ↦ bitVal ℝ (w k)) = bitVal ℝ (hFin w) := fun w ↦ by
      rw [MvPolynomial.eval_rename]
      exact hq_eval (w ∘ e)
    have hqFin_eq : qFin = multilinearExtension (fun w ↦ bitVal ℝ (hFin w)) :=
      PaperLib.BooleanFunction.eq_multilinearExtension_of_degreeOf_le_one_of_eval_eq
        hqFin_deg hqFin_eval
    have hqFin_tot : qFin.totalDegree = μ.support.card := by
      refine le_antisymm ((MvPolynomial.totalDegree_rename_le e q).trans hq_tot.le) ?_
      have hback : MvPolynomial.rename e.symm qFin = q := by
        simp [qFin, MvPolynomial.rename_rename]
      have htot := MvPolynomial.totalDegree_rename_le e.symm qFin
      rwa [hback, hq_tot] at htot
    have hI_le_sq : μ.support.card ≤ gridSensitivity f ^ 2 := by
      calc
        μ.support.card =
            (multilinearExtension (fun w ↦ bitVal ℝ (hFin w))).totalDegree := by
          rw [← hqFin_eq, hqFin_tot]
        _ ≤ sensitivity hFin ^ 2 :=
          PaperLib.BooleanFunction.totalDegree_multilinearExtension_le_sensitivity_sq hFin
        _ ≤ gridSensitivity f ^ 2 :=
          Nat.pow_le_pow_left
            (sensitivity_subcube_indicator_le_gridSensitivity f b μ.support e x₀ x₁ hx_ne) 2
    exact hd_le.trans (hbound.trans (Nat.mul_le_mul_left (A.card - 1) hI_le_sq))

/-- **Sensitivity Theorem on Real Cartesian Grids** (Theorem 1.2,
`main2.tex:109-111, 572-608`): for every $n \in \mathbb{N}$, finite subsets
$A, B \subseteq \mathbb{R}$ with $|A| \ge 2$ (ensuring $|A| - 1 > 0$), and function
$f : A^n \to B$ with sensitivity $s(f)$ and degree $\deg(f)$,
$\sqrt{\deg(f) / (|A| - 1)} \le s(f)$. -/
theorem thm_sensitivityConjecture {n : ℕ} (A B : Finset ℝ) (hA : 2 ≤ A.card)
    (f : (Fin n → A) → B) :
    Real.sqrt ((gridDegree f : ℝ) / ((A.card : ℝ) - 1)) ≤ (gridSensitivity f : ℝ) := by
  have hpos : (0 : ℝ) < (A.card : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hA
    linarith
  have hnat := gridDegree_le_pred_card_mul_sq_gridSensitivity A B f
  have hreal : (gridDegree f : ℝ) ≤ ((A.card : ℝ) - 1) * (gridSensitivity f : ℝ) ^ 2 := by
    have hcast : (gridDegree f : ℝ) ≤ (((A.card - 1) * gridSensitivity f ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have hsub : ((A.card - 1 : ℕ) : ℝ) = (A.card : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ A.card), Nat.cast_one]
    simpa [Nat.cast_mul, Nat.cast_pow, hsub] using hcast
  have hdiv : (gridDegree f : ℝ) / ((A.card : ℝ) - 1) ≤ (gridSensitivity f : ℝ) ^ 2 :=
    (div_le_iff₀ hpos).mpr (by linarith)
  exact (Real.sqrt_le_sqrt hdiv).trans_eq (Real.sqrt_sq (Nat.cast_nonneg _))

/-- Canonical $m$-ary real alphabet $\{0, 1, \dots, m - 1\} \subseteq \mathbb{R}$. -/
noncomputable def mAryAlphabet (m : ℕ) : Finset ℝ :=
  (Finset.range m).image Nat.cast

/-- Membership in `mAryAlphabet m` holds iff $x = k$ for some $k < m$. -/
lemma mem_mAryAlphabet_iff {m : ℕ} {x : ℝ} :
    x ∈ mAryAlphabet m ↔ ∃ k < m, (k : ℝ) = x := by
  simp [mAryAlphabet]

/-- The $m$-ary real alphabet `mAryAlphabet m` has cardinality $m$. -/
@[simp, grind =]
lemma card_mAryAlphabet (m : ℕ) :
    (mAryAlphabet m).card = m := by
  rw [mAryAlphabet, Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]

/-- **$m$-ary Sensitivity Conjecture** (`main2.tex:59, 107, 572`): for every $n \in \mathbb{N}$,
$m \ge 2$, and $m$-ary function $f : \{0, \dots, m - 1\}^n \to \{0, \dots, m - 1\}$,
$\sqrt{\deg(f) / (m - 1)} \le s(f)$. -/
theorem thm_mArySensitivityConjecture {n m : ℕ} (hm : 2 ≤ m)
    (f : (Fin n → mAryAlphabet m) → mAryAlphabet m) :
    Real.sqrt ((gridDegree f : ℝ) / ((m : ℝ) - 1)) ≤ (gridSensitivity f : ℝ) := by
  simpa [card_mAryAlphabet] using
    thm_sensitivityConjecture (mAryAlphabet m) (mAryAlphabet m)
      (by simpa [card_mAryAlphabet] using hm) f

end SensitivityBound

/-! ### 4. Kronecker-Delta Lifted Square-Tribes, Tightness, and Joint Non-Vacuity Witness -/

section UpperBoundAndWitness

private def squareTribeBlock (s : ℕ) (j : Fin s) : Finset (Fin (s * s)) :=
  Finset.univ.map ⟨fun i : Fin s ↦ finProdFinEquiv (j, i), fun _ _ h ↦ by simpa using h⟩

private lemma mem_squareTribeBlock {s : ℕ} {j : Fin s} {k : Fin (s * s)} :
    k ∈ squareTribeBlock s j ↔ (finProdFinEquiv.symm k).1 = j := by
  simp only [squareTribeBlock, Finset.mem_map, Finset.mem_univ, true_and]
  refine ⟨?_, fun h ↦ ⟨(finProdFinEquiv.symm k).2, h ▸ finProdFinEquiv.apply_symm_apply k⟩⟩
  rintro ⟨i, rfl⟩
  exact congrArg Prod.fst (finProdFinEquiv.symm_apply_apply _)

private lemma card_squareTribeBlock (s : ℕ) (j : Fin s) : (squareTribeBlock s j).card = s := by
  simp [squareTribeBlock]

private lemma disjoint_squareTribeBlock (s : ℕ) :
    ∀ j₁ j₂ : Fin s, j₁ ≠ j₂ → Disjoint (squareTribeBlock s j₁) (squareTribeBlock s j₂) :=
  fun _ _ h ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    h ((mem_squareTribeBlock.mp h₁).symm.trans (mem_squareTribeBlock.mp h₂))

private lemma biUnion_squareTribeBlock (s : ℕ) :
    Finset.univ.biUnion (squareTribeBlock s) = Finset.univ :=
  Finset.eq_univ_iff_forall.mpr fun k ↦
    Finset.mem_biUnion.mpr ⟨(finProdFinEquiv.symm k).1, Finset.mem_univ _,
      mem_squareTribeBlock.mpr rfl⟩

private def squareTribes (s : ℕ) : BooleanFunction (s * s) :=
  PaperLib.BooleanFunction.blockTribes (squareTribeBlock s)

/-- Coordinate polarization sending `(1, ..., 1) : BitString (s * s)` to the indicator of tribe
`0` (a maximum-sensitivity input of `squareTribes s`, `main2.tex:619-620`). -/
private def polarizeTribesInput (s : ℕ) (z : BitString (s * s)) : BitString (s * s) :=
  fun k ↦ if (finProdFinEquiv.symm k).1.1 = 0 then z k else !z k

private lemma polarizeTribesInput_true {s : ℕ} (hs : 1 ≤ s) :
    polarizeTribesInput s (fun _ ↦ true) = fun k ↦ decide (k ∈ squareTribeBlock s ⟨0, hs⟩) := by
  ext k
  have hiff : k ∈ squareTribeBlock s ⟨0, hs⟩ ↔ (finProdFinEquiv.symm k).1.1 = 0 :=
    mem_squareTribeBlock.trans Fin.ext_iff
  dsimp only [polarizeTribesInput]
  split_ifs with h
  · exact (decide_eq_true (hiff.mpr h)).symm
  · exact (decide_eq_false (mt hiff.mp h)).symm

private lemma polarizeTribesInput_update_not (s : ℕ) (z : BitString (s * s)) (k : Fin (s * s)) :
    polarizeTribesInput s (Function.update z k (!z k)) =
      Function.update (polarizeTribesInput s z) k (!(polarizeTribesInput s z k)) := by
  ext j
  by_cases hjk : j = k
  · subst hjk
    rw [Function.update_self]
    dsimp only [polarizeTribesInput]
    rw [Function.update_self]
    split_ifs <;> cases z j <;> rfl
  · simp [polarizeTribesInput, Function.update_of_ne hjk]

/-- The $s \times s$ tribes function polarized so that maximum sensitivity $s$ is attained at
`fun _ ↦ true` (`main2.tex:620`). -/
private def polarizedSquareTribes (s : ℕ) : BooleanFunction (s * s) :=
  fun z ↦ squareTribes s (polarizeTribesInput s z)

private lemma sensitiveCoords_polarizedSquareTribes (s : ℕ) (z : BitString (s * s)) :
    sensitiveCoords (polarizedSquareTribes s) z =
      sensitiveCoords (squareTribes s) (polarizeTribesInput s z) := by
  ext k
  simp only [mem_sensitiveCoords]
  change squareTribes s (polarizeTribesInput s (Function.update z k (!z k))) ≠
      squareTribes s (polarizeTribesInput s z) ↔
    squareTribes s (Function.update (polarizeTribesInput s z) k (!(polarizeTribesInput s z k))) ≠
      squareTribes s (polarizeTribesInput s z)
  rw [polarizeTribesInput_update_not]

private lemma sensitivityAt_polarizedSquareTribes_true {s : ℕ} (hs : 1 ≤ s) :
    sensitivityAt (polarizedSquareTribes s) (fun _ ↦ true) = s := by
  refine (congrArg Finset.card (sensitiveCoords_polarizedSquareTribes s (fun _ ↦ true))).trans ?_
  rw [polarizeTribesInput_true hs]
  exact (PaperLib.BooleanFunction.sensitivityAt_blockTribes_block (squareTribeBlock s)
    (disjoint_squareTribeBlock s)
    (fun j ↦ Finset.card_pos.mp (by rw [card_squareTribeBlock]; exact hs)) ⟨0, hs⟩).trans
    (card_squareTribeBlock s ⟨0, hs⟩)

private lemma sensitivityAt_polarizedSquareTribes_le {s : ℕ} (hs : 1 ≤ s) (z : BitString (s * s)) :
    sensitivityAt (polarizedSquareTribes s) z ≤ s :=
  (congrArg Finset.card (sensitiveCoords_polarizedSquareTribes s z)).trans_le <|
    (sensitivityAt_le_sensitivity (squareTribes s) _).trans_eq
      ((PaperLib.BooleanFunction.sensitivity_blockTribes_of_card_eq hs hs (squareTribeBlock s)
        (disjoint_squareTribeBlock s) (card_squareTribeBlock s)).trans (max_self s))

/-- Kronecker-delta lifted $s \times s$ polarized square-tribes function on $A^n \to B$
(`main2.tex:622-624`): evaluates the $s \times s$ disjoint-block tribes function (polarized to
attain maximum sensitivity at $(1, \dots, 1)$) on the indicator vector $([x_j = a])_{j < s^2}$ for
an anchor $a \in A$, returning $b_1$ on `true` and $b_0$ on `false`. -/
noncomputable def liftedSquareTribes {n : ℕ} {A B : Finset ℝ} (s : ℕ) (hns : s ^ 2 ≤ n)
    (a : A) (b₀ b₁ : B) (x : Fin n → A) : B := by
  classical
  exact if polarizedSquareTribes s
      (fun k : Fin (s * s) ↦ decide (x ⟨k.1, k.2.trans_le ((sq s).symm.trans_le hns)⟩ = a))
    then b₁ else b₀

private lemma liftedSquareTribes_eq_ite {n : ℕ} {A B : Finset ℝ} [DecidableEq A] (s : ℕ)
    (hns : s ^ 2 ≤ n) (a : A) (b₀ b₁ : B) (x : Fin n → A) :
    liftedSquareTribes s hns a b₀ b₁ x =
      if polarizedSquareTribes s
          (fun k : Fin (s * s) ↦ decide (x ⟨k.1, k.2.trans_le ((sq s).symm.trans_le hns)⟩ = a))
        then b₁ else b₀ := by
  unfold liftedSquareTribes
  exact congrArg (fun b : Bool ↦ if b then b₁ else b₀) <|
    congrArg (polarizedSquareTribes s) <| funext fun _ ↦ decide_eq_decide.mpr Iff.rfl

private lemma coe_liftedSquareTribes {n : ℕ} {A B : Finset ℝ} [DecidableEq A] (s : ℕ)
    (hns : s ^ 2 ≤ n) (a : A) (b₀ b₁ : B) (x : Fin n → A) :
    (liftedSquareTribes s hns a b₀ b₁ x : ℝ) =
      (b₀ : ℝ) + ((b₁ : ℝ) - (b₀ : ℝ)) *
        bitVal ℝ (squareTribes s (polarizeTribesInput s
          (fun k : Fin (s * s) ↦ decide (x ⟨k.1, k.2.trans_le ((sq s).symm.trans_le hns)⟩ =
            a)))) := by
  rw [liftedSquareTribes_eq_ite, polarizedSquareTribes]
  cases squareTribes s (polarizeTribesInput s
    (fun k : Fin (s * s) ↦ decide (x ⟨k.1, k.2.trans_le ((sq s).symm.trans_le hns)⟩ = a))) <;>
    simp [bitVal]

private lemma eval_aeval_eq {σ τ : Type*} (w : τ → ℝ) (g : σ → MvPolynomial τ ℝ)
    (p : MvPolynomial σ ℝ) :
    MvPolynomial.eval w (MvPolynomial.aeval g p) =
      MvPolynomial.eval (fun k ↦ MvPolynomial.eval w (g k)) p := by
  rw [← MvPolynomial.aeval_eq_eval, MvPolynomial.comp_aeval_apply]
  rfl

private lemma eval_aeval_X {σ : Type*} (w : σ → ℝ) (i : σ) (L : Polynomial ℝ) :
    MvPolynomial.eval w (Polynomial.aeval (MvPolynomial.X i : MvPolynomial σ ℝ) L) =
      L.eval (w i) := by
  induction L using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial k c => simp [Polynomial.eval_monomial]

private lemma degreeOf_aeval_X_le {σ : Type*} (i : σ) (L : Polynomial ℝ) :
    (Polynomial.aeval (MvPolynomial.X i : MvPolynomial σ ℝ) L).degreeOf i ≤ L.natDegree := by
  conv_lhs => rw [L.as_sum_range' (L.natDegree + 1) (Nat.lt_succ_self _)]
  rw [map_sum]
  refine (MvPolynomial.degreeOf_sum_le i _ _).trans (Finset.sup_le fun k hk ↦ ?_)
  rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, MvPolynomial.smul_eq_C_mul,
    mul_one]
  exact (MvPolynomial.degreeOf_C_mul_le _ i _).trans
    ((MvPolynomial.degreeOf_pow_le i (MvPolynomial.X i) k).trans
      (by simpa using Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))

private lemma degreeOf_aeval_X_of_ne {σ : Type*} {i k : σ} (h : k ≠ i) (L : Polynomial ℝ) :
    (Polynomial.aeval (MvPolynomial.X i : MvPolynomial σ ℝ) L).degreeOf k = 0 := by
  refine Nat.eq_zero_of_le_zero ?_
  rw [L.as_sum_range' (L.natDegree + 1) (Nat.lt_succ_self _), map_sum]
  refine (MvPolynomial.degreeOf_sum_le k _ _).trans (Finset.sup_le fun d _hd ↦ ?_)
  rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, MvPolynomial.smul_eq_C_mul,
    mul_one]
  exact (MvPolynomial.degreeOf_C_mul_le _ k _).trans (by rw [MvPolynomial.degreeOf_X_pow_of_ne d h])

private lemma totalDegree_aeval_X_le {σ : Type*} (i : σ) (L : Polynomial ℝ) :
    (Polynomial.aeval (MvPolynomial.X i : MvPolynomial σ ℝ) L).totalDegree ≤ L.natDegree := by
  conv_lhs => rw [L.as_sum_range' (L.natDegree + 1) (Nat.lt_succ_self _)]
  rw [map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk ↦ ?_)
  rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, MvPolynomial.smul_eq_C_mul,
    mul_one, MvPolynomial.C_mul_X_pow_eq_monomial]
  exact (MvPolynomial.totalDegree_monomial_le _ _).trans
    (by simpa using Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

private lemma coeff_X_pow_mul {σ : Type*} (i : σ) :
    ∀ (k : ℕ) (R : MvPolynomial σ ℝ) (ν : σ →₀ ℕ),
      (MvPolynomial.X i ^ k * R).coeff (Finsupp.single i k + ν) = R.coeff ν
  | 0, R, ν => by simp
  | k + 1, R, ν => by
    have hsingle : Finsupp.single i (k + 1) + ν =
        Finsupp.single i 1 + (Finsupp.single i k + ν) := by
      rw [← add_assoc, ← Finsupp.single_add, add_comm 1 k]
    rw [pow_succ', mul_assoc, hsingle, MvPolynomial.coeff_X_mul]
    exact coeff_X_pow_mul i k R ν

private lemma degreeOf_and_coeff_prod_nodal {n m : ℕ} (emb : Fin m ↪ Fin n)
    (L : Fin m → Polynomial ℝ) {d : ℕ} (hLd : ∀ j, (L j).natDegree = d) (S : Finset (Fin m)) :
    (∀ i : Fin n, (∀ j ∈ S, emb j ≠ i) →
      (∏ j ∈ S, Polynomial.aeval (MvPolynomial.X (emb j) : MvPolynomial (Fin n) ℝ) (L j)).degreeOf
        i = 0) ∧
    (∏ j ∈ S, Polynomial.aeval (MvPolynomial.X (emb j) : MvPolynomial (Fin n) ℝ) (L j)).coeff
        (∑ j ∈ S, Finsupp.single (emb j) d) = ∏ j ∈ S, (L j).coeff d := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert j₀ S hj₀ ih =>
    rcases ih with ⟨hdeg_S, hcoeff_S⟩
    set R : MvPolynomial (Fin n) ℝ :=
      ∏ j ∈ S, Polynomial.aeval (MvPolynomial.X (emb j)) (L j)
    set ν : Fin n →₀ ℕ := ∑ j ∈ S, Finsupp.single (emb j) d
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · rw [Finset.prod_insert hj₀]
      change (Polynomial.aeval (MvPolynomial.X (emb j₀) : MvPolynomial (Fin n) ℝ) (L j₀) *
        R).degreeOf i = 0
      refine Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_mul_le i _ _).trans ?_)
      have h1 : (Polynomial.aeval (MvPolynomial.X (emb j₀) : MvPolynomial (Fin n) ℝ)
          (L j₀)).degreeOf i = 0 :=
        degreeOf_aeval_X_of_ne (hi j₀ (Finset.mem_insert_self j₀ S)).symm (L j₀)
      have h2 : R.degreeOf i = 0 := hdeg_S i fun j hj ↦ hi j (Finset.mem_insert_of_mem hj)
      rw [h1, h2]
    · have hR_deg0 : R.degreeOf (emb j₀) = 0 :=
        hdeg_S (emb j₀) fun j hj heq ↦ hj₀ (emb.injective heq ▸ hj)
      have hν_zero : ν (emb j₀) = 0 := by
        simp only [ν, Finset.sum_apply']
        exact Finset.sum_eq_zero fun j hj ↦
          Finsupp.single_eq_of_ne fun heq ↦ hj₀ (emb.injective heq.symm ▸ hj)
      rw [Finset.prod_insert hj₀, Finset.sum_insert hj₀, Finset.prod_insert hj₀]
      change (Polynomial.aeval (MvPolynomial.X (emb j₀)) (L j₀) * R).coeff
        (Finsupp.single (emb j₀) d + ν) = (L j₀).coeff d * ∏ j ∈ S, (L j).coeff d
      conv_lhs =>
        rw [(L j₀).as_sum_range' (d + 1) (hLd j₀ ▸ Nat.lt_succ_self _), map_sum, Finset.sum_mul,
          MvPolynomial.coeff_sum]
      have hterm_d : d ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.lt_succ_self d)
      rw [Finset.sum_eq_single d (fun k hk hne ↦ ?_) (fun h ↦ absurd hterm_d h)]
      · rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
          MvPolynomial.smul_eq_C_mul, mul_one, mul_assoc, MvPolynomial.coeff_C_mul,
          coeff_X_pow_mul, hcoeff_S]
      · have hk_lt : k < d := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hne
        rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
          MvPolynomial.smul_eq_C_mul, mul_one, mul_assoc, MvPolynomial.coeff_C_mul]
        have hzero : (MvPolynomial.X (emb j₀) ^ k * R).coeff
            (Finsupp.single (emb j₀) d + ν) = 0 := by
          refine MvPolynomial.notMem_support_iff.mp
            (MvPolynomial.notMem_support_of_degreeOf_lt (emb j₀) ?_)
          have hdeg_le : (MvPolynomial.X (emb j₀) ^ k * R).degreeOf (emb j₀) ≤ k := by
            refine (MvPolynomial.degreeOf_mul_le (emb j₀) _ _).trans ?_
            have hX : (MvPolynomial.X (emb j₀) ^ k : MvPolynomial (Fin n) ℝ).degreeOf (emb j₀) ≤
                k :=
              (MvPolynomial.degreeOf_pow_le (emb j₀) (MvPolynomial.X (emb j₀)) k).trans (by simp)
            omega
          rw [Finsupp.add_apply, Finsupp.single_eq_same, hν_zero, add_zero]
          exact hdeg_le.trans_lt hk_lt
        rw [hzero, mul_zero]

private lemma sum_single_emb_sum {n m : ℕ} (emb : Fin m ↪ Fin n) (d : ℕ) (S : Finset (Fin m)) :
    ((∑ j ∈ S, Finsupp.single (emb j) d).sum fun _ e ↦ e) = d * S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert j₀ S hj₀ ih =>
    rw [Finset.sum_insert hj₀, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_single_index rfl, ih, Finset.card_insert_of_notMem hj₀]
    ring

private lemma coeff_top_aeval_nodal_tribes {n s : ℕ} (hs : 1 ≤ s) (emb : Fin (s * s) ↪ Fin n)
    (L : Fin (s * s) → Polynomial ℝ) {d : ℕ} (hd_pos : 1 ≤ d) (hLd : ∀ j, (L j).natDegree = d)
    (hL_lead : ∀ j, (L j).coeff d ≠ 0) :
    (MvPolynomial.aeval
      (fun j ↦ Polynomial.aeval (MvPolynomial.X (emb j) : MvPolynomial (Fin n) ℝ) (L j))
      (multilinearExtension (fun z ↦ bitVal ℝ (squareTribes s z)))).coeff
        (∑ j : Fin (s * s), Finsupp.single (emb j) d) ≠ 0 := by
  set Q₀ : MvPolynomial (Fin (s * s)) ℝ :=
    multilinearExtension (fun z ↦ bitVal ℝ (squareTribes s z))
  set Φ : Fin (s * s) → MvPolynomial (Fin n) ℝ :=
    fun j ↦ Polynomial.aeval (MvPolynomial.X (emb j) : MvPolynomial (Fin n) ℝ) (L j)
  set μ_top : Fin n →₀ ℕ := ∑ j : Fin (s * s), Finsupp.single (emb j) d
  set m_top : Fin (s * s) →₀ ℕ := ∑ j : Fin (s * s), Finsupp.single j 1
  have htop_ne : Q₀.coeff m_top ≠ 0 := by
    rw [show Q₀.coeff m_top = (-1 : ℝ) ^ (s + 1) from
      PaperLib.BooleanFunction.topCoeff_multilinearExtension_blockTribes hs (squareTribeBlock s)
        (disjoint_squareTribeBlock s)
        (fun j ↦ Finset.card_pos.mp (by rw [card_squareTribeBlock]; exact hs))
        (biUnion_squareTribeBlock s)]
    positivity
  have hm_top_mem : m_top ∈ Q₀.support := MvPolynomial.mem_support_iff.mpr htop_ne
  have hmon_aeval : ∀ m : Fin (s * s) →₀ ℕ,
      MvPolynomial.aeval Φ (MvPolynomial.monomial m (Q₀.coeff m)) =
        MvPolynomial.C (Q₀.coeff m) * ∏ j ∈ m.support, (Φ j) ^ (m j) := fun m ↦ by
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
      MvPolynomial.smul_eq_C_mul, mul_one, Finsupp.prod, map_prod]
    simp only [map_pow, MvPolynomial.aeval_X]
  have haeval_sum : (MvPolynomial.aeval Φ Q₀).coeff μ_top =
      ∑ m ∈ Q₀.support,
        (MvPolynomial.aeval Φ (MvPolynomial.monomial m (Q₀.coeff m))).coeff μ_top := by
    have hQ : MvPolynomial.aeval Φ Q₀ =
        ∑ m ∈ Q₀.support, MvPolynomial.aeval Φ (MvPolynomial.monomial m (Q₀.coeff m)) := by
      conv_lhs => rw [Q₀.as_sum]
      exact map_sum (MvPolynomial.aeval Φ) _ _
    rw [hQ, MvPolynomial.coeff_sum]
  rw [haeval_sum, Finset.sum_eq_single m_top (fun m hm hne ↦ ?_) (fun h ↦ absurd hm_top_mem h)]
  · have hm_supp : m_top.support = Finset.univ := by ext j; simp [m_top]
    have hm_val : ∀ j : Fin (s * s), m_top j = 1 := fun j ↦ by simp [m_top]
    rw [hmon_aeval m_top, hm_supp, MvPolynomial.coeff_C_mul]
    have hprod_eq : (∏ j : Fin (s * s), (Φ j) ^ (m_top j)) = ∏ j : Fin (s * s), Φ j :=
      Finset.prod_congr rfl fun j _ ↦ by rw [hm_val j, pow_one]
    rw [hprod_eq, (degreeOf_and_coeff_prod_nodal emb L hLd Finset.univ).2]
    exact mul_ne_zero htop_ne (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hL_lead j)
  · have hex_j0 : ∃ j₀ : Fin (s * s), m j₀ = 0 := by
      by_contra! hall_pos
      refine hne ?_
      ext j
      have hle1 : m j ≤ 1 :=
        (MvPolynomial.le_degreeOf_of_mem_support j hm).trans
          (PaperLib.BooleanFunction.degreeOf_multilinearExtension_le_one _ j)
      have hge1 : 1 ≤ m j := Nat.pos_of_ne_zero (hall_pos j)
      have hm1 : m j = 1 := by omega
      simp [m_top, hm1]
    obtain ⟨j₀, hmj₀⟩ := hex_j0
    have hj₀_not : j₀ ∉ m.support := Finsupp.notMem_support_iff.mpr hmj₀
    rw [hmon_aeval m, MvPolynomial.coeff_C_mul]
    have hzero : (∏ j ∈ m.support, (Φ j) ^ (m j)).coeff μ_top = 0 := by
      refine MvPolynomial.notMem_support_iff.mp
        (MvPolynomial.notMem_support_of_degreeOf_lt (emb j₀) ?_)
      have hdeg0 : (∏ j ∈ m.support, (Φ j) ^ (m j)).degreeOf (emb j₀) = 0 := by
        refine Nat.eq_zero_of_le_zero
          ((MvPolynomial.degreeOf_prod_le (emb j₀) m.support _).trans ?_)
        rw [Finset.sum_eq_zero fun j hj ↦ ?_]
        have hΦ0 : (Φ j).degreeOf (emb j₀) = 0 :=
          degreeOf_aeval_X_of_ne (emb.injective.ne fun h : j₀ = j ↦ hj₀_not (h ▸ hj)) (L j)
        exact Nat.eq_zero_of_le_zero
          ((MvPolynomial.degreeOf_pow_le (emb j₀) (Φ j) (m j)).trans (by simp [hΦ0]))
      have hμ_j0 : μ_top (emb j₀) = d := by
        simp only [μ_top, Finset.sum_apply']
        rw [Finset.sum_eq_single j₀
          (fun j _ h ↦ Finsupp.single_eq_of_ne (emb.injective.ne h.symm))
          (fun h ↦ absurd (Finset.mem_univ j₀) h), Finsupp.single_eq_same]
      rw [hdeg0, hμ_j0]
      exact hd_pos
    rw [hzero, mul_zero]

/-- For $1 \le s$, $s^2 \le n$, $|A| \ge 2$, anchor $a \in A$, and distinct $b_0, b_1 \in B$,
`liftedSquareTribes s hns a b₀ b₁` has exact polynomial degree $(|A| - 1) s^2$. -/
theorem gridDegree_liftedSquareTribes {n s : ℕ} {A B : Finset ℝ} (hs : 1 ≤ s) (hns : s ^ 2 ≤ n)
    (hA : 2 ≤ A.card) (a : A) {b₀ b₁ : B} (hb : b₀ ≠ b₁) :
    gridDegree (liftedSquareTribes s hns a b₀ b₁) = (A.card - 1) * s ^ 2 := by
  classical
  set F := liftedSquareTribes s hns a b₀ b₁
  set d := A.card - 1
  have hd_pos : 1 ≤ d := by omega
  have hAne : A.Nonempty := ⟨a.1, a.2⟩
  let emb : Fin (s * s) ↪ Fin n :=
    ⟨fun k ↦ ⟨k.1, k.2.trans_le ((sq s).symm.trans_le hns)⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  set L₀ : Polynomial ℝ := PaperLib.Polynomial.gridNodalPoly A (a : ℝ)
  have hL₀_deg : L₀.natDegree = d := PaperLib.Polynomial.natDegree_gridNodalPoly a.2
  have hL₀_lead : L₀.coeff d ≠ 0 := by
    rw [← hL₀_deg, ← Polynomial.leadingCoeff]
    exact Polynomial.leadingCoeff_ne_zero.mpr (PaperLib.Polynomial.gridNodalPoly_ne_zero a.2)
  have h1L₀_coeff : (1 - L₀).coeff d = -L₀.coeff d := by
    have h10 : (1 : Polynomial ℝ).coeff d = 0 := by
      simp [Polynomial.coeff_one, Nat.ne_of_gt hd_pos]
    rw [Polynomial.coeff_sub, h10, zero_sub]
  have h1L₀_deg : (1 - L₀).natDegree = d := by
    refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (by rw [h1L₀_coeff]; simpa))
    exact (Polynomial.natDegree_sub_le 1 L₀).trans (max_le (by simp) hL₀_deg.le)
  let L : Fin (s * s) → Polynomial ℝ :=
    fun k ↦ if (finProdFinEquiv.symm k).1.1 = 0 then L₀ else 1 - L₀
  have hLd : ∀ k, (L k).natDegree = d := fun k ↦ by
    dsimp [L]; split_ifs <;> assumption
  have hL_lead : ∀ k, (L k).coeff d ≠ 0 := fun k ↦ by
    dsimp [L]; split_ifs
    · exact hL₀_lead
    · rw [h1L₀_coeff]; exact neg_ne_zero.mpr hL₀_lead
  set Q₀ : MvPolynomial (Fin (s * s)) ℝ :=
    multilinearExtension (fun z ↦ bitVal ℝ (squareTribes s z))
  let Φ : Fin (s * s) → MvPolynomial (Fin n) ℝ :=
    fun k ↦ Polynomial.aeval (MvPolynomial.X (emb k)) (L k)
  set P : MvPolynomial (Fin n) ℝ :=
    MvPolynomial.C (b₀ : ℝ) + MvPolynomial.C ((b₁ : ℝ) - (b₀ : ℝ)) * MvPolynomial.aeval Φ Q₀
  have hmon_aeval : ∀ m : Fin (s * s) →₀ ℕ,
      MvPolynomial.aeval Φ (MvPolynomial.monomial m (Q₀.coeff m)) =
        MvPolynomial.C (Q₀.coeff m) * ∏ k ∈ m.support, (Φ k) ^ (m k) := fun m ↦ by
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
      MvPolynomial.smul_eq_C_mul, mul_one, Finsupp.prod, map_prod]
    simp only [map_pow, MvPolynomial.aeval_X]
  have hP_degOf : ∀ i : Fin n, P.degreeOf i ≤ d := fun i ↦ by
    refine (MvPolynomial.degreeOf_add_le i _ _).trans (max_le (by simp) ?_)
    refine (MvPolynomial.degreeOf_C_mul_le _ i _).trans ?_
    conv_lhs => rw [Q₀.as_sum]
    rw [map_sum (MvPolynomial.aeval Φ)]
    refine (MvPolynomial.degreeOf_sum_le i _ _).trans (Finset.sup_le fun m hm ↦ ?_)
    rw [hmon_aeval m]
    refine (MvPolynomial.degreeOf_C_mul_le _ i _).trans ?_
    refine (MvPolynomial.degreeOf_prod_le i m.support _).trans ?_
    have hfac : ∀ k ∈ m.support, ((Φ k) ^ (m k)).degreeOf i ≤
        if emb k = i then d else 0 := fun k _hk ↦ by
      by_cases hki : emb k = i
      · subst hki
        have hmk : m k ≤ 1 :=
          (MvPolynomial.le_degreeOf_of_mem_support k hm).trans
            (PaperLib.BooleanFunction.degreeOf_multilinearExtension_le_one _ k)
        have hΦk : (Φ k).degreeOf (emb k) ≤ d :=
          (degreeOf_aeval_X_le (emb k) (L k)).trans (hLd k).le
        simpa using (MvPolynomial.degreeOf_pow_le (emb k) (Φ k) (m k)).trans
          ((Nat.mul_le_mul hmk hΦk).trans (by simp))
      · have hΦ0 : (Φ k).degreeOf i = 0 := degreeOf_aeval_X_of_ne (Ne.symm hki) (L k)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hki]
        exact (MvPolynomial.degreeOf_pow_le i (Φ k) (m k)).trans (by simp [hΦ0])
    refine (Finset.sum_le_sum hfac).trans ?_
    by_cases hex : ∃ k ∈ m.support, emb k = i
    · obtain ⟨k₀, hk₀, rfl⟩ := hex
      rw [Finset.sum_eq_single k₀
        (fun k _ hne ↦ by simp [emb.injective.ne hne])
        (fun h ↦ absurd hk₀ h)]
      simp
    · push Not at hex
      rw [Finset.sum_eq_zero fun k hk ↦ by simp [hex k hk]]
      exact Nat.zero_le d
  have hP_rep : RepresentsOnGrid P F := fun x ↦ by
    simp only [P, map_add, map_mul, MvPolynomial.eval_C, eval_aeval_eq]
    have hΦ_eval : (fun k : Fin (s * s) ↦ MvPolynomial.eval (fun i ↦ (x i : ℝ)) (Φ k)) =
        fun k : Fin (s * s) ↦ bitVal ℝ (polarizeTribesInput s
          (fun j ↦ decide (x (emb j) = a)) k) := by
      ext k
      have hL₀_ev : L₀.eval (x (emb k) : ℝ) = bitVal ℝ (decide (x (emb k) = a)) := by
        rw [PaperLib.Polynomial.eval_gridNodalPoly a.2 (x (emb k)).2]
        by_cases hxa : x (emb k) = a
        · simp [hxa, bitVal]
        · have hneR : (x (emb k) : ℝ) ≠ (a : ℝ) := fun h ↦ hxa (Subtype.ext h)
          simp [hxa, hneR, bitVal]
      dsimp [Φ, L, polarizeTribesInput]
      rw [eval_aeval_X]
      split_ifs
      · exact hL₀_ev
      · rw [Polynomial.eval_sub, Polynomial.eval_one, hL₀_ev, bitVal_not]
    rw [hΦ_eval, eval_multilinearExtension]
    exact (coe_liftedSquareTribes s hns a b₀ b₁ x).symm
  rw [gridDegree, ← eq_gridPoly_of_degreeOf_le_of_representsOnGrid hAne hP_degOf hP_rep]
  refine le_antisymm ?_ ?_
  · refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    conv_lhs => rw [Q₀.as_sum]
    rw [map_sum (MvPolynomial.aeval Φ)]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm ↦ ?_)
    rw [hmon_aeval m]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_finsetProd m.support _).trans ?_
    have hterm : ∀ k ∈ m.support, ((Φ k) ^ (m k)).totalDegree ≤ d := fun k _hk ↦ by
      have hmk : m k ≤ 1 :=
        (MvPolynomial.le_degreeOf_of_mem_support k hm).trans
          (PaperLib.BooleanFunction.degreeOf_multilinearExtension_le_one _ k)
      have hΦt : (Φ k).totalDegree ≤ d :=
        (totalDegree_aeval_X_le (emb k) (L k)).trans (hLd k).le
      exact (MvPolynomial.totalDegree_pow (Φ k) (m k)).trans
        ((Nat.mul_le_mul hmk hΦt).trans (by simp))
    calc
      (∑ k ∈ m.support, ((Φ k) ^ (m k)).totalDegree) ≤ ∑ _k ∈ m.support, d :=
        Finset.sum_le_sum hterm
      _ = m.support.card * d := by simp
      _ ≤ (s * s) * d :=
        Nat.mul_le_mul_right d
          ((Finset.card_le_univ m.support).trans_eq (Fintype.card_fin (s * s)))
      _ = d * s ^ 2 := by rw [sq, mul_comm]
  · set μ_top : Fin n →₀ ℕ := ∑ k : Fin (s * s), Finsupp.single (emb k) d
    have hμ_sum : (μ_top.sum fun _ e ↦ e) = d * s ^ 2 := by
      simpa [sq] using sum_single_emb_sum emb d Finset.univ
    have hμ_ne0 : μ_top ≠ 0 := fun h0 ↦ by
      have hsum0 : (μ_top.sum fun _ e ↦ e) = 0 := by simp [h0]
      rw [hμ_sum] at hsum0
      have hpos : 1 ≤ d * s ^ 2 := by nlinarith
      omega
    have hC0 : (MvPolynomial.C (b₀ : ℝ) : MvPolynomial (Fin n) ℝ).coeff μ_top = 0 := by
      rw [MvPolynomial.coeff_C]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hμ_ne0
    have hP_coeff : P.coeff μ_top ≠ 0 := by
      have hadd_c : P.coeff μ_top =
          ((b₁ : ℝ) - (b₀ : ℝ)) * (MvPolynomial.aeval Φ Q₀).coeff μ_top := by
        dsimp only [P]
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hC0, zero_add, MvPolynomial.coeff_C_mul]
      rw [hadd_c]
      exact mul_ne_zero (sub_ne_zero.mpr fun h ↦ hb (Subtype.ext h.symm))
        (coeff_top_aeval_nodal_tribes hs emb L hd_pos hLd hL_lead)
    rw [← hμ_sum]
    exact MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hP_coeff)

private lemma filter_liftedSquareTribes_subset {n s : ℕ} {A B : Finset ℝ} [DecidableEq A]
    [DecidableEq B] (hns : s ^ 2 ≤ n) (a : A) (b₀ b₁ : B) (x : Fin n → A) :
    (Finset.univ : Finset (Fin n → A)).filter
        (fun y ↦ hammingDist x y = 1 ∧
          liftedSquareTribes s hns a b₀ b₁ y ≠ liftedSquareTribes s hns a b₀ b₁ x) ⊆
      (sensitiveCoords (polarizedSquareTribes s)
        (fun k : Fin (s * s) ↦ decide (x ⟨k.1, k.2.trans_le ((sq s).symm.trans_le hns)⟩ =
          a))).biUnion
        (fun k ↦ ((Finset.univ : Finset A).erase
          (x ⟨k.1, k.2.trans_le ((sq s).symm.trans_le hns)⟩)).image
          (fun c ↦ Function.update x ⟨k.1, k.2.trans_le ((sq s).symm.trans_le hns)⟩ c)) := by
  set F := liftedSquareTribes s hns a b₀ b₁
  set z : BitString (s * s) :=
    fun k ↦ decide (x ⟨k.1, k.2.trans_le ((sq s).symm.trans_le hns)⟩ = a)
  intro y hy
  rcases Finset.mem_filter.mp hy with ⟨_, hdist, hFne⟩
  obtain ⟨i, c, hcx, rfl⟩ := piHammingGraph_adj_iff_exists_update.mp
    (piHammingGraph_adj_iff_hammingDist_eq_one.mpr hdist)
  have hi_lt : i.1 < s * s := by
    by_contra! hge
    refine hFne ?_
    simp only [F, liftedSquareTribes_eq_ite]
    have hvec_eq : (fun k : Fin (s * s) ↦
        decide (Function.update x i c ⟨k.1, k.2.trans_le ((sq s).symm.trans_le hns)⟩ = a)) = z := by
      ext k
      have hki : (⟨k.1, k.2.trans_le ((sq s).symm.trans_le hns)⟩ : Fin n) ≠ i := fun h ↦ by
        have hv : k.1 = i.1 := congrArg Fin.val h
        have := k.2
        omega
      simp [z, Function.update_of_ne hki]
    rw [hvec_eq]
  let k₀ : Fin (s * s) := ⟨i.1, hi_lt⟩
  have hik₀ : (⟨k₀.1, k₀.2.trans_le ((sq s).symm.trans_le hns)⟩ : Fin n) = i := Fin.ext rfl
  set z' : BitString (s * s) :=
    fun k ↦ decide (Function.update x i c ⟨k.1, k.2.trans_le ((sq s).symm.trans_le hns)⟩ = a)
  have htribes_ne : polarizedSquareTribes s z' ≠ polarizedSquareTribes s z := fun heq ↦
    hFne (by simp only [F, liftedSquareTribes_eq_ite]; exact congrArg (if · then b₁ else b₀) heq)
  have hz'_other : ∀ k : Fin (s * s), k ≠ k₀ → z' k = z k := fun k hkk₀ ↦ by
    have hne_i : (⟨k.1, k.2.trans_le ((sq s).symm.trans_le hns)⟩ : Fin n) ≠ i :=
      fun h ↦ hkk₀ (Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
    simp [z', z, Function.update_of_ne hne_i]
  have hz'_k₀ : z' k₀ = !z k₀ := by
    by_contra hnot
    have heq_k₀ : z' k₀ = z k₀ := by cases h1 : z' k₀ <;> cases h2 : z k₀ <;> simp_all
    exact htribes_ne (congrArg _ (funext fun k ↦ by
      by_cases hkk₀ : k = k₀
      · rw [hkk₀, heq_k₀]
      · exact hz'_other k hkk₀))
  have hz'_flip : z' = Function.update z k₀ (!z k₀) := funext fun k ↦ by
    by_cases hkk₀ : k = k₀
    · rw [hkk₀, Function.update_self, hz'_k₀]
    · rw [Function.update_of_ne hkk₀, hz'_other k hkk₀]
  have hk₀_sens : k₀ ∈ sensitiveCoords (polarizedSquareTribes s) z := by
    refine mem_sensitiveCoords.mpr ?_
    change polarizedSquareTribes s (Function.update z k₀ (!z k₀)) ≠ polarizedSquareTribes s z
    rwa [← hz'_flip]
  exact Finset.mem_biUnion.mpr ⟨k₀, hk₀_sens, Finset.mem_image.mpr
    ⟨c, Finset.mem_erase.mpr ⟨by rwa [hik₀], Finset.mem_univ c⟩, by rw [hik₀]⟩⟩

/-- At the constant anchor point $(a, \dots, a) \in A^n$, `liftedSquareTribes` attains local
sensitivity $(|A| - 1) s$ whenever $1 \le s$, $s^2 \le n$, and $b_0 \ne b_1$. -/
theorem gridLocalSensitivity_liftedSquareTribes_const {n s : ℕ} {A B : Finset ℝ} (hs : 1 ≤ s)
    (hns : s ^ 2 ≤ n) (a : A) {b₀ b₁ : B} (hb : b₀ ≠ b₁) :
    gridLocalSensitivity (liftedSquareTribes s hns a b₀ b₁) (fun _ ↦ a) = (A.card - 1) * s := by
  classical
  set F := liftedSquareTribes s hns a b₀ b₁
  set x₀ : Fin n → A := fun _ ↦ a
  let idx (k : Fin (s * s)) : Fin n := ⟨k.1, k.2.trans_le ((sq s).symm.trans_le hns)⟩
  have hidx_inj : Function.Injective idx := fun _ _ h ↦ Fin.ext (Fin.mk.inj h)
  set S_true := sensitiveCoords (polarizedSquareTribes s) (fun _ ↦ true)
  let N_k : Fin (s * s) → Finset (Fin n → A) := fun k ↦
    ((Finset.univ : Finset A).erase a).image (fun c ↦ Function.update x₀ (idx k) c)
  have hx₀_vec : (fun k : Fin (s * s) ↦ decide (x₀ (idx k) = a)) = fun _ ↦ true :=
    funext fun _ ↦ by simp [x₀]
  have hfilter_eq : (Finset.univ : Finset (Fin n → A)).filter
      (fun y ↦ hammingDist x₀ y = 1 ∧ F y ≠ F x₀) = S_true.biUnion N_k := by
    refine Finset.Subset.antisymm ?_ ?_
    · have hsub := filter_liftedSquareTribes_subset hns a b₀ b₁ x₀
      change _ ⊆ (sensitiveCoords (polarizedSquareTribes s)
        (fun k : Fin (s * s) ↦ decide (x₀ (idx k) = a))).biUnion N_k at hsub
      rwa [hx₀_vec] at hsub
    · intro y hy
      obtain ⟨k₀, hk₀_sens, hy_img⟩ := Finset.mem_biUnion.mp hy
      obtain ⟨c, hc_erase, rfl⟩ := Finset.mem_image.mp hy_img
      have hca : c ≠ a := (Finset.mem_erase.mp hc_erase).1
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [← hammingGraph_adj_iff_hammingDist_eq_one]
        exact adj_hammingGraph_update x₀ (idx k₀) hca
      · have hvec :
            (fun k : Fin (s * s) ↦ decide (Function.update x₀ (idx k₀) c (idx k) = a)) =
              Function.update (fun _ : Fin (s * s) ↦ true) k₀ false := by
          ext k
          by_cases hkk₀ : k = k₀
          · rw [hkk₀, Function.update_self, Function.update_self]
            exact decide_eq_false hca
          · rw [Function.update_of_ne hkk₀, Function.update_of_ne (hidx_inj.ne hkk₀)]
            simp [x₀]
        have hbool_ne : polarizedSquareTribes s
            (Function.update (fun _ : Fin (s * s) ↦ true) k₀ false) ≠
            polarizedSquareTribes s (fun _ ↦ true) := by
          have hs' : polarizedSquareTribes s
              (Function.update (fun _ : Fin (s * s) ↦ true) k₀
                (!(fun _ : Fin (s * s) ↦ true) k₀)) ≠
              polarizedSquareTribes s (fun _ ↦ true) :=
            mem_sensitiveCoords.mp hk₀_sens
          simpa using hs'
        simp only [F, liftedSquareTribes_eq_ite]
        change (if polarizedSquareTribes s
            (fun k ↦ decide (Function.update x₀ (idx k₀) c (idx k) = a)) then b₁ else b₀) ≠
          (if polarizedSquareTribes s (fun k ↦ decide (x₀ (idx k) = a)) then b₁ else b₀)
        rw [hvec, hx₀_vec]
        cases h1 : polarizedSquareTribes s (fun _ ↦ true) <;>
          cases h2 : polarizedSquareTribes s (Function.update (fun _ ↦ true) k₀ false)
        · exact absurd (h2.trans h1.symm) hbool_ne
        · simpa using hb.symm
        · simpa using hb
        · exact absurd (h2.trans h1.symm) hbool_ne
  have hdisj : (S_true : Set (Fin (s * s))).PairwiseDisjoint N_k :=
    fun k₁ _ k₂ _ hne ↦ Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦ by
      obtain ⟨c₁, hc₁, rfl⟩ := Finset.mem_image.mp hy₁
      obtain ⟨c₂, -, h₂⟩ := Finset.mem_image.mp hy₂
      have hval := congrFun h₂ (idx k₁)
      rw [Function.update_self, Function.update_of_ne (hidx_inj.ne hne)] at hval
      exact (Finset.mem_erase.mp hc₁).1 hval.symm
  rw [gridLocalSensitivity_eq_card_filter, hfilter_eq, Finset.card_biUnion hdisj]
  have hcard_each : ∀ k ∈ S_true, (N_k k).card = A.card - 1 := fun k _ ↦ by
    dsimp [N_k]
    rw [Finset.card_image_of_injective _ (Function.update_injective x₀ (idx k)),
      Finset.card_erase_of_mem (Finset.mem_attach A a), Finset.card_attach]
  rw [Finset.sum_congr rfl hcard_each, Finset.sum_const, smul_eq_mul]
  have hS_card : S_true.card = s := sensitivityAt_polarizedSquareTribes_true hs
  rw [hS_card, mul_comm]

/-- At every point $x \in A^n$, `liftedSquareTribes` has local sensitivity at most
$(|A| - 1) s$ whenever $1 \le s$ and $s^2 \le n$. -/
theorem gridLocalSensitivity_liftedSquareTribes_le {n s : ℕ} {A B : Finset ℝ} (hs : 1 ≤ s)
    (hns : s ^ 2 ≤ n) (a : A) (b₀ b₁ : B) (x : Fin n → A) :
    gridLocalSensitivity (liftedSquareTribes s hns a b₀ b₁) x ≤ (A.card - 1) * s := by
  classical
  set z : BitString (s * s) :=
    fun k ↦ decide (x ⟨k.1, k.2.trans_le ((sq s).symm.trans_le hns)⟩ = a)
  set S_z := sensitiveCoords (polarizedSquareTribes s) z
  let M_k : Fin (s * s) → Finset (Fin n → A) := fun k ↦
    ((Finset.univ : Finset A).erase (x ⟨k.1, k.2.trans_le ((sq s).symm.trans_le hns)⟩)).image
      (fun c ↦ Function.update x ⟨k.1, k.2.trans_le ((sq s).symm.trans_le hns)⟩ c)
  rw [gridLocalSensitivity_eq_card_filter]
  calc
    ((Finset.univ : Finset (Fin n → A)).filter
        (fun y ↦ hammingDist x y = 1 ∧
          liftedSquareTribes s hns a b₀ b₁ y ≠ liftedSquareTribes s hns a b₀ b₁ x)).card ≤
        (S_z.biUnion M_k).card :=
      Finset.card_le_card (filter_liftedSquareTribes_subset hns a b₀ b₁ x)
    _ ≤ ∑ k ∈ S_z, (M_k k).card := Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ S_z, (A.card - 1) := Finset.sum_le_sum fun k _ ↦ by
      dsimp [M_k]
      refine Finset.card_image_le.trans_eq ?_
      rw [Finset.card_erase_of_mem (Finset.mem_attach A _), Finset.card_attach]
    _ = (A.card - 1) * S_z.card := by simp [mul_comm]
    _ = (A.card - 1) * sensitivityAt (polarizedSquareTribes s) z := rfl
    _ ≤ (A.card - 1) * s :=
      Nat.mul_le_mul_left _ (sensitivityAt_polarizedSquareTribes_le hs z)

/-- For $1 \le s$, $s^2 \le n$, anchor $a \in A$, and distinct $b_0, b_1 \in B$,
`liftedSquareTribes s hns a b₀ b₁` has exact global sensitivity $(|A| - 1) s$. -/
theorem gridSensitivity_liftedSquareTribes {n s : ℕ} {A B : Finset ℝ} (hs : 1 ≤ s)
    (hns : s ^ 2 ≤ n) (a : A) {b₀ b₁ : B} (hb : b₀ ≠ b₁) :
    gridSensitivity (liftedSquareTribes s hns a b₀ b₁) = (A.card - 1) * s := by
  refine le_antisymm
    (gridSensitivity_le_iff.mpr (gridLocalSensitivity_liftedSquareTribes_le hs hns a b₀ b₁)) ?_
  rw [← gridLocalSensitivity_liftedSquareTribes_const hs hns a hb]
  exact gridLocalSensitivity_le_gridSensitivity _ (fun _ ↦ a)

/-- **Exact Degree and Sensitivity of Lifted Square-Tribes** (Proposition 4.3 construction,
`main2.tex:618-628`): whenever $1 \le s$, $s^2 \le n$, $|A| \ge 2$, and $|B| \ge 2$, there exists
a function $F : A^n \to B$ satisfying $\deg(F) = (|A| - 1) s^2$, $s(F) = (|A| - 1) s$, and
$s(F) = \sqrt{(|A| - 1)\,\deg(F)}$. -/
theorem exists_gridFunction_deg_and_sensitivity_eq {n s : ℕ} {A B : Finset ℝ} (hs : 1 ≤ s)
    (hns : s ^ 2 ≤ n) (hA : 2 ≤ A.card) (hB : 2 ≤ B.card) :
    ∃ F : (Fin n → A) → B,
      gridDegree F = (A.card - 1) * s ^ 2 ∧
      gridSensitivity F = (A.card - 1) * s ∧
      (gridSensitivity F : ℝ) = Real.sqrt (((A.card : ℝ) - 1) * (gridDegree F : ℝ)) := by
  obtain ⟨a_val, ha_mem⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) hA)
  obtain ⟨b₀_val, hb₀_mem, b₁_val, hb₁_mem, hb_ne⟩ :=
    Finset.one_lt_card.mp (lt_of_lt_of_le (by decide : 1 < 2) hB)
  let a : A := ⟨a_val, ha_mem⟩
  let b₀ : B := ⟨b₀_val, hb₀_mem⟩
  let b₁ : B := ⟨b₁_val, hb₁_mem⟩
  have hb : b₀ ≠ b₁ := fun h ↦ hb_ne (congrArg Subtype.val h)
  let F := liftedSquareTribes s hns a b₀ b₁
  have hdeg : gridDegree F = (A.card - 1) * s ^ 2 :=
    gridDegree_liftedSquareTribes hs hns hA a hb
  have hsens : gridSensitivity F = (A.card - 1) * s :=
    gridSensitivity_liftedSquareTribes hs hns a hb
  refine ⟨F, hdeg, hsens, ?_⟩
  have hsub : ((A.card - 1 : ℕ) : ℝ) = (A.card : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ A.card), Nat.cast_one]
  have hdegR : (gridDegree F : ℝ) = ((A.card : ℝ) - 1) * (s : ℝ) ^ 2 := by
    rw [hdeg, Nat.cast_mul, Nat.cast_pow, hsub]
  have hsensR : (gridSensitivity F : ℝ) = ((A.card : ℝ) - 1) * (s : ℝ) := by
    rw [hsens, Nat.cast_mul, hsub]
  have hprod : ((A.card : ℝ) - 1) * (gridDegree F : ℝ) = (gridSensitivity F : ℝ) ^ 2 := by
    rw [hdegR, hsensR]
    ring
  rw [hprod, Real.sqrt_sq (Nat.cast_nonneg _)]

/-- **Nontrivial Upper-Bound Family on $A^n \to B$** (Proposition 4.3, `main2.tex:614-628`): for
$n \ge 1$, $|A| \ge 2$, and $|B| \ge 2$, there exists a non-constant function $F : A^n \to B$ with
$\deg(F) \ge 1$ and $s(F) \le \sqrt{(|A| - 1)\,\deg(F)}$. -/
theorem prop_ub {n : ℕ} {A B : Finset ℝ} (hn : 1 ≤ n) (hA : 2 ≤ A.card) (hB : 2 ≤ B.card) :
    ∃ F : (Fin n → A) → B,
      1 ≤ gridDegree F ∧
      (gridSensitivity F : ℝ) ≤ Real.sqrt (((A.card : ℝ) - 1) * (gridDegree F : ℝ)) := by
  obtain ⟨F, hdeg, _, heq⟩ :=
    exists_gridFunction_deg_and_sensitivity_eq (s := 1) le_rfl (by simpa using hn) hA hB
  exact ⟨F, by omega, heq.le⟩

/-- **Unconditional Upper-Bound Statement for Nonempty Domain and Codomain** (Proposition 4.3,
`main2.tex:614-616`): for $n \ge 1$ and nonempty finite sets $A, B \subseteq \mathbb{R}$, there
exists $F : A^n \to B$ satisfying $0 \le |A| - 1$ and $s(F) \le \sqrt{(|A| - 1)\,\deg(F)}$. -/
theorem prop_ub_of_nonempty {n : ℕ} {A B : Finset ℝ} (hn : 1 ≤ n) (hA : A.Nonempty)
    (hB : B.Nonempty) :
    ∃ F : (Fin n → A) → B,
      0 ≤ (A.card : ℝ) - 1 ∧
      (gridSensitivity F : ℝ) ≤ Real.sqrt (((A.card : ℝ) - 1) * (gridDegree F : ℝ)) := by
  have hA1 : (0 : ℝ) ≤ (A.card : ℝ) - 1 := by
    have h1 : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hA
    linarith
  rcases lt_or_ge A.card 2 with _ | hA2
  · obtain ⟨b, hb⟩ := hB
    exact ⟨fun _ ↦ ⟨b, hb⟩, hA1, by simp⟩
  · rcases lt_or_ge B.card 2 with _ | hB2
    · obtain ⟨b, hb⟩ := hB
      exact ⟨fun _ ↦ ⟨b, hb⟩, hA1, by simp⟩
    · obtain ⟨F, _, hle⟩ := prop_ub hn hA2 hB2
      exact ⟨F, hA1, hle⟩

/-- **Concrete Ternary 4-Variable Joint Non-Vacuity Witness**: for $A = \{0, 1, 2\} \subseteq
\mathbb{R}$ and $B = \{0, 1\} \subseteq \mathbb{R}$, there exists a function
$F : (\mathrm{Fin}\,4 \to A) \to B$ simultaneously attaining $\deg(F) = 8$, $s(F) = 4$,
$0 < |A| - 1$, $\sqrt{\deg(F) / (|A| - 1)} \le s(F)$, and
$s(F) = \sqrt{(|A| - 1)\,\deg(F)}$. -/
theorem ternary_four_sensitivity_degree_witness :
    let A : Finset ℝ := {0, 1, 2}
    let B : Finset ℝ := {0, 1}
    ∃ F : (Fin 4 → A) → B,
      gridDegree F = 8 ∧
      gridSensitivity F = 4 ∧
      0 < (A.card : ℝ) - 1 ∧
      Real.sqrt ((gridDegree F : ℝ) / ((A.card : ℝ) - 1)) ≤ (gridSensitivity F : ℝ) ∧
      (gridSensitivity F : ℝ) = Real.sqrt (((A.card : ℝ) - 1) * (gridDegree F : ℝ)) := by
  intro A B
  have hA_card : A.card = 3 := by
    have h0 : (0 : ℝ) ∉ ({1, 2} : Finset ℝ) := by norm_num
    have h1 : (1 : ℝ) ∉ ({2} : Finset ℝ) := by norm_num
    change (insert (0 : ℝ) ({1, 2} : Finset ℝ)).card = 3
    rw [Finset.card_insert_of_notMem h0, Finset.card_insert_of_notMem h1, Finset.card_singleton]
  have hB_card : B.card = 2 := Finset.card_pair zero_ne_one
  obtain ⟨F, hdeg, hsens, heq⟩ :=
    exists_gridFunction_deg_and_sensitivity_eq (n := 4) (s := 2) (A := A) (B := B)
      (by decide) (by decide) (by omega) (by omega)
  refine ⟨F, ?_, ?_, ?_, thm_sensitivityConjecture A B (by omega) F, heq⟩
  · rw [hdeg, hA_card]
    norm_num
  · rw [hsens, hA_card]
  · rw [hA_card]
    norm_num

end UpperBoundAndWitness

end Papers.arxiv_2505_08951
