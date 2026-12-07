module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Galligo, Joseph Najnudel, Truong Vu,
   "Dynamics of rotationally invariant polynomial root sets under iterated differentiations",
   arXiv:2506.06263, https://arxiv.org/abs/2506.06263. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.Finset.Sort
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.Complex.Trigonometric


/-!
# Core Definitions and Carrier APIs for Rotationally Invariant Root Dynamics

Foundational definitions and `@[simp]` / unfolding APIs for ordered root simplices, weighted
derivative polynomials, sorted real and complex root empirical measures, rotationally invariant
product polynomials $P_{n,m}$, polar-coordinate product measures $\nu \otimes \mathrm{unif}$,
finite-measure quantile functions on $\mathbb{R}_+$, and the limiting radial and planar laws
$\nu_t$ and $\mu_t = \nu_t \otimes \mathrm{unif}$.

## Main declarations

- `Papers.arxiv_2506_06263.OrderedTuple`, `Papers.arxiv_2506_06263.PosOrderedTuple`,
  `Papers.arxiv_2506_06263.StrictOrderedPosTuple`: ordered real and positive radius simplices.
- `Papers.arxiv_2506_06263.weightedRootDerivPoly`: the weighted polynomial
  $\sum_{j=1}^n w_j \prod_{\ell \ne j} (X - z_\ell)$ and its evaluation, scaling, shift, and
  derivative identities.
- `Papers.arxiv_2506_06263.sortedRootsAsc`,
  `Papers.arxiv_2506_06263.realRootEmpiricalMeasure`,
  `Papers.arxiv_2506_06263.complexRootEmpiricalMeasure`: nondecreasing root tuples and empirical
  probability measures of real and complex polynomial roots.
- `Papers.arxiv_2506_06263.radialPoly`, `Papers.arxiv_2506_06263.radialPolyReal`,
  `Papers.arxiv_2506_06263.radialPoly_eq_prod_roots_of_unity`: rotationally invariant
  polynomials $P_{n,m}(z) = \prod_{j=1}^n (z^m - r_j^m)$ and their factorization over $m$-th roots
  of unity.
- `Papers.arxiv_2506_06263.polarProductMeasure`, `Papers.arxiv_2506_06263.finiteQuantile`,
  `Papers.arxiv_2506_06263.limitingRadialLaw`, `Papers.arxiv_2506_06263.limitingPolarLaw`:
  polar-coordinate product measure $\nu \otimes \mathrm{unif}$, nonnegative quantile function
  $q_\nu(\alpha) = \inf \{y \ge 0 : \nu([0, y]) \ge \alpha\}$, and limiting radial/planar laws.

## Source correspondence

- `Dynamicsofrootsets.tex` (`arXiv:2506.06263v2`):
  - Section 2 (lines 202–208): `OrderedTuple` ($\Delta_n$) and
    `weightedRootDerivPoly`.
  - Section 3 (lines 357–397): `polarProductMeasure` ($\nu \otimes \mathrm{unif}$),
    `polarProductMeasure_ball_eq` ($\mu_0(\mathbb{D}_s) = \nu_0([0, s))$), `radialPoly` ($P_{n,m}$),
    and `radialPoly_eq_prod_roots_of_unity` ((4)).
  - Section 4 (lines 444–457): `finiteQuantile` ($q_\nu$), `limitingRadialLaw`
    ($\nu_t$), and `limitingPolarLaw` ($\mu_t = \nu_t \otimes \mathrm{unif}$).
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2506_06263

/-! ### Ordered simplices and weighted derivative polynomials -/

section SimplicesAndWeightedPolys

/-- The ordered simplex $\Delta_n = \{(z_1, \dots, z_n) \in \mathbb{R}^n : z_1 \le \dots \le z_n\}$
endowed with the componentwise partial order $\preccurlyeq$. -/
abbrev OrderedTuple (n : ℕ) : Type := {z : Fin n → ℝ // Monotone z}

/-- Nondecreasing tuple of strictly positive radii $0 < r_1 \le \dots \le r_n$. -/
abbrev PosOrderedTuple (n : ℕ) : Type := {r : Fin n → ℝ // Monotone r ∧ ∀ i, 0 < r i}

/-- Strictly increasing tuple of strictly positive radii $0 < r_1 < \dots < r_n$. -/
abbrev StrictOrderedPosTuple (n : ℕ) : Type := {r : Fin n → ℝ // StrictMono r ∧ ∀ i, 0 < r i}

/-- The weighted derivative-like polynomial
$\sum_{j=1}^n w_j \prod_{\ell \ne j} (X - z_\ell) \in \mathbb{R}[X]$. -/
def weightedRootDerivPoly {n : ℕ} (w z : Fin n → ℝ) : ℝ[X] :=
  ∑ j : Fin n, C (w j) * ∏ l ∈ Finset.univ.erase j, (X - C (z l))

/-- Definitional unfolding of `weightedRootDerivPoly`. -/
theorem weightedRootDerivPoly_def {n : ℕ} (w z : Fin n → ℝ) :
    weightedRootDerivPoly w z =
      ∑ j : Fin n, C (w j) * ∏ l ∈ Finset.univ.erase j, (X - C (z l)) := (rfl)

/-- Evaluation of `weightedRootDerivPoly w z` at a real point `x`. -/
@[simp, grind =]
theorem weightedRootDerivPoly_eval {n : ℕ} (w z : Fin n → ℝ) (x : ℝ) :
    (weightedRootDerivPoly w z).eval x =
      ∑ j : Fin n, w j * ∏ l ∈ Finset.univ.erase j, (x - z l) := by
  have hprod : ∀ s : Finset (Fin n),
      (∏ l ∈ s, (X - C (z l))).eval x = ∏ l ∈ s, (x - z l) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.prod_insert ha, ih]
  simp [weightedRootDerivPoly_def, eval_finsetSum, hprod]

/-- When all weights equal `1`, `weightedRootDerivPoly` is the derivative of
$\prod_{\ell=1}^n (X - z_\ell)$. -/
theorem weightedRootDerivPoly_one_eq_derivative_prod {n : ℕ} (z : Fin n → ℝ) :
    weightedRootDerivPoly (fun _ ↦ 1) z = (∏ l : Fin n, (X - C (z l))).derivative := by
  classical
  rw [weightedRootDerivPoly_def, derivative_prod_finset]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp

/-- Scaling all weights by `c` scales `weightedRootDerivPoly` by `C c`. -/
theorem weightedRootDerivPoly_smul {n : ℕ} (c : ℝ) (w z : Fin n → ℝ) :
    weightedRootDerivPoly (fun j ↦ c * w j) z = C c * weightedRootDerivPoly w z := by
  rw [weightedRootDerivPoly_def, weightedRootDerivPoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, mul_assoc]

/-- Translating the variable by `+ a` shifts all roots in `weightedRootDerivPoly` by `- a`. -/
theorem weightedRootDerivPoly_comp_X_add_C {n : ℕ} (w z : Fin n → ℝ) (a : ℝ) :
    (weightedRootDerivPoly w z).comp (X + C a) = weightedRootDerivPoly w (fun j ↦ z j - a) := by
  rw [weightedRootDerivPoly_def, weightedRootDerivPoly_def, sum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comp, C_comp, prod_comp]
  congr 1
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  rw [sub_comp, X_comp, C_comp, map_sub]
  ring

/-- Degree upper bound `natDegree ≤ n - 1` for `weightedRootDerivPoly`. -/
theorem natDegree_weightedRootDerivPoly_le {n : ℕ} (w z : Fin n → ℝ) :
    (weightedRootDerivPoly w z).natDegree ≤ n - 1 := by
  classical
  rw [weightedRootDerivPoly_def]
  refine (natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun j _ ↦ ?_⟩
  refine (natDegree_C_mul_le (w j) _).trans ?_
  refine (natDegree_prod_le _ _).trans ?_
  simp [Finset.card_erase_of_mem (Finset.mem_univ j)]

/-- Coefficient of `X ^ (n - 1)` in `weightedRootDerivPoly w z`. -/
theorem coeff_natDegree_weightedRootDerivPoly {n : ℕ} (w z : Fin n → ℝ) :
    (weightedRootDerivPoly w z).coeff (n - 1) = ∑ j : Fin n, w j := by
  classical
  rw [weightedRootDerivPoly_def, finsetSum_coeff]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coeff_C_mul]
  have hmonic : (∏ l ∈ Finset.univ.erase j, (X - C (z l))).Monic :=
    monic_prod_of_monic _ _ fun l _ ↦ monic_X_sub_C (z l)
  have hdeg : (∏ l ∈ Finset.univ.erase j, (X - C (z l))).natDegree = n - 1 := by
    rw [natDegree_prod_of_monic _ _ fun l _ ↦ monic_X_sub_C (z l)]
    simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
  rw [← hdeg, hmonic.coeff_natDegree, mul_one]

/-- When `∑ j, w j ≠ 0`, `weightedRootDerivPoly w z` has `natDegree = n - 1` and
leading coefficient `∑ j, w j`. -/
theorem natDegree_and_leadingCoeff_weightedRootDerivPoly {n : ℕ}
    {w : Fin n → ℝ} (hw : ∑ j : Fin n, w j ≠ 0) (z : Fin n → ℝ) :
    (weightedRootDerivPoly w z).natDegree = n - 1 ∧
      (weightedRootDerivPoly w z).leadingCoeff = ∑ j : Fin n, w j := by
  have hc : (weightedRootDerivPoly w z).coeff (n - 1) ≠ 0 := by
    rwa [coeff_natDegree_weightedRootDerivPoly w z]
  have hdeg : (weightedRootDerivPoly w z).natDegree = n - 1 :=
    le_antisymm (natDegree_weightedRootDerivPoly_le w z) (le_natDegree_of_ne_zero hc)
  refine ⟨hdeg, ?_⟩
  rw [leadingCoeff, hdeg, coeff_natDegree_weightedRootDerivPoly w z]

end SimplicesAndWeightedPolys

/-! ### Sorted real roots and empirical root measures -/

section SortedRootsAndEmpirical

/-- Nondecreasing root tuple of a real polynomial `p` whose root multiset has cardinality `m`. -/
def sortedRootsAsc (p : ℝ[X]) (m : ℕ) (h : p.roots.card = m) : OrderedTuple m :=
  ⟨fun i : Fin m ↦
      (p.roots.sort (· ≤ ·))[i.val]'(by simp [Multiset.length_sort, h]),
    fun i j hij ↦ by
      have hp := Multiset.pairwise_sort p.roots (· ≤ ·)
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · exact List.pairwise_iff_getElem.mp hp i.val j.val
          (by simp [Multiset.length_sort, h])
          (by simp [Multiset.length_sort, h]) hlt⟩

/-- Definitional unfolding of `sortedRootsAsc` at index `i`. -/
theorem sortedRootsAsc_apply (p : ℝ[X]) (m : ℕ) (h : p.roots.card = m) (i : Fin m) :
    (sortedRootsAsc p m h).1 i =
      (p.roots.sort (· ≤ ·))[i.val]'(by simp [Multiset.length_sort, h]) := (rfl)

/-- Converting the sorted root tuple back to a `Multiset` recovers `p.roots`. -/
theorem coe_ofFn_sortedRootsAsc (p : ℝ[X]) (m : ℕ) (h : p.roots.card = m) :
    (List.ofFn (sortedRootsAsc p m h).1 : Multiset ℝ) = p.roots := by
  have hlist : List.ofFn (sortedRootsAsc p m h).1 = p.roots.sort (· ≤ ·) := by
    refine List.ext_getElem (by simp [Multiset.length_sort, h]) fun k hk1 hk2 ↦ ?_
    simp [sortedRootsAsc_apply]
  rw [hlist, Multiset.sort_eq]

/-- Membership in `p.roots` is equivalent to membership in the range of `sortedRootsAsc`. -/
theorem mem_roots_iff_mem_range_sortedRootsAsc (p : ℝ[X]) (m : ℕ) (h : p.roots.card = m) (r : ℝ) :
    r ∈ p.roots ↔ r ∈ Set.range (sortedRootsAsc p m h).1 := by
  rw [← coe_ofFn_sortedRootsAsc p m h, Multiset.mem_coe, List.mem_ofFn]
  rfl

/-- Factored form of a splitting real polynomial over `sortedRootsAsc`. -/
theorem eq_prod_sortedRootsAsc_of_splits {p : ℝ[X]} (hp : p.Splits) (m : ℕ)
    (h : p.roots.card = m) :
    p = C p.leadingCoeff * ∏ i : Fin m, (X - C ((sortedRootsAsc p m h).1 i)) := by
  conv_lhs => rw [hp.eq_prod_roots]
  congr 1
  rw [← coe_ofFn_sortedRootsAsc p m h, Multiset.map_coe, Multiset.prod_coe, List.map_ofFn,
    List.prod_ofFn]
  rfl

/-- Uniqueness of the nondecreasing root tuple of a factored polynomial. -/
theorem sortedRootsAsc_unique {p : ℝ[X]} {m : ℕ} (h : p.roots.card = m)
    {c : ℝ} (hc : c ≠ 0) (μ : OrderedTuple m)
    (heq : p = C c * ∏ i : Fin m, (X - C (μ.1 i))) :
    sortedRootsAsc p m h = μ := by
  have hroots : p.roots = (List.ofFn μ.1 : Multiset ℝ) := by
    have hprod_ne : (∏ i : Fin m, (X - C (μ.1 i))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ X_sub_C_ne_zero (μ.1 i)
    rw [heq, roots_C_mul _ hc, roots_prod _ _ hprod_ne]
    simp [roots_X_sub_C]
  have hperm : (List.ofFn (sortedRootsAsc p m h).1).Perm (List.ofFn μ.1) := by
    rw [← Multiset.coe_eq_coe, coe_ofFn_sortedRootsAsc, hroots]
  have hlist : List.ofFn (sortedRootsAsc p m h).1 = List.ofFn μ.1 :=
    hperm.eq_of_sortedLE (sortedRootsAsc p m h).2.sortedLE_ofFn μ.2.sortedLE_ofFn
  exact Subtype.ext (List.ofFn_injective hlist)

/-- Scaling a polynomial by a nonzero real constant does not change `sortedRootsAsc`. -/
theorem sortedRootsAsc_C_mul {p : ℝ[X]} {c : ℝ} (hc : c ≠ 0) (m : ℕ)
    (h : p.roots.card = m) (h' : (C c * p).roots.card = m) :
    sortedRootsAsc (C c * p) m h' = sortedRootsAsc p m h := by
  apply Subtype.ext
  funext i
  simp [sortedRootsAsc_apply, roots_C_mul p hc]

/-- Translating `p` by `X + C a` subtracts `a` from every entry of `sortedRootsAsc`. -/
theorem sortedRootsAsc_comp_X_add_C {p : ℝ[X]} (hp : p.Splits) (a : ℝ) (m : ℕ)
    (h : p.roots.card = m) (h' : (p.comp (X + C a)).roots.card = m) :
    (sortedRootsAsc (p.comp (X + C a)) m h').1 = fun i ↦ (sortedRootsAsc p m h).1 i - a := by
  rcases eq_or_ne p 0 with rfl | hne
  · have hm0 : m = 0 := by simpa using h.symm
    subst hm0
    funext i
    exact Fin.elim0 i
  · have hlc : (p.comp (X + C a)).leadingCoeff = p.leadingCoeff := by
      rw [leadingCoeff_comp (by simp), leadingCoeff_X_add_C, one_pow, mul_one]
    have hfac : p.comp (X + C a) =
        C p.leadingCoeff * ∏ i : Fin m, (X - C ((sortedRootsAsc p m h).1 i - a)) := by
      conv_lhs => rw [eq_prod_sortedRootsAsc_of_splits hp m h]
      rw [mul_comp, C_comp, prod_comp]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [sub_comp, X_comp, C_comp, map_sub]
      ring
    have hmono : Monotone (fun i : Fin m ↦ (sortedRootsAsc p m h).1 i - a) :=
      fun i j hij ↦ sub_le_sub_right ((sortedRootsAsc p m h).2 hij) a
    exact congrArg Subtype.val
      (sortedRootsAsc_unique h' (leadingCoeff_ne_zero.mpr hne) ⟨_, hmono⟩ hfac)

/-- Bridge between `sortedRootsAsc` and `TauCeti.orderStatistic`. -/
theorem sortedRootsAsc_eq_orderStatistic (p : ℝ[X]) (m : ℕ) (h : p.roots.card = m) (i : Fin m) :
    (sortedRootsAsc p m h).1 i = TauCeti.orderStatistic i (sortedRootsAsc p m h).1 := by
  rw [TauCeti.orderStatistic_def]
  exact congrFun (Tuple.unique_monotone (f := (sortedRootsAsc p m h).1)
    (σ := Equiv.refl _) (τ := Tuple.sort _) (sortedRootsAsc p m h).2
    (Tuple.monotone_sort _)) i

/-- Empirical probability measure of the `m` real roots of `p` counted with multiplicity. -/
def realRootEmpiricalMeasure (p : ℝ[X]) (m : ℕ) (hm : 0 < m) (h : p.roots.card = m) :
    ProbabilityMeasure ℝ :=
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  TauCeti.Probability.empiricalMeasureOfFintype (sortedRootsAsc p m h).1

/-- Definitional unfolding of `realRootEmpiricalMeasure`. -/
theorem realRootEmpiricalMeasure_def (p : ℝ[X]) (m : ℕ) (hm : 0 < m) (h : p.roots.card = m) :
    realRootEmpiricalMeasure p m hm h =
      let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      TauCeti.Probability.empiricalMeasureOfFintype (sortedRootsAsc p m h).1 := (rfl)

/-- Underlying measure of `realRootEmpiricalMeasure`. -/
theorem realRootEmpiricalMeasure_toMeasure (p : ℝ[X]) (m : ℕ) (hm : 0 < m)
    (h : p.roots.card = m) :
    (realRootEmpiricalMeasure p m hm h : Measure ℝ) =
      ∑ i : Fin m, (m : ℝ≥0∞)⁻¹ • Measure.dirac ((sortedRootsAsc p m h).1 i) := by
  rw [realRootEmpiricalMeasure_def]
  simp [TauCeti.Probability.empiricalMeasureOfFintype_toMeasure]

/-- Tuple of the `m` complex roots of `p : ℂ[X]` counted with multiplicity. -/
def complexRootsTuple (p : ℂ[X]) (m : ℕ) (h : p.natDegree = m) : Fin m → ℂ :=
  fun i : Fin m ↦
    p.roots.toList[i.val]'(by
      rw [Multiset.length_toList, ← (IsAlgClosed.splits p).natDegree_eq_card_roots, h]
      exact i.isLt)

/-- The multiset of entries of `complexRootsTuple p m h` equals `p.roots`. -/
theorem map_univ_complexRootsTuple (p : ℂ[X]) (m : ℕ) (h : p.natDegree = m) :
    (Finset.univ : Finset (Fin m)).val.map (complexRootsTuple p m h) = p.roots := by
  have hlen : p.roots.toList.length = m := by
    rw [Multiset.length_toList, ← (IsAlgClosed.splits p).natDegree_eq_card_roots, h]
  have hlist : List.ofFn (complexRootsTuple p m h) = p.roots.toList := by
    refine List.ext_getElem (by simp [hlen]) fun k hk1 hk2 ↦ ?_
    simp [complexRootsTuple]
  rw [← Multiset.coe_toList p.roots, ← hlist]
  simp

/-- Empirical probability measure of the `m` complex roots of `p : ℂ[X]` counted with
multiplicity. -/
def complexRootEmpiricalMeasure (p : ℂ[X]) (m : ℕ) (hm : 0 < m) (h : p.natDegree = m) :
    ProbabilityMeasure ℂ :=
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  TauCeti.Probability.empiricalMeasureOfFintype (complexRootsTuple p m h)

/-- Definitional unfolding of `complexRootEmpiricalMeasure`. -/
theorem complexRootEmpiricalMeasure_def (p : ℂ[X]) (m : ℕ) (hm : 0 < m) (h : p.natDegree = m) :
    complexRootEmpiricalMeasure p m hm h =
      let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      TauCeti.Probability.empiricalMeasureOfFintype (complexRootsTuple p m h) := (rfl)

/-- Any finite family `f : κ → ℂ` whose image multiset equals `p.roots` induces the same
empirical measure as `complexRootEmpiricalMeasure p m hm h`. -/
theorem complexRootEmpiricalMeasure_eq_empiricalMeasureOfFintype {κ : Type*} [Fintype κ]
    [Nonempty κ] (p : ℂ[X]) (m : ℕ) (hm : 0 < m) (h : p.natDegree = m) (f : κ → ℂ)
    (hf : (Finset.univ : Finset κ).val.map f = p.roots) :
    complexRootEmpiricalMeasure p m hm h = TauCeti.Probability.empiricalMeasureOfFintype f := by
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [complexRootEmpiricalMeasure_def]
  exact TauCeti.Probability.empiricalMeasureOfFintype_eq_of_map_univ_val_eq
    ((map_univ_complexRootsTuple p m h).trans hf.symm)

/-- Scaling `p : ℂ[X]` by a nonzero constant preserves `complexRootEmpiricalMeasure`. -/
theorem complexRootEmpiricalMeasure_C_mul (p : ℂ[X]) {c : ℂ} (hc : c ≠ 0) (m : ℕ) (hm : 0 < m)
    (h : p.natDegree = m) (h' : (C c * p).natDegree = m) :
    complexRootEmpiricalMeasure (C c * p) m hm h' = complexRootEmpiricalMeasure p m hm h := by
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  apply complexRootEmpiricalMeasure_eq_empiricalMeasureOfFintype
  rw [map_univ_complexRootsTuple, roots_C_mul p hc]

end SortedRootsAndEmpirical

/-! ### Rotationally invariant polynomials $P_{n,m}$ -/

section RadialPolynomials

/-- The rotationally invariant complex polynomial
$P_{n,m}(z) = \prod_{j=1}^n (z^m - r_j^m) \in \mathbb{C}[X]$. -/
def radialPoly (n m : ℕ) (r : Fin n → ℝ) : ℂ[X] :=
  ∏ j : Fin n, (X ^ m - C ((r j : ℂ) ^ m))

/-- The real polynomial $\prod_{j=1}^n (X^m - r_j^m) \in \mathbb{R}[X]$. -/
def radialPolyReal (n m : ℕ) (r : Fin n → ℝ) : ℝ[X] :=
  ∏ j : Fin n, (X ^ m - C (r j ^ m))

/-- Definitional unfolding of `radialPoly`. -/
theorem radialPoly_def (n m : ℕ) (r : Fin n → ℝ) :
    radialPoly n m r = ∏ j : Fin n, (X ^ m - C ((r j : ℂ) ^ m)) := (rfl)

/-- Definitional unfolding of `radialPolyReal`. -/
theorem radialPolyReal_def (n m : ℕ) (r : Fin n → ℝ) :
    radialPolyReal n m r = ∏ j : Fin n, (X ^ m - C (r j ^ m)) := (rfl)

/-- Mapping coefficients from `ℝ` to `ℂ` sends `radialPolyReal` to `radialPoly`. -/
@[simp]
theorem map_radialPolyReal (n m : ℕ) (r : Fin n → ℝ) :
    (radialPolyReal n m r).map (algebraMap ℝ ℂ) = radialPoly n m r := by
  rw [radialPolyReal_def, radialPoly_def, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp

/-- `radialPoly n m r` is monic when `0 < m`. -/
theorem monic_radialPoly (n : ℕ) {m : ℕ} (hm : 0 < m) (r : Fin n → ℝ) :
    (radialPoly n m r).Monic :=
  monic_prod_of_monic _ _ fun _ _ ↦ monic_X_pow_sub_C _ hm.ne'

/-- `radialPolyReal n m r` is monic when `0 < m`. -/
theorem monic_radialPolyReal (n : ℕ) {m : ℕ} (hm : 0 < m) (r : Fin n → ℝ) :
    (radialPolyReal n m r).Monic :=
  monic_prod_of_monic _ _ fun _ _ ↦ monic_X_pow_sub_C _ hm.ne'

/-- Degree of `radialPoly n m r` is `n * m` when `0 < m`. -/
@[simp]
theorem natDegree_radialPoly (n : ℕ) {m : ℕ} (hm : 0 < m) (r : Fin n → ℝ) :
    (radialPoly n m r).natDegree = n * m := by
  rw [radialPoly_def, natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_pow_sub_C _ hm.ne']
  simp only [natDegree_X_pow_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]

/-- Degree of `radialPolyReal n m r` is `n * m` when `0 < m`. -/
@[simp]
theorem natDegree_radialPolyReal (n : ℕ) {m : ℕ} (hm : 0 < m) (r : Fin n → ℝ) :
    (radialPolyReal n m r).natDegree = n * m := by
  rw [radialPolyReal_def, natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_pow_sub_C _ hm.ne']
  simp only [natDegree_X_pow_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]

private lemma X_pow_sub_C_pow_eq_prod_roots_of_unity {m : ℕ} (hm : 0 < m) (a : ℂ) :
    (X ^ m - C (a ^ m) : ℂ[X]) =
      ∏ k : Fin m, (X - C (a * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ)))) := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))
  have hζ : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m hm.ne'
  have hfac : X ^ m - C (a ^ m) = ∏ k : Fin m, (X - C (a * ζ ^ k.val)) := by
    rcases eq_or_ne a 0 with rfl | ha
    · simp [hm.ne']
    · have hmonic_lhs : (X ^ m - C (a ^ m)).Monic := monic_X_pow_sub_C _ hm.ne'
      have hcard_lhs : (X ^ m - C (a ^ m)).roots.card = m := by
        rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_X_pow_sub_C]
      have hinj : Function.Injective (fun k : Fin m ↦ a * ζ ^ k.val) := by
        intro k₁ k₂ hk
        have hpow : ζ ^ k₁.val = ζ ^ k₂.val := mul_left_cancel₀ ha hk
        exact Fin.ext (hζ.injOn_pow (Finset.mem_range.mpr k₁.isLt)
          (Finset.mem_range.mpr k₂.isLt) hpow)
      have hle : (Finset.univ : Finset (Fin m)).val.map (fun k : Fin m ↦ a * ζ ^ k.val) ≤
          (X ^ m - C (a ^ m)).roots := by
        rw [Multiset.le_iff_count]
        intro z
        by_cases hz : ∃ k : Fin m, a * ζ ^ k.val = z
        · rcases hz with ⟨k, rfl⟩
          have hcnt1 : ((Finset.univ : Finset (Fin m)).val.map
              (fun j : Fin m ↦ a * ζ ^ j.val)).count (a * ζ ^ k.val) = 1 := by
            rw [Multiset.count_map_eq_count' _ _ hinj]
            simp
          rw [hcnt1, Nat.succ_le_iff, count_roots, rootMultiplicity_pos hmonic_lhs.ne_zero]
          simp only [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C]
          rw [mul_pow, ← pow_mul, mul_comm k.val m, pow_mul, hζ.pow_eq_one, one_pow, mul_one,
            sub_self]
        · have hcnt0 : ((Finset.univ : Finset (Fin m)).val.map
              (fun j : Fin m ↦ a * ζ ^ j.val)).count z = 0 := by
            rw [Multiset.count_eq_zero]
            simpa using hz
          rw [hcnt0]
          exact Nat.zero_le _
      have heq_roots : (X ^ m - C (a ^ m)).roots =
          (Finset.univ : Finset (Fin m)).val.map (fun k : Fin m ↦ a * ζ ^ k.val) :=
        (Multiset.eq_of_le_of_card_le hle (by rw [hcard_lhs]; simp)).symm
      have hprod_roots : (∏ k : Fin m, (X - C (a * ζ ^ k.val))) =
          ((X ^ m - C (a ^ m)).roots.map (fun z ↦ X - C z)).prod := by
        rw [heq_roots, Multiset.map_map]
        simp [Finset.prod_eq_multiset_prod]
      rw [hprod_roots]
      exact (prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic_lhs
        (by rw [natDegree_X_pow_sub_C, hcard_lhs])).symm
  rw [hfac]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  congr 2
  rw [← Complex.exp_nat_mul]
  congr 2
  ring

/-- Factorization of $P_{n,m}$ into linear factors over the $m$-th roots of unity:
$P_{n,m}(z) = \prod_{j=1}^n \prod_{k=0}^{m-1} (z - r_j e^{2\pi i k / m})$. -/
theorem radialPoly_eq_prod_roots_of_unity (n : ℕ) {m : ℕ} (hm : 0 < m) (r : Fin n → ℝ) :
    radialPoly n m r =
      ∏ j : Fin n, ∏ k : Fin m,
        (X - C ((r j : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ)))) := by
  rw [radialPoly_def]
  exact Finset.prod_congr rfl fun j _ ↦ X_pow_sub_C_pow_eq_prod_roots_of_unity hm (r j : ℂ)

/-- The multiset of complex roots of `radialPoly n m r` consists of
$r_j e^{2\pi i k / m}$ for $(j, k) \in \mathrm{Fin}\,n \times \mathrm{Fin}\,m$. -/
theorem roots_radialPoly (n : ℕ) {m : ℕ} (hm : 0 < m) (r : Fin n → ℝ) :
    (radialPoly n m r).roots =
      (Finset.univ : Finset (Fin n × Fin m)).val.map (fun p ↦
        (r p.1 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (p.2 : ℂ) / (m : ℂ))) := by
  have hprod_ne : (∏ j : Fin n, ∏ k : Fin m,
      (X - C ((r j : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ))))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦
      Finset.prod_ne_zero_iff.mpr fun _ _ ↦ X_sub_C_ne_zero _
  rw [radialPoly_eq_prod_roots_of_unity n hm r, roots_prod _ _ hprod_ne]
  have hinner : ∀ j : Fin n,
      (∏ k : Fin m,
        (X - C ((r j : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ))))).roots =
      (Finset.univ : Finset (Fin m)).val.map (fun k : Fin m ↦
        (r j : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ))) := by
    intro j
    rw [roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ X_sub_C_ne_zero _)]
    simp only [roots_X_sub_C, Multiset.bind_singleton]
  simp_rw [hinner]
  rw [← Finset.univ_product_univ, Finset.product_val]
  change (Finset.univ.val.bind fun a ↦ _) =
    Multiset.map _ (Multiset.product Finset.univ.val Finset.univ.val)
  rw [Multiset.product, Multiset.map_bind]
  simp
  rfl

end RadialPolynomials

/-! ### Polar product measures, finite quantiles, and limiting laws -/

section PolarAndQuantiles

/-- Polar-coordinate map $(r, \theta) \mapsto r e^{i\theta}$ from $\mathbb{R} \times \mathbb{R}$
to $\mathbb{C}$. -/
def polarCoords (p : ℝ × ℝ) : ℂ :=
  (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)

/-- Definitional unfolding of `polarCoords`. -/
theorem polarCoords_def (p : ℝ × ℝ) :
    polarCoords p = (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) := (rfl)

/-- `polarCoords` is continuous on `ℝ × ℝ`. -/
@[fun_prop]
theorem continuous_polarCoords : Continuous polarCoords := by
  unfold polarCoords
  fun_prop

/-- The complex modulus of `polarCoords (r, θ)` equals `|r|`. -/
@[simp]
theorem norm_polarCoords (p : ℝ × ℝ) : ‖polarCoords p‖ = |p.1| := by
  rw [polarCoords_def, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hexp : ‖Complex.exp ((p.2 : ℂ) * Complex.I)‖ = 1 := by
    simp [mul_comm]
  rw [hexp, mul_one]

/-- The uniform probability measure on `(0, 2π]` representing the angular distribution. -/
def unifAngle : ProbabilityMeasure ℝ :=
  ⟨TauCeti.Probability.uniformMeasure 0 (2 * Real.pi),
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure Real.two_pi_pos⟩

/-- Definitional unfolding of `unifAngle`. -/
theorem unifAngle_def :
    unifAngle = ⟨TauCeti.Probability.uniformMeasure 0 (2 * Real.pi),
      TauCeti.Probability.isProbabilityMeasure_uniformMeasure Real.two_pi_pos⟩ := (rfl)

/-- Polar-coordinate product probability measure $\mu = \nu \otimes \mathrm{unif}$ on
$\mathbb{C}$. -/
def polarProductMeasure (ν : ProbabilityMeasure ℝ) : ProbabilityMeasure ℂ :=
  (ν.prod unifAngle).map polarCoords

/-- Definitional unfolding of `polarProductMeasure`. -/
theorem polarProductMeasure_def (ν : ProbabilityMeasure ℝ) :
    polarProductMeasure ν = (ν.prod unifAngle).map polarCoords := (rfl)

/-- For any probability measure $\nu$ supported on $[0, \infty)$ and any $s > 0$, the polar
product measure $\mu = \nu \otimes \mathrm{unif}$ gives mass $\nu([0, s))$ to the open disc
$\mathbb{D}_s = \{z \in \mathbb{C} : \|z\| < s\}$. -/
theorem polarProductMeasure_ball_eq (ν : ProbabilityMeasure ℝ)
    (hsupp : (ν : Measure ℝ) (Set.Iio 0) = 0) {s : ℝ} (hs : 0 < s) :
    (polarProductMeasure ν : Measure ℂ) (Metric.ball 0 s) = (ν : Measure ℝ) (Set.Ico 0 s) := by
  rw [polarProductMeasure_def, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod,
    Measure.map_apply continuous_polarCoords.measurable measurableSet_ball]
  have hpre : polarCoords ⁻¹' Metric.ball 0 s = Set.Ioo (-s) s ×ˢ Set.univ := by
    ext p
    simp [Metric.mem_ball, dist_zero_right, abs_lt]
  rw [hpre, Measure.prod_prod, measure_univ, mul_one]
  have hsplit : Set.Ioo (-s) s = (Set.Ioo (-s) s ∩ Set.Iio 0) ∪ Set.Ico 0 s := by
    ext r
    simp only [Set.mem_Ioo, Set.mem_union, Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ico]
    constructor
    · rintro ⟨h1, h2⟩
      rcases lt_or_ge r 0 with hr | hr
      · exact Or.inl ⟨⟨h1, hr.trans hs⟩, hr⟩
      · exact Or.inr ⟨hr, h2⟩
    · rintro (⟨⟨h1, _⟩, hr⟩ | ⟨hr, h2⟩)
      · exact ⟨h1, hr.trans hs⟩
      · exact ⟨(neg_lt_zero.mpr hs).trans_le hr, h2⟩
  have hdisj : Disjoint (Set.Ioo (-s) s ∩ Set.Iio 0) (Set.Ico 0 s) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1.2
  rw [hsplit, measure_union hdisj measurableSet_Ico,
    measure_mono_null Set.inter_subset_right hsupp, zero_add]

/-- Quantile function $q_\nu(\alpha) = \inf \{y \ge 0 : \nu([0, y]) \ge \alpha\}$ of a finite
measure $\nu$ on $\mathbb{R}_+$. -/
def finiteQuantile (ν : Measure ℝ) (α : ℝ) : ℝ :=
  sInf {y : ℝ | 0 ≤ y ∧ α ≤ ν.real (Set.Iic y)}

/-- Definitional unfolding of `finiteQuantile`. -/
theorem finiteQuantile_def (ν : Measure ℝ) (α : ℝ) :
    finiteQuantile ν α = sInf {y : ℝ | 0 ≤ y ∧ α ≤ ν.real (Set.Iic y)} := (rfl)

/-- At nonpositive levels `α ≤ 0`, `finiteQuantile ν α` equals `0`. -/
@[simp]
theorem finiteQuantile_of_nonpos (ν : Measure ℝ) {α : ℝ} (hα : α ≤ 0) :
    finiteQuantile ν α = 0 := by
  have hset : {y : ℝ | 0 ≤ y ∧ α ≤ ν.real (Set.Iic y)} = Set.Ici 0 := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_Ici, and_iff_left_iff_imp]
    intro _
    exact hα.trans measureReal_nonneg
  rw [finiteQuantile_def, hset, csInf_Ici]

/-- `finiteQuantile ν α` is always nonnegative. -/
theorem finiteQuantile_nonneg (ν : Measure ℝ) (α : ℝ) :
    0 ≤ finiteQuantile ν α := by
  rw [finiteQuantile_def]
  exact Real.sInf_nonneg fun _ hy ↦ hy.1

/-- For any probability measure $\nu$ with $\nu((-\infty, 0)) = 0$, `finiteQuantile ν α` coincides
with `MeasureTheory.Measure.quantile ν α` for all `α : ℝ`. -/
theorem finiteQuantile_eq_quantile (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hsupp : ν (Set.Iio 0) = 0) (α : ℝ) :
    finiteQuantile ν α = ν.quantile α := by
  rcases le_or_gt α 0 with hα | hα
  · rw [finiteQuantile_of_nonpos ν hα, Measure.quantile_of_nonpos ν hα]
  · rw [finiteQuantile_def, Measure.quantile_def]
    congr 1
    ext y
    simp only [Set.mem_ofPred_eq, ProbabilityTheory.cdf_eq_real]
    refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
    by_contra! hy
    have hsub : Set.Iic y ⊆ Set.Iio 0 := fun z hz ↦ (hz : z ≤ y).trans_lt hy
    have h0 : ν.real (Set.Iic y) = 0 := by
      rw [measureReal_def, measure_mono_null hsub hsupp, ENNReal.toReal_zero]
    linarith

/-- Positive scalar multiplication of the measure divides the quantile level:
`finiteQuantile (ENNReal.ofReal c • ν) α = finiteQuantile ν (α / c)` for `0 < c`. -/
theorem finiteQuantile_smul (ν : Measure ℝ) {c : ℝ} (hc : 0 < c) (α : ℝ) :
    finiteQuantile (ENNReal.ofReal c • ν) α = finiteQuantile ν (α / c) := by
  rw [finiteQuantile_def, finiteQuantile_def]
  congr 1
  ext y
  simp only [Set.mem_ofPred_eq, Measure.real_def, smul_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le, div_le_iff₀ hc, mul_comm c]

/-- The uniform probability measure on `(t, 1]` for `t < 1`. -/
def unifInterval {t : ℝ} (ht1 : t < 1) : ProbabilityMeasure ℝ :=
  ⟨TauCeti.Probability.uniformMeasure t 1,
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure ht1⟩

/-- Definitional unfolding of `unifInterval`. -/
theorem unifInterval_def {t : ℝ} (ht1 : t < 1) :
    unifInterval ht1 = ⟨TauCeti.Probability.uniformMeasure t 1,
      TauCeti.Probability.isProbabilityMeasure_uniformMeasure ht1⟩ := (rfl)

/-- Measurability of the radial quantile transport map $v \mapsto (1 - t / v) q_{\nu_0}(v)$. -/
@[fun_prop]
theorem measurable_limitingRadialMap (ν₀ : ProbabilityMeasure ℝ) (t : ℝ) :
    Measurable (fun x : ℝ ↦ (1 - t / x) * (ν₀ : Measure ℝ).quantile x) :=
  (measurable_const.sub (measurable_const.div measurable_id)).mul
    (Measure.measurable_quantile (ν₀ : Measure ℝ))

/-- The limiting radial distribution $\nu_t$ defined as the law of
$(1 - t / V_t) q_{\nu_0}(V_t)$ where $V_t \sim \mathrm{Unif}([t, 1])$, for $0 \le t < 1$. -/
def limitingRadialLaw (ν₀ : ProbabilityMeasure ℝ) {t : ℝ} (ht1 : t < 1) :
    ProbabilityMeasure ℝ :=
  (unifInterval ht1).map (fun x ↦ (1 - t / x) * (ν₀ : Measure ℝ).quantile x)

/-- Definitional unfolding of `limitingRadialLaw`. -/
theorem limitingRadialLaw_def (ν₀ : ProbabilityMeasure ℝ) {t : ℝ} (ht1 : t < 1) :
    limitingRadialLaw ν₀ ht1 =
      (unifInterval ht1).map (fun x ↦ (1 - t / x) * (ν₀ : Measure ℝ).quantile x) := (rfl)

/-- The limiting rotationally invariant distribution $\mu_t = \nu_t \otimes \mathrm{unif}$ on
$\mathbb{C}$ for $0 \le t < 1$. -/
def limitingPolarLaw (ν₀ : ProbabilityMeasure ℝ) {t : ℝ} (ht1 : t < 1) :
    ProbabilityMeasure ℂ :=
  polarProductMeasure (limitingRadialLaw ν₀ ht1)

/-- Definitional unfolding of `limitingPolarLaw`. -/
theorem limitingPolarLaw_def (ν₀ : ProbabilityMeasure ℝ) {t : ℝ} (ht1 : t < 1) :
    limitingPolarLaw ν₀ ht1 = polarProductMeasure (limitingRadialLaw ν₀ ht1) := (rfl)

end PolarAndQuantiles

end Papers.arxiv_2506_06263
