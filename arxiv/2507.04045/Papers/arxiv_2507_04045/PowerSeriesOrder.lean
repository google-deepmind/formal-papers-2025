module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adya Musson-Leymarie, "Computing in
   complete local equicharacteristic Noetherian rings via topological rewriting on commutative
   formal power series", arXiv:2507.04045v1, https://arxiv.org/abs/2507.04045, DOI:
   https://doi.org/10.1007/s11786-025-00618-0. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Groebner.InitialIdealDim
public import Mathlib.Data.Finsupp.MonomialOrder.DegLex
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.MvPowerSeries.Order
public import Mathlib.RingTheory.MvPowerSeries.PiTopology
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
public import Mathlib.Topology.MetricSpace.Defs

import PaperLib.RingTheory.RegularLocalRing.PowerSeries
import Mathlib.Data.Set.Finite.Basic
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Monomial Orders, Leading Terms, Standard Bases, and the Formal Power Series Metric

This module formalizes Section 1.2 of Adya Musson-Leymarie, *Computing in complete local
equicharacteristic Noetherian rings via topological rewriting on commutative formal power series*
(arXiv:2507.04045v1), covering:

1. Degree-compatible admissible monomial orders (`MonomialOrder.IsDegreeCompatible`) on `σ →₀ ℕ`,
   including `MonomialOrder.isDegreeCompatible_degLex` and finiteness of initial segments;
2. Support (`fpsSupport`), leading monomials (`leadingMonomial`), and leading coefficients
   (`leadingCoeff`) of multivariate formal power series `MvPowerSeries σ K`;
3. Standard bases (`IsStandardBasis`) of ideals in `MvPowerSeries σ K`;
4. The ultrametric `fpsDist` ($\delta$-metric) and `fpsMetricSpace` (defined as an explicit `def`,
   not a global instance) on `MvPowerSeries σ K`, its completeness, its equivalence with both the
   discrete coefficientwise `Pi`-topology and the maximal-ideal adic topology, and the identity
   relating `fpsDist` to the degree of the leading monomial for degree-compatible orders.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2507_04045

open scoped MonomialOrder Topology

public section

/-! ### Degree-compatible admissible monomial orders -/

private lemma finite_degree_le (σ : Type*) [Finite σ] (D : ℕ) :
    {d : σ →₀ ℕ | d.degree ≤ D}.Finite :=
  Finsupp.finite_of_degree_le D

/-- Under a degree-compatible monomial order on finitely many variables, `{d | d ≼[m] M}` is
finite. -/
theorem finite_le_of_isDegreeCompatible {σ : Type*} [Finite σ] {m : MonomialOrder σ}
    (hm : MonomialOrder.IsDegreeCompatible m) (M : σ →₀ ℕ) :
    {d : σ →₀ ℕ | d ≼[m] M}.Finite :=
  (finite_degree_le σ M.degree).subset fun _ hd ↦ hm.degree_le_of_le hd

/-- Under a degree-compatible monomial order on finitely many variables, `{d | d ≺[m] M}` is
finite. -/
theorem finite_lt_of_isDegreeCompatible {σ : Type*} [Finite σ] {m : MonomialOrder σ}
    (hm : MonomialOrder.IsDegreeCompatible m) (M : σ →₀ ℕ) :
    {d : σ →₀ ℕ | d ≺[m] M}.Finite :=
  (finite_le_of_isDegreeCompatible hm M).subset fun _ hd ↦ le_of_lt hd

/-- Any strictly increasing sequence of monomials under a degree-compatible monomial order on
finitely many variables eventually has total degree exceeding any bound `D`. -/
theorem exists_degree_gt_of_strictMono_of_isDegreeCompatible {σ : Type*} [Finite σ]
    {m : MonomialOrder σ} (hm : MonomialOrder.IsDegreeCompatible m) {u : ℕ → σ →₀ ℕ}
    (hu : StrictMono (fun k ↦ m.toSyn (u k))) (D : ℕ) :
    ∃ K, ∀ k ≥ K, D < (u k).degree := by
  have hu_inj : Function.Injective u := fun i j hij ↦
    hu.injective (by simp [hij])
  have hfin : (u ⁻¹' {d : σ →₀ ℕ | d.degree ≤ D}).Finite :=
    (finite_degree_le σ D).preimage hu_inj.injOn
  have hne : ∃ K : ℕ, K ∉ u ⁻¹' {d : σ →₀ ℕ | d.degree ≤ D} := by
    by_contra hall
    push Not at hall
    have hinf : (Set.univ : Set ℕ).Infinite := Set.infinite_univ
    exact hinf (hfin.subset fun k _ ↦ hall k)
  rcases hne with ⟨K, hK⟩
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_le] at hK
  refine ⟨K, fun k hk ↦ ?_⟩
  exact lt_of_lt_of_le hK (hm.degree_le_of_le (hu.monotone hk))

/-! ### Support, leading monomial, and leading coefficient -/

/-- The support of a formal power series, i.e., the set of exponent vectors with nonzero
coefficient. -/
def fpsSupport {σ K : Type*} [Semiring K] (f : MvPowerSeries σ K) : Set (σ →₀ ℕ) :=
  {d | MvPowerSeries.coeff d f ≠ 0}

/-- Definitional characterization of `fpsSupport`. -/
theorem fpsSupport_def {σ K : Type*} [Semiring K] (f : MvPowerSeries σ K) :
    fpsSupport f = {d | MvPowerSeries.coeff d f ≠ 0} := by
  rfl

/-- Membership in `fpsSupport f` is equivalent to having a nonzero coefficient. -/
@[simp]
theorem mem_fpsSupport_iff {σ K : Type*} [Semiring K] {f : MvPowerSeries σ K} {d : σ →₀ ℕ} :
    d ∈ fpsSupport f ↔ MvPowerSeries.coeff d f ≠ 0 := by
  rfl

/-- The support of a formal power series is nonempty if and only if the series is nonzero. -/
theorem fpsSupport_nonempty_iff {σ K : Type*} [Semiring K] {f : MvPowerSeries σ K} :
    (fpsSupport f).Nonempty ↔ f ≠ 0 := by
  rw [MvPowerSeries.ne_zero_iff_exists_coeff_ne_zero]
  rfl

/-- The leading monomial of a formal power series `f` with respect to an admissible monomial order
`m` is the minimum of its support under `m` (and `0` when `f = 0`). -/
noncomputable def leadingMonomial {σ K : Type*} [Semiring K] (m : MonomialOrder σ)
    (f : MvPowerSeries σ K) : σ →₀ ℕ := by
  classical
  exact if h : f ≠ 0 then
    m.toSyn.symm (WellFounded.min wellFounded_lt (m.toSyn '' fpsSupport f)
      ((fpsSupport_nonempty_iff.mpr h).image m.toSyn))
  else 0

/-- The leading coefficient of a formal power series `f` with respect to `m` is the coefficient of
its leading monomial. -/
noncomputable def leadingCoeff {σ K : Type*} [Semiring K] (m : MonomialOrder σ)
    (f : MvPowerSeries σ K) : K :=
  MvPowerSeries.coeff (leadingMonomial m f) f

/-- Definitional formula for `leadingCoeff`. -/
theorem leadingCoeff_def {σ K : Type*} [Semiring K] (m : MonomialOrder σ)
    (f : MvPowerSeries σ K) :
    leadingCoeff m f = MvPowerSeries.coeff (leadingMonomial m f) f := by
  rfl

/-- The leading monomial of `0` is `0`. -/
@[simp]
theorem leadingMonomial_zero {σ K : Type*} [Semiring K] (m : MonomialOrder σ) :
    leadingMonomial m (0 : MvPowerSeries σ K) = 0 := by
  classical
  simp [leadingMonomial]

/-- The leading coefficient of `0` is `0`. -/
@[simp]
theorem leadingCoeff_zero {σ K : Type*} [Semiring K] (m : MonomialOrder σ) :
    leadingCoeff m (0 : MvPowerSeries σ K) = 0 := by
  simp [leadingCoeff]

/-- The leading monomial of a nonzero formal power series lies in its support. -/
theorem leadingMonomial_mem_fpsSupport {σ K : Type*} [Semiring K] {m : MonomialOrder σ}
    {f : MvPowerSeries σ K} (hf : f ≠ 0) :
    leadingMonomial m f ∈ fpsSupport f := by
  classical
  have hdef : leadingMonomial m f =
      m.toSyn.symm (WellFounded.min wellFounded_lt (m.toSyn '' fpsSupport f)
        ((fpsSupport_nonempty_iff.mpr hf).image m.toSyn)) := by
    simp [leadingMonomial, hf]
  rw [hdef]
  have hmem := WellFounded.min_mem wellFounded_lt (m.toSyn '' fpsSupport f)
    ((fpsSupport_nonempty_iff.mpr hf).image m.toSyn)
  rcases hmem with ⟨d, hd, hdeq⟩
  rw [← hdeq, AddEquiv.symm_apply_apply]
  exact hd

/-- The leading coefficient of `f` is nonzero if and only if `f ≠ 0`. -/
theorem leadingCoeff_ne_zero_iff {σ K : Type*} [Semiring K] {m : MonomialOrder σ}
    {f : MvPowerSeries σ K} : leadingCoeff m f ≠ 0 ↔ f ≠ 0 := by
  constructor
  · intro h h0
    subst h0
    exact h (leadingCoeff_zero m)
  · intro hf
    exact leadingMonomial_mem_fpsSupport hf

/-- The leading monomial of `f` precedes every monomial in the support of `f`. -/
theorem leadingMonomial_le_of_coeff_ne_zero {σ K : Type*} [Semiring K] {m : MonomialOrder σ}
    {f : MvPowerSeries σ K} {d : σ →₀ ℕ} (h : MvPowerSeries.coeff d f ≠ 0) :
    leadingMonomial m f ≼[m] d := by
  classical
  have hf : f ≠ 0 := (MvPowerSeries.ne_zero_iff_exists_coeff_ne_zero f).mpr ⟨d, h⟩
  have hdef : leadingMonomial m f =
      m.toSyn.symm (WellFounded.min wellFounded_lt (m.toSyn '' fpsSupport f)
        ((fpsSupport_nonempty_iff.mpr hf).image m.toSyn)) := by
    simp [leadingMonomial, hf]
  rw [hdef, AddEquiv.apply_symm_apply]
  have hnotlt : ¬ m.toSyn d <
      WellFounded.min wellFounded_lt (m.toSyn '' fpsSupport f)
        ((fpsSupport_nonempty_iff.mpr hf).image m.toSyn) :=
    WellFounded.not_lt_min wellFounded_lt (m.toSyn '' fpsSupport f) ⟨d, h, rfl⟩
  exact not_lt.mp hnotlt

/-- Every monomial strictly preceding the leading monomial of `f` has zero coefficient in `f`. -/
theorem coeff_eq_zero_of_lt_leadingMonomial {σ K : Type*} [Semiring K] {m : MonomialOrder σ}
    {f : MvPowerSeries σ K} {d : σ →₀ ℕ} (h : d ≺[m] leadingMonomial m f) :
    MvPowerSeries.coeff d f = 0 := by
  by_contra hne
  exact not_lt_of_ge (leadingMonomial_le_of_coeff_ne_zero hne) h

/-- If all coefficients of `f` strictly below `M` vanish and `f ≠ 0`, then
`M ≼[m] leadingMonomial m f`. -/
theorem le_leadingMonomial_of_forall_coeff_eq_zero {σ K : Type*} [Semiring K]
    {m : MonomialOrder σ} {f : MvPowerSeries σ K} (hf : f ≠ 0) {M : σ →₀ ℕ}
    (h : ∀ d, d ≺[m] M → MvPowerSeries.coeff d f = 0) :
    M ≼[m] leadingMonomial m f := by
  by_contra hlt
  push Not at hlt
  exact leadingMonomial_mem_fpsSupport hf (h (leadingMonomial m f) hlt)

/-- Characterization of the leading monomial of a nonzero formal power series. -/
theorem leadingMonomial_eq_iff {σ K : Type*} [Semiring K] {m : MonomialOrder σ}
    {f : MvPowerSeries σ K} (hf : f ≠ 0) {M : σ →₀ ℕ} :
    leadingMonomial m f = M ↔
      MvPowerSeries.coeff M f ≠ 0 ∧ ∀ d, d ≺[m] M → MvPowerSeries.coeff d f = 0 := by
  constructor
  · rintro rfl
    exact ⟨leadingMonomial_mem_fpsSupport hf, fun _ hd ↦ coeff_eq_zero_of_lt_leadingMonomial hd⟩
  · rintro ⟨hM, hlt⟩
    apply m.toSyn.injective
    exact le_antisymm (leadingMonomial_le_of_coeff_ne_zero hM)
      (le_leadingMonomial_of_forall_coeff_eq_zero hf hlt)

/-- The leading monomial of a nonzero monomial `a X^d` is `d`. -/
theorem leadingMonomial_monomial {σ K : Type*} [Semiring K] (m : MonomialOrder σ)
    {a : K} (ha : a ≠ 0) (d : σ →₀ ℕ) :
    leadingMonomial m (MvPowerSeries.monomial d a) = d := by
  have hne : MvPowerSeries.monomial d a ≠ 0 := by
    intro h0
    have := congrArg (MvPowerSeries.coeff d) h0
    simp [ha] at this
  rw [leadingMonomial_eq_iff hne]
  refine ⟨by simp [ha], fun e he ↦ ?_⟩
  have hne' : e ≠ d := fun h ↦ by subst h; exact lt_irrefl _ he
  exact MvPowerSeries.coeff_monomial_ne hne' a

/-- The leading coefficient of a nonzero monomial `a X^d` is `a`. -/
theorem leadingCoeff_monomial {σ K : Type*} [Semiring K] (m : MonomialOrder σ)
    {a : K} (ha : a ≠ 0) (d : σ →₀ ℕ) :
    leadingCoeff m (MvPowerSeries.monomial d a) = a := by
  rw [leadingCoeff_def, leadingMonomial_monomial m ha d, MvPowerSeries.coeff_monomial_same]

/-- Negation preserves the leading monomial. -/
@[simp]
theorem leadingMonomial_neg {σ K : Type*} [Ring K] (m : MonomialOrder σ)
    (f : MvPowerSeries σ K) : leadingMonomial m (-f) = leadingMonomial m f := by
  by_cases hf : f = 0
  · subst hf; simp
  · have hnf : -f ≠ 0 := neg_ne_zero.mpr hf
    rw [leadingMonomial_eq_iff hnf]
    refine ⟨?_, fun d hd ↦ ?_⟩
    · rw [map_neg, neg_ne_zero]
      exact leadingMonomial_mem_fpsSupport hf
    · rw [map_neg, coeff_eq_zero_of_lt_leadingMonomial hd, neg_zero]

/-- The leading coefficient of `-f` is `-leadingCoeff m f`. -/
@[simp]
theorem leadingCoeff_neg {σ K : Type*} [Ring K] (m : MonomialOrder σ)
    (f : MvPowerSeries σ K) : leadingCoeff m (-f) = -leadingCoeff m f := by
  rw [leadingCoeff_def, leadingMonomial_neg, map_neg, leadingCoeff_def]

/-- Multiplying by a nonzero scalar preserves the leading monomial over a ring without zero
divisors. -/
theorem leadingMonomial_smul {σ K : Type*} [Semiring K] [NoZeroDivisors K] (m : MonomialOrder σ)
    {c : K} (hc : c ≠ 0) (f : MvPowerSeries σ K) :
    leadingMonomial m (c • f) = leadingMonomial m f := by
  by_cases hf : f = 0
  · subst hf; simp
  · have hcf : c • f ≠ 0 := by
      intro h0
      have := congrArg (MvPowerSeries.coeff (leadingMonomial m f)) h0
      simp only [map_smul, smul_eq_mul, map_zero] at this
      exact mul_ne_zero hc (leadingMonomial_mem_fpsSupport hf) this
    rw [leadingMonomial_eq_iff hcf]
    refine ⟨?_, fun d hd ↦ ?_⟩
    · rw [map_smul, smul_eq_mul]
      exact mul_ne_zero hc (leadingMonomial_mem_fpsSupport hf)
    · rw [map_smul, smul_eq_mul, coeff_eq_zero_of_lt_leadingMonomial hd, mul_zero]

/-- The leading coefficient of `c • f` is `c * leadingCoeff m f` for `c ≠ 0`. -/
theorem leadingCoeff_smul {σ K : Type*} [Semiring K] [NoZeroDivisors K] (m : MonomialOrder σ)
    {c : K} (hc : c ≠ 0) (f : MvPowerSeries σ K) :
    leadingCoeff m (c • f) = c * leadingCoeff m f := by
  rw [leadingCoeff_def, leadingMonomial_smul m hc f, map_smul, smul_eq_mul, leadingCoeff_def]

private lemma coeff_mul_eq_zero_of_lt_add_leadingMonomial {σ K : Type*} [Semiring K]
    {m : MonomialOrder σ} {f g : MvPowerSeries σ K} {d : σ →₀ ℕ}
    (hd : d ≺[m] leadingMonomial m f + leadingMonomial m g) :
    MvPowerSeries.coeff d (f * g) = 0 := by
  classical
  rw [MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hsum : p.1 + p.2 = d := Finset.mem_antidiagonal.mp hp
  by_cases h1 : p.1 ≺[m] leadingMonomial m f
  · rw [coeff_eq_zero_of_lt_leadingMonomial h1, zero_mul]
  · have h1' : leadingMonomial m f ≼[m] p.1 := not_lt.mp h1
    have h2 : p.2 ≺[m] leadingMonomial m g := by
      by_contra h2'
      have hle : m.toSyn (leadingMonomial m f + leadingMonomial m g) ≤ m.toSyn d := by
        rw [← hsum, map_add, map_add]
        exact add_le_add h1' (not_lt.mp h2')
      exact not_lt_of_ge hle hd
    rw [coeff_eq_zero_of_lt_leadingMonomial h2, mul_zero]

private lemma coeff_add_leadingMonomial_mul {σ K : Type*} [Semiring K]
    (m : MonomialOrder σ) (f g : MvPowerSeries σ K) :
    MvPowerSeries.coeff (leadingMonomial m f + leadingMonomial m g) (f * g) =
      leadingCoeff m f * leadingCoeff m g := by
  classical
  set a := leadingMonomial m f
  set b := leadingMonomial m g
  rw [MvPowerSeries.coeff_mul]
  have hmem : (a, b) ∈ Finset.antidiagonal (a + b) := Finset.mem_antidiagonal.mpr rfl
  have hzero : ∀ p ∈ Finset.antidiagonal (a + b), p ≠ (a, b) →
      MvPowerSeries.coeff p.1 f * MvPowerSeries.coeff p.2 g = 0 := by
    intro p hp hne
    have hsum : p.1 + p.2 = a + b := Finset.mem_antidiagonal.mp hp
    by_cases h1 : p.1 ≺[m] a
    · rw [coeff_eq_zero_of_lt_leadingMonomial h1, zero_mul]
    · by_cases h2 : p.2 ≺[m] b
      · rw [coeff_eq_zero_of_lt_leadingMonomial h2, mul_zero]
      · exfalso
        have h1' : m.toSyn a ≤ m.toSyn p.1 := not_lt.mp h1
        have h2' : m.toSyn b ≤ m.toSyn p.2 := not_lt.mp h2
        have heq : m.toSyn p.1 + m.toSyn p.2 = m.toSyn a + m.toSyn b := by
          rw [← map_add, ← map_add, hsum]
        have hp1 : p.1 = a := by
          apply m.toSyn.injective
          by_contra hne1
          have hlt1 : m.toSyn a < m.toSyn p.1 := lt_of_le_of_ne h1' (Ne.symm hne1)
          have hlt : m.toSyn a + m.toSyn b < m.toSyn p.1 + m.toSyn p.2 :=
            add_lt_add_of_lt_of_le hlt1 h2'
          exact ne_of_gt hlt heq
        have hp2 : p.2 = b := by
          rw [hp1] at hsum
          exact add_left_cancel hsum
        exact hne (Prod.ext hp1 hp2)
  rw [Finset.sum_eq_single_of_mem (a, b) hmem hzero, leadingCoeff_def, leadingCoeff_def]

/-- The leading monomial of a product of nonzero formal power series is the sum of their leading
monomials. -/
theorem leadingMonomial_mul {σ K : Type*} [Semiring K] [NoZeroDivisors K] (m : MonomialOrder σ)
    {f g : MvPowerSeries σ K} (hf : f ≠ 0) (hg : g ≠ 0) :
    leadingMonomial m (f * g) = leadingMonomial m f + leadingMonomial m g := by
  have hlc : MvPowerSeries.coeff (leadingMonomial m f + leadingMonomial m g) (f * g) ≠ 0 := by
    rw [coeff_add_leadingMonomial_mul]
    exact mul_ne_zero (leadingCoeff_ne_zero_iff.mpr hf) (leadingCoeff_ne_zero_iff.mpr hg)
  have hfg : f * g ≠ 0 := (MvPowerSeries.ne_zero_iff_exists_coeff_ne_zero _).mpr ⟨_, hlc⟩
  exact (leadingMonomial_eq_iff hfg).mpr
    ⟨hlc, fun _ hd ↦ coeff_mul_eq_zero_of_lt_add_leadingMonomial hd⟩

/-- The leading coefficient of a product of nonzero formal power series is the product of their
leading coefficients. -/
theorem leadingCoeff_mul {σ K : Type*} [Semiring K] [NoZeroDivisors K] (m : MonomialOrder σ)
    {f g : MvPowerSeries σ K} (hf : f ≠ 0) (hg : g ≠ 0) :
    leadingCoeff m (f * g) = leadingCoeff m f * leadingCoeff m g := by
  rw [leadingCoeff_def, leadingMonomial_mul m hf hg, coeff_add_leadingMonomial_mul]

/-- Formula for coefficients of `monomial d a * f`. -/
theorem coeff_monomial_mul {σ K : Type*} [Semiring K] (d e : σ →₀ ℕ) (a : K)
    (f : MvPowerSeries σ K) :
    MvPowerSeries.coeff e (MvPowerSeries.monomial d a * f) =
      if d ≤ e then a * MvPowerSeries.coeff (e - d) f else 0 := by
  classical
  exact MvPowerSeries.coeff_monomial_mul e d f a

private lemma coeff_add_monomial_mul {σ K : Type*} [Semiring K] (d u : σ →₀ ℕ) (a : K)
    (f : MvPowerSeries σ K) :
    MvPowerSeries.coeff (d + u) (MvPowerSeries.monomial d a * f) =
      a * MvPowerSeries.coeff u f :=
  MvPowerSeries.coeff_add_monomial_mul d u f a

private lemma coeff_monomial_mul_of_not_le {σ K : Type*} [Semiring K] {d e : σ →₀ ℕ} (h : ¬ d ≤ e)
    (a : K) (f : MvPowerSeries σ K) :
    MvPowerSeries.coeff e (MvPowerSeries.monomial d a * f) = 0 := by
  rw [coeff_monomial_mul, ite_eq_right_iff.mpr fun hle ↦ (h hle).elim]

/-! ### Standard bases -/

/-- A subset `G` of an ideal `I` of `MvPowerSeries σ K` is a *standard basis* of `I` for an
admissible monomial order `m` if every element of `G` is nonzero and the leading monomial of every
nonzero element of `I` is a multiple of the leading monomial of some element of `G`. -/
def IsStandardBasis {σ K : Type*} [CommRing K] (m : MonomialOrder σ)
    (G : Set (MvPowerSeries σ K)) (I : Ideal (MvPowerSeries σ K)) : Prop :=
  G ⊆ (I : Set (MvPowerSeries σ K)) ∧
    (∀ g ∈ G, g ≠ 0) ∧
    ∀ f ∈ I, f ≠ 0 → ∃ g ∈ G, ∃ u : σ →₀ ℕ, leadingMonomial m f = u + leadingMonomial m g

/-- Definitional characterization of `IsStandardBasis`. -/
theorem isStandardBasis_def {σ K : Type*} [CommRing K] (m : MonomialOrder σ)
    (G : Set (MvPowerSeries σ K)) (I : Ideal (MvPowerSeries σ K)) :
    IsStandardBasis m G I ↔
      G ⊆ (I : Set (MvPowerSeries σ K)) ∧
        (∀ g ∈ G, g ≠ 0) ∧
        ∀ f ∈ I, f ≠ 0 → ∃ g ∈ G, ∃ u : σ →₀ ℕ, leadingMonomial m f = u + leadingMonomial m g := by
  rfl

/-! ### The ultrametric $\delta$ on formal power series -/

/-- The valuation distance $\delta(f, g) = 2^{-\mathrm{val}(f - g)}$ on `MvPowerSeries σ K`
(with $\delta(f, f) = 0$). -/
noncomputable def fpsDist {σ K : Type*} [CommRing K] (f g : MvPowerSeries σ K) : ℝ :=
  @ite ℝ (f = g) (Classical.propDecidable (f = g)) 0 ((2 : ℝ) ^ (f - g).order.toNat)⁻¹

/-- Definitional formula for `fpsDist`. -/
theorem fpsDist_def {σ K : Type*} [CommRing K] (f g : MvPowerSeries σ K) :
    fpsDist f g =
      @ite ℝ (f = g) (Classical.propDecidable (f = g)) 0 ((2 : ℝ) ^ (f - g).order.toNat)⁻¹ := by
  rfl

/-- Distance from a power series to itself is `0`. -/
@[simp]
theorem fpsDist_self {σ K : Type*} [CommRing K] (f : MvPowerSeries σ K) :
    fpsDist f f = 0 := by
  rw [fpsDist_def]
  exact @ite_eq_left_iff ℝ (f = f) (Classical.propDecidable _) _ _ |>.mpr fun h ↦ absurd rfl h

/-- Evaluation of `fpsDist` on distinct formal power series. -/
theorem fpsDist_of_ne {σ K : Type*} [CommRing K] {f g : MvPowerSeries σ K} (h : f ≠ g) :
    fpsDist f g = ((2 : ℝ) ^ (f - g).order.toNat)⁻¹ := by
  rw [fpsDist_def]
  exact @ite_eq_right_iff ℝ (f = g) (Classical.propDecidable _) _ _ |>.mpr fun heq ↦ absurd heq h

/-- `fpsDist` is nonnegative. -/
theorem fpsDist_nonneg {σ K : Type*} [CommRing K] (f g : MvPowerSeries σ K) :
    0 ≤ fpsDist f g := by
  by_cases h : f = g
  · subst h; rw [fpsDist_self]
  · rw [fpsDist_of_ne h]; positivity

/-- `fpsDist f g = 0` if and only if `f = g`. -/
@[simp]
theorem fpsDist_eq_zero {σ K : Type*} [CommRing K] {f g : MvPowerSeries σ K} :
    fpsDist f g = 0 ↔ f = g := by
  by_cases h : f = g
  · subst h; simp
  · rw [fpsDist_of_ne h]
    exact ⟨fun h0 ↦ absurd h0 (ne_of_gt (by positivity)), fun hfg ↦ absurd hfg h⟩

/-- `fpsDist` is symmetric. -/
theorem fpsDist_comm {σ K : Type*} [CommRing K] (f g : MvPowerSeries σ K) :
    fpsDist f g = fpsDist g f := by
  by_cases h : f = g
  · subst h; rfl
  · rw [fpsDist_of_ne h, fpsDist_of_ne (Ne.symm h)]
    have hord : (f - g).order = (g - f).order := by
      rw [← MvPowerSeries.order_neg (g - f), neg_sub]
    rw [hord]

/-- `fpsDist` satisfies the strong (ultrametric) triangle inequality. -/
theorem fpsDist_triangle_ultrametric {σ K : Type*} [CommRing K] (f g h : MvPowerSeries σ K) :
    fpsDist f h ≤ max (fpsDist f g) (fpsDist g h) := by
  by_cases hfh : f = h
  · subst hfh
    rw [fpsDist_self]
    exact le_max_of_le_left (fpsDist_nonneg f g)
  by_cases hfg : f = g
  · subst hfg
    rw [fpsDist_self, max_eq_right (fpsDist_nonneg f h)]
  by_cases hgh : g = h
  · subst hgh
    rw [fpsDist_self, max_eq_left (fpsDist_nonneg f g)]
  rw [fpsDist_of_ne hfh, fpsDist_of_ne hfg, fpsDist_of_ne hgh]
  have hsub : f - h = (f - g) + (g - h) := by abel
  have hmin : min (f - g).order (g - h).order ≤ (f - h).order := by
    rw [hsub]
    exact MvPowerSeries.min_order_le_add
  have hne1 : ((f - g).order.toNat : ℕ∞) = (f - g).order :=
    (MvPowerSeries.ne_zero_iff_order_finite (f := f - g)).mp (sub_ne_zero.mpr hfg)
  have hne2 : ((g - h).order.toNat : ℕ∞) = (g - h).order :=
    (MvPowerSeries.ne_zero_iff_order_finite (f := g - h)).mp (sub_ne_zero.mpr hgh)
  have hne3 : ((f - h).order.toNat : ℕ∞) = (f - h).order :=
    (MvPowerSeries.ne_zero_iff_order_finite (f := f - h)).mp (sub_ne_zero.mpr hfh)
  have hminNat : min (f - g).order.toNat (g - h).order.toNat ≤ (f - h).order.toNat := by
    rw [← Nat.cast_le (α := ℕ∞)]
    calc ((min (f - g).order.toNat (g - h).order.toNat : ℕ) : ℕ∞)
        = min ((f - g).order.toNat : ℕ∞) ((g - h).order.toNat : ℕ∞) := by
          exact (Nat.mono_cast (α := ℕ∞)).map_min
      _ = min (f - g).order (g - h).order := by rw [hne1, hne2]
      _ ≤ (f - h).order := hmin
      _ = ((f - h).order.toNat : ℕ∞) := hne3.symm
  rcases min_le_iff.mp hminNat with hle | hle
  · refine le_max_of_le_left ?_
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hle)
  · refine le_max_of_le_right ?_
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hle)

/-- `fpsDist` satisfies the triangle inequality. -/
theorem fpsDist_triangle {σ K : Type*} [CommRing K] (f g h : MvPowerSeries σ K) :
    fpsDist f h ≤ fpsDist f g + fpsDist g h :=
  (fpsDist_triangle_ultrametric f g h).trans
    (max_le_add_of_nonneg (fpsDist_nonneg f g) (fpsDist_nonneg g h))

/-- `fpsDist f g < (2 ^ k)⁻¹` if and only if `(k : ℕ∞) < (f - g).order`. -/
theorem fpsDist_lt_pow_inv_iff {σ K : Type*} [CommRing K] {f g : MvPowerSeries σ K} {k : ℕ} :
    fpsDist f g < ((2 : ℝ) ^ k)⁻¹ ↔ (k : ℕ∞) < (f - g).order := by
  by_cases h : f = g
  · subst h
    simp only [fpsDist_self, sub_self, MvPowerSeries.order_zero]
    exact iff_of_true (by positivity) (WithTop.coe_lt_top k)
  · rw [fpsDist_of_ne h]
    have hne : ((f - g).order.toNat : ℕ∞) = (f - g).order :=
      (MvPowerSeries.ne_zero_iff_order_finite (f := f - g)).mp (sub_ne_zero.mpr h)
    rw [inv_lt_inv₀ (by positivity) (by positivity),
      pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2), ← Nat.cast_lt (α := ℕ∞), hne]

/-- `fpsDist f g ≤ (2 ^ k)⁻¹` if and only if `(k : ℕ∞) ≤ (f - g).order`. -/
theorem fpsDist_le_pow_inv_iff {σ K : Type*} [CommRing K] {f g : MvPowerSeries σ K} {k : ℕ} :
    fpsDist f g ≤ ((2 : ℝ) ^ k)⁻¹ ↔ (k : ℕ∞) ≤ (f - g).order := by
  by_cases h : f = g
  · subst h
    simp only [fpsDist_self, sub_self, MvPowerSeries.order_zero]
    exact iff_of_true (by positivity) le_top
  · rw [fpsDist_of_ne h]
    have hne : ((f - g).order.toNat : ℕ∞) = (f - g).order :=
      (MvPowerSeries.ne_zero_iff_order_finite (f := f - g)).mp (sub_ne_zero.mpr h)
    rw [inv_le_inv₀ (by positivity) (by positivity),
      pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2), ← Nat.cast_le (α := ℕ∞), hne]

/-- `fpsDist f g < (2 ^ k)⁻¹` if and only if `f` and `g` agree on all monomials of degree `≤ k`. -/
theorem fpsDist_lt_pow_inv_iff_coeff {σ K : Type*} [CommRing K] {f g : MvPowerSeries σ K}
    {k : ℕ} :
    fpsDist f g < ((2 : ℝ) ^ k)⁻¹ ↔
      ∀ d : σ →₀ ℕ, d.degree ≤ k → MvPowerSeries.coeff d f = MvPowerSeries.coeff d g := by
  rw [fpsDist_lt_pow_inv_iff]
  have hsucc : (k : ℕ∞) < (f - g).order ↔ ((k + 1 : ℕ) : ℕ∞) ≤ (f - g).order := by
    cases (f - g).order with
    | top => simp
    | coe n => norm_cast
  rw [hsucc]
  constructor
  · intro hord d hd
    have hlt : (d.degree : ℕ∞) < (f - g).order :=
      lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_of_le hd)) hord
    have h0 := MvPowerSeries.coeff_of_lt_order hlt
    rw [map_sub, sub_eq_zero] at h0
    exact h0
  · intro hcoeff
    apply MvPowerSeries.nat_le_order
    intro d hd
    rw [map_sub, hcoeff d (Nat.lt_succ_iff.mp hd), sub_self]

/-- The metric space structure induced by `fpsDist` on `MvPowerSeries σ K` (defined explicitly as
a `def` rather than a global instance to avoid clashing with `WithPiTopology` or adic
topologies). -/
@[instance_reducible]
noncomputable def fpsMetricSpace (σ K : Type*) [CommRing K] :
    MetricSpace (MvPowerSeries σ K) where
  dist := fpsDist
  dist_self := fpsDist_self
  dist_comm := fpsDist_comm
  dist_triangle := fpsDist_triangle
  eq_of_dist_eq_zero h := fpsDist_eq_zero.mp h

/-- The distance function of `fpsMetricSpace` is `fpsDist`. -/
@[simp]
theorem fpsMetricSpace_dist {σ K : Type*} [CommRing K] (f g : MvPowerSeries σ K) :
    @dist (MvPowerSeries σ K) (fpsMetricSpace σ K).toDist f g = fpsDist f g := by
  rfl

private lemma exists_two_pow_inv_lt (ε : ℝ) (hε : 0 < ε) : ∃ k : ℕ, ((2 : ℝ) ^ k)⁻¹ < ε := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
  exact ⟨k, by rwa [inv_pow] at hk⟩

/-! ### Equivalence with the maximal-ideal adic topology and the discrete Pi-topology -/

private lemma exists_decomp_sum_X_mul {σ K : Type*} [Finite σ] [CommRing K] {k : ℕ}
    {f : MvPowerSeries σ K} (hf : ((k + 1 : ℕ) : ℕ∞) ≤ f.order) :
    ∃ g : σ → MvPowerSeries σ K,
      (∀ i, (k : ℕ∞) ≤ (g i).order) ∧
      f = ∑ i ∈ (Set.finite_univ (α := σ)).toFinset, MvPowerSeries.X i * g i := by
  classical
  let pick : ∀ d : σ →₀ ℕ, d ≠ 0 → σ := fun d hd ↦
    Classical.choose (Finsupp.support_nonempty_iff.mpr hd)
  have hpick : ∀ d (hd : d ≠ 0), pick d hd ∈ d.support := fun d hd ↦
    Classical.choose_spec (Finsupp.support_nonempty_iff.mpr hd)
  have hne_add : ∀ (e : σ →₀ ℕ) (i : σ), e + Finsupp.single i 1 ≠ 0 := fun e i h0 ↦ by
    have := congrArg (fun x : σ →₀ ℕ ↦ x i) h0
    simp at this
  let g : σ → MvPowerSeries σ K := fun i e ↦
    if pick (e + Finsupp.single i 1) (hne_add e i) = i then
      MvPowerSeries.coeff (e + Finsupp.single i 1) f
    else 0
  refine ⟨g, fun i ↦ ?_, ?_⟩
  · apply MvPowerSeries.nat_le_order
    intro e he
    change g i e = 0
    dsimp only [g]
    split_ifs
    · apply MvPowerSeries.coeff_of_lt_order
      have hdeg : (e + Finsupp.single i 1).degree = e.degree + 1 := by
        rw [map_add, Finsupp.degree_single]
      exact lt_of_lt_of_le (Nat.cast_lt.mpr (by omega)) hf
    · rfl
  · ext d
    rw [map_sum]
    by_cases hd : d = 0
    · subst hd
      have hf0 : MvPowerSeries.coeff (0 : σ →₀ ℕ) f = 0 := by
        apply MvPowerSeries.coeff_of_lt_order
        exact lt_of_lt_of_le (by simp) hf
      rw [hf0]
      symm
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [MvPowerSeries.X_def, coeff_monomial_mul_of_not_le]
      intro hle
      have h1 : (1 : ℕ) ≤ (0 : σ →₀ ℕ) i := by simpa using hle i
      simp at h1
    · let i₀ := pick d hd
      have hi₀_le : Finsupp.single i₀ 1 ≤ d := by
        intro j
        by_cases hj : j = i₀
        · subst hj
          have hmem : i₀ ∈ d.support := hpick d hd
          rw [Finsupp.mem_support_iff] at hmem
          simpa using Nat.succ_le_of_lt (Nat.pos_of_ne_zero hmem)
        · rw [Finsupp.single_eq_of_ne hj]
          exact Nat.zero_le _
      have hi₀_mem : i₀ ∈ (Set.finite_univ (α := σ)).toFinset :=
        (Set.finite_univ (α := σ)).mem_toFinset.mpr (Set.mem_univ i₀)
      symm
      rw [Finset.sum_eq_single_of_mem i₀ hi₀_mem]
      · rw [MvPowerSeries.X_def, coeff_monomial_mul,
          ite_eq_left_iff.mpr fun h ↦ (h hi₀_le).elim, one_mul]
        change g i₀ (d - Finsupp.single i₀ 1) = MvPowerSeries.coeff d f
        have hsub : d - Finsupp.single i₀ 1 + Finsupp.single i₀ 1 = d :=
          tsub_add_cancel_of_le hi₀_le
        dsimp only [g]
        simp_rw [hsub]
        exact ite_eq_left_iff.mpr fun h ↦ (h rfl).elim
      · intro j _ hne
        rw [MvPowerSeries.X_def, coeff_monomial_mul]
        split_ifs with hle
        · rw [one_mul]
          change g j (d - Finsupp.single j 1) = 0
          have hsub : d - Finsupp.single j 1 + Finsupp.single j 1 = d :=
            tsub_add_cancel_of_le hle
          dsimp only [g]
          simp_rw [hsub]
          exact ite_eq_right_iff.mpr fun hp ↦ (hne hp.symm).elim
        · rfl

/-- Over a field with finitely many indeterminates, a formal power series lies in the `k`-th power
of the maximal ideal if and only if its order is at least `k`. -/
theorem mem_maximalIdeal_pow_iff_le_order {σ K : Type*} [Finite σ] [Field K]
    (k : ℕ) (f : MvPowerSeries σ K) :
    f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ k ↔ (k : ℕ∞) ≤ f.order := by
  constructor
  · induction k generalizing f with
    | zero =>
      intro _
      exact bot_le
    | succ k ih =>
      intro hf
      rw [pow_succ] at hf
      refine Submodule.mul_induction_on hf (fun a ha b hb ↦ ?_) (fun x y hx hy ↦ ?_)
      · have ha' : (k : ℕ∞) ≤ a.order := ih a ha
        have hb0 : MvPowerSeries.constantCoeff b = 0 := by
          have := (MvPowerSeries.mem_maximalIdeal_iff_constantCoeff).mp hb
          simpa [IsLocalRing.maximalIdeal_eq_bot] using this
        have hb' : (1 : ℕ∞) ≤ b.order :=
          MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr hb0
        calc ((k + 1 : ℕ) : ℕ∞)
            = (k : ℕ∞) + 1 := by simp
          _ ≤ a.order + b.order := add_le_add ha' hb'
          _ ≤ (a * b).order := MvPowerSeries.le_order_mul
      · exact (le_min hx hy).trans MvPowerSeries.min_order_le_add
  · induction k generalizing f with
    | zero =>
      intro _
      rw [pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
    | succ k ih =>
      intro hf
      obtain ⟨g, hg, rfl⟩ := exists_decomp_sum_X_mul hf
      rw [pow_succ']
      let J : Ideal (MvPowerSeries σ K) :=
        IsLocalRing.maximalIdeal (MvPowerSeries σ K) *
          IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ k
      change (∑ i ∈ (Set.finite_univ (α := σ)).toFinset, MvPowerSeries.X i * g i) ∈ J
      exact Ideal.sum_mem J fun i _ ↦
        Ideal.mul_mem_mul (MvPowerSeries.X_mem_maximalIdeal K i) (ih (g i) (hg i))

private lemma mem_nhds_piTopology_bot_iff {σ K : Type*} [CommRing K]
    (f : MvPowerSeries σ K) (s : Set (MvPowerSeries σ K)) :
    s ∈ @nhds (MvPowerSeries σ K) (@MvPowerSeries.WithPiTopology.instTopologicalSpace σ K ⊥) f ↔
      ∃ I : Finset (σ →₀ ℕ), ∀ g : MvPowerSeries σ K,
        (∀ d ∈ I, MvPowerSeries.coeff d g = MvPowerSeries.coeff d f) → g ∈ s := by
  let _ : TopologicalSpace K := ⊥
  have _ : DiscreteTopology K := ⟨rfl⟩
  let e : MvPowerSeries σ K ≃ ((σ →₀ ℕ) → K) := Equiv.refl _
  have hpi : @nhds ((σ →₀ ℕ) → K) Pi.topologicalSpace (e f) =
      Filter.pi (fun d : σ →₀ ℕ ↦ pure (e f d)) := by
    rw [nhds_pi]
    simp only [nhds_discrete]
  have hmem : s ∈ @nhds (MvPowerSeries σ K)
      (@MvPowerSeries.WithPiTopology.instTopologicalSpace σ K ⊥) f ↔
      (e '' s) ∈ @nhds ((σ →₀ ℕ) → K) Pi.topologicalSpace (e f) := by
    have heq : (e '' s : Set ((σ →₀ ℕ) → K)) = s := Set.image_id s
    rw [heq]
    rfl
  rw [hmem, hpi, Filter.mem_pi']
  constructor
  · rintro ⟨I, t, ht, hsub⟩
    refine ⟨I, fun g hg ↦ ?_⟩
    have hmem' : e g ∈ e '' s := hsub fun d hd ↦ by
      have hdg : e g d = e f d := hg d hd
      rw [hdg]
      exact ht d
    exact e.injective.mem_set_image.mp hmem'
  · rintro ⟨I, hsub⟩
    refine ⟨I, fun d ↦ {e f d}, fun _ ↦ rfl, fun g hg ↦ ?_⟩
    exact ⟨e.symm g, hsub (e.symm g) fun d hd ↦ hg d hd, rfl⟩

/-- For finitely many indeterminates, the topology of `fpsMetricSpace` equals the discrete
coefficientwise `Pi`-topology `WithPiTopology`. -/
theorem fpsMetricSpace_toTopologicalSpace_eq_piTopology {σ K : Type*} [Finite σ] [CommRing K] :
    (fpsMetricSpace σ K).toUniformSpace.toTopologicalSpace =
      @MvPowerSeries.WithPiTopology.instTopologicalSpace σ K ⊥ := by
  let t₁ : TopologicalSpace (MvPowerSeries σ K) :=
    (fpsMetricSpace σ K).toUniformSpace.toTopologicalSpace
  let t₂ : TopologicalSpace (MvPowerSeries σ K) :=
    @MvPowerSeries.WithPiTopology.instTopologicalSpace σ K ⊥
  change t₁ = t₂
  refine TopologicalSpace.ext_nhds fun f ↦ Filter.ext fun s ↦ ?_
  have h1 : s ∈ @nhds _ t₁ f ↔ ∃ ε > 0, ∀ g, fpsDist g f < ε → g ∈ s := by
    let _ : MetricSpace (MvPowerSeries σ K) := fpsMetricSpace σ K
    exact Metric.mem_nhds_iff
  rw [h1, mem_nhds_piTopology_bot_iff]
  constructor
  · rintro ⟨ε, hε, hball⟩
    obtain ⟨k, hk⟩ := exists_two_pow_inv_lt ε hε
    refine ⟨(finite_degree_le σ k).toFinset, fun g hg ↦ hball g ?_⟩
    have hlt : fpsDist g f < ((2 : ℝ) ^ k)⁻¹ := by
      rw [fpsDist_lt_pow_inv_iff_coeff]
      intro d hd
      exact hg d ((Set.Finite.mem_toFinset _).mpr hd)
    exact lt_trans hlt hk
  · rintro ⟨I, hsub⟩
    let k := I.sup Finsupp.degree
    refine ⟨((2 : ℝ) ^ k)⁻¹, by positivity, fun g hg ↦ hsub g fun d hd ↦ ?_⟩
    exact (fpsDist_lt_pow_inv_iff_coeff.mp hg) d (Finset.le_sup (f := Finsupp.degree) hd)

/-- Over a field with finitely many indeterminates, the topology of `fpsMetricSpace` equals the
maximal-ideal adic topology. -/
theorem fpsMetricSpace_toTopologicalSpace_eq_adicTopology {σ K : Type*} [Finite σ] [Field K] :
    (fpsMetricSpace σ K).toUniformSpace.toTopologicalSpace =
      (IsLocalRing.maximalIdeal (MvPowerSeries σ K)).adicTopology := by
  let t₁ : TopologicalSpace (MvPowerSeries σ K) :=
    (fpsMetricSpace σ K).toUniformSpace.toTopologicalSpace
  let M := IsLocalRing.maximalIdeal (MvPowerSeries σ K)
  let t₂ : TopologicalSpace (MvPowerSeries σ K) := M.adicTopology
  change t₁ = t₂
  refine TopologicalSpace.ext_nhds fun f ↦ Filter.ext fun s ↦ ?_
  have h1 : s ∈ @nhds _ t₁ f ↔ ∃ ε > 0, ∀ g, fpsDist g f < ε → g ∈ s := by
    let _ : MetricSpace (MvPowerSeries σ K) := fpsMetricSpace σ K
    exact Metric.mem_nhds_iff
  have h2 : s ∈ @nhds _ t₂ f ↔ ∃ k : ℕ, ∀ g, g - f ∈ M ^ k → g ∈ s := by
    rw [(Ideal.hasBasis_nhds_adic M f).mem_iff]
    constructor
    · rintro ⟨k, -, hsub⟩
      exact ⟨k, fun g hg ↦ hsub ⟨g - f, hg, add_sub_cancel f g⟩⟩
    · rintro ⟨k, hsub⟩
      refine ⟨k, trivial, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      exact hsub (f + y) (by simpa using hy)
  rw [h1, h2]
  constructor
  · rintro ⟨ε, hε, hball⟩
    obtain ⟨k, hk⟩ := exists_two_pow_inv_lt ε hε
    refine ⟨k + 1, fun g hg ↦ hball g ?_⟩
    have hord : ((k + 1 : ℕ) : ℕ∞) ≤ (g - f).order :=
      (mem_maximalIdeal_pow_iff_le_order (k + 1) (g - f)).mp hg
    have hlt : (k : ℕ∞) < (g - f).order :=
      lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self k)) hord
    exact lt_trans (fpsDist_lt_pow_inv_iff.mpr hlt) hk
  · rintro ⟨k, hsub⟩
    refine ⟨((2 : ℝ) ^ k)⁻¹, by positivity, fun g hg ↦ hsub g ?_⟩
    rw [mem_maximalIdeal_pow_iff_le_order]
    exact le_of_lt (fpsDist_lt_pow_inv_iff.mp hg)

/-- `MvPowerSeries σ K` equipped with `fpsMetricSpace` is a complete metric space. -/
theorem completeSpace_fpsMetricSpace {σ K : Type*} [CommRing K] :
    @CompleteSpace (MvPowerSeries σ K) (fpsMetricSpace σ K).toUniformSpace := by
  let _ : MetricSpace (MvPowerSeries σ K) := fpsMetricSpace σ K
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcauchy : ∀ D : ℕ, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      ∀ d : σ →₀ ℕ, d.degree ≤ D → MvPowerSeries.coeff d (u m) = MvPowerSeries.coeff d (u n) := by
    intro D
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ((2 : ℝ) ^ D)⁻¹ (by positivity)
    refine ⟨N, fun m hm n hn d hd ↦ ?_⟩
    exact fpsDist_lt_pow_inv_iff_coeff.mp (hN m hm n hn) d hd
  choose N hN using hcauchy
  let L : MvPowerSeries σ K := fun d ↦ MvPowerSeries.coeff d (u (N d.degree))
  refine ⟨L, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨D, hD⟩ := exists_two_pow_inv_lt ε hε
  refine ⟨N D, fun n hn ↦ ?_⟩
  have hlt : fpsDist (u n) L < ((2 : ℝ) ^ D)⁻¹ := by
    rw [fpsDist_lt_pow_inv_iff_coeff]
    intro d hd
    let M := max (N D) (N d.degree)
    have h1 : MvPowerSeries.coeff d (u n) = MvPowerSeries.coeff d (u M) :=
      hN D n hn M (le_max_left _ _) d hd
    have h2 : MvPowerSeries.coeff d (u M) = MvPowerSeries.coeff d (u (N d.degree)) :=
      hN d.degree M (le_max_right _ _) (N d.degree) le_rfl d le_rfl
    exact h1.trans h2
  exact lt_trans hlt hD

/-- `MvPowerSeries σ K` equipped with `fpsMetricSpace` is a topological ring when `σ` is finite. -/
theorem isTopologicalRing_fpsMetricSpace {σ K : Type*} [Finite σ] [CommRing K] :
    @IsTopologicalRing (MvPowerSeries σ K)
      (fpsMetricSpace σ K).toUniformSpace.toTopologicalSpace _ := by
  rw [fpsMetricSpace_toTopologicalSpace_eq_piTopology]
  let _ : TopologicalSpace K := ⊥
  have _ : DiscreteTopology K := ⟨rfl⟩
  have _ : IsTopologicalRing K :=
    { continuous_add := continuous_of_discreteTopology
      continuous_mul := continuous_of_discreteTopology
      continuous_neg := continuous_of_discreteTopology }
  exact MvPowerSeries.WithPiTopology.instIsTopologicalRing σ K

/-- Convergence of a sequence in `fpsMetricSpace` is equivalent to eventual constancy of every
coefficient (when `σ` is finite). -/
theorem tendsto_fpsMetricSpace_iff_coeff {σ K : Type*} [Finite σ] [CommRing K]
    {u : ℕ → MvPowerSeries σ K} {g : MvPowerSeries σ K} :
    @Filter.Tendsto ℕ (MvPowerSeries σ K) u Filter.atTop
        (@nhds _ (fpsMetricSpace σ K).toUniformSpace.toTopologicalSpace g) ↔
      ∀ d : σ →₀ ℕ, ∃ K₀, ∀ k ≥ K₀, MvPowerSeries.coeff d (u k) = MvPowerSeries.coeff d g := by
  rw [fpsMetricSpace_toTopologicalSpace_eq_piTopology]
  let _ : TopologicalSpace K := ⊥
  have _ : DiscreteTopology K := ⟨rfl⟩
  rw [MvPowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  simp only [nhds_discrete, Filter.tendsto_pure, Filter.eventually_atTop]

/-- Convergence of a sequence in `fpsMetricSpace` is equivalent to the order of `u k - g` tending
to infinity. -/
theorem tendsto_fpsMetricSpace_iff_order {σ K : Type*} [CommRing K]
    {u : ℕ → MvPowerSeries σ K} {g : MvPowerSeries σ K} :
    @Filter.Tendsto ℕ (MvPowerSeries σ K) u Filter.atTop
        (@nhds _ (fpsMetricSpace σ K).toUniformSpace.toTopologicalSpace g) ↔
      ∀ D : ℕ, ∃ K₀, ∀ k ≥ K₀, (D : ℕ∞) < (u k - g).order := by
  let _ : MetricSpace (MvPowerSeries σ K) := fpsMetricSpace σ K
  rw [Metric.tendsto_atTop]
  constructor
  · intro h D
    obtain ⟨K₀, hK₀⟩ := h ((2 : ℝ) ^ D)⁻¹ (by positivity)
    exact ⟨K₀, fun k hk ↦ fpsDist_lt_pow_inv_iff.mp (hK₀ k hk)⟩
  · intro h ε hε
    obtain ⟨D, hD⟩ := exists_two_pow_inv_lt ε hε
    obtain ⟨K₀, hK₀⟩ := h D
    exact ⟨K₀, fun k hk ↦ lt_trans (fpsDist_lt_pow_inv_iff.mpr (hK₀ k hk)) hD⟩

/-! ### Relation between leading monomial degree and valuation (`prop:deg-lm-val`) -/

/-- For a degree-compatible admissible monomial order, the total degree of the leading monomial
of a nonzero formal power series equals its order (valuation). -/
theorem degree_leadingMonomial_eq_order {σ K : Type*} [Semiring K] {m : MonomialOrder σ}
    (hm : MonomialOrder.IsDegreeCompatible m) {f : MvPowerSeries σ K} (hf : f ≠ 0) :
    ((leadingMonomial m f).degree : ℕ∞) = f.order := by
  apply le_antisymm
  · apply MvPowerSeries.nat_le_order
    intro d hd
    exact coeff_eq_zero_of_lt_leadingMonomial (hm d (leadingMonomial m f) hd)
  · exact MvPowerSeries.order_le (leadingMonomial_mem_fpsSupport hf)

/-- For a degree-compatible admissible monomial order and distinct formal power series `f ≠ g`,
their distance is `2 ^ (-(leadingMonomial m (f - g)).degree)`. -/
theorem fpsDist_eq_pow_degree_leadingMonomial {σ K : Type*} [CommRing K] {m : MonomialOrder σ}
    (hm : MonomialOrder.IsDegreeCompatible m) {f g : MvPowerSeries σ K} (hfg : f ≠ g) :
    fpsDist f g = ((2 : ℝ) ^ (leadingMonomial m (f - g)).degree)⁻¹ := by
  rw [fpsDist_of_ne hfg]
  have hord := degree_leadingMonomial_eq_order hm (sub_ne_zero.mpr hfg)
  rw [← hord, ENat.toNat_natCast]

end

end Papers.arxiv_2507_04045
