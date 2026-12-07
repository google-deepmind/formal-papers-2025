module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. R. Imanzadeh Fard, M. R. Azimi, I.
   Akbarbaglu, "$J$-class weighted translations on locally compact groups", arXiv:2506.04730
   (v2), https://arxiv.org/abs/2506.04730. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Group.WeightedTranslation
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Regular

import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Weighted Translation Operators on Locally Compact Groups

This module formalizes the foundational definitions, operator construction, weight product
identities, and measure-theoretic lemmas from Section 1 of Imanzadeh Fard, Azimi, and Akbarbaglu,
*"$J$-class weighted translations on locally compact groups"*, `arXiv:2506.04730v2`, under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2506.04730».PassesThroughCompacts`: the property that an element $a \in G$
  translates every compact set $K \subseteq G$ off itself for all sufficiently large positive and
  negative powers ($K \cap K a^{\pm m} = \emptyset$).
- `Papers.«arxiv-2506.04730».forwardWeightProd`: the forward weight product
  $\omega_m(x) = \prod_{i=1}^m \omega(x a^i)$.
- `Papers.«arxiv-2506.04730».invBackwardWeightProd`: the inverse backward weight product
  $\tilde{\omega}_m(x) = \bigl(\prod_{i=0}^{m-1} \omega(x a^{-i})\bigr)^{-1}$.
- `Papers.«arxiv-2506.04730».weightedTranslation`: the bounded linear weighted translation
  operator $T_{a,\omega} \in \mathcal{B}(L^p(G, \lambda))$ given by
  $(T_{a,\omega} f)(x) = \omega(x) f(x a^{-1})$.
- `Papers.«arxiv-2506.04730».weightedTranslation_pow_ae` and
  `Papers.«arxiv-2506.04730».eLpNorm_weightedTranslation_pow`: iterate formulas and $L^p$ norm
  identities for $T_{a,\omega}^m$.
- `Papers.«arxiv-2506.04730».isHaarMeasure_inv`,
  `Papers.«arxiv-2506.04730».innerRegularCompactLTTop_of_isMulRightInvariant`,
  `Papers.«arxiv-2506.04730».exists_compact_simple_approx_Lp`, and
  `Papers.«arxiv-2506.04730».measure_ge_lt_of_norm_Lp_lt`: right-Haar inner regularity, compact
  indicator simple-function density in $L^p(G, \lambda)$, and Chebyshev $L^p$ measure bounds.

## Source correspondence

- `PassesThroughCompacts`: Section 1 (`jvectoronLCG-77-arxiv.tex`).
- `forwardWeightProd`, `invBackwardWeightProd`, and algebraic identities: Section 1
  (`jvectoronLCG-77-arxiv.tex`).
- `weightedTranslation` and `weightedTranslation_pow_ae`: Section 1 (`jvectoronLCG-77-arxiv.tex`),
  requiring $\omega \in L^\infty(G, \mu)$ via `hω_bdd : MemLp ω ∞ μ`.
- `innerRegularCompactLTTop_of_isMulRightInvariant`, `exists_compact_simple_approx_Lp`, and
  `measure_ge_lt_of_norm_Lp_lt`: regularity, density, and Chebyshev estimates invoked in
  Section 2 (`jvectoronLCG-77-arxiv.tex`).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2506_04730

/-! ### Elements passing through compact subsets -/

section PassesThroughCompacts

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- An element $a \in G$ *passes through compact subsets* if for every compact subset
$K \subseteq G$, there exists $N \in \mathbb{N}$ such that $K \cap K a^m = \emptyset$ and
$K \cap K a^{-m} = \emptyset$ for all $m \ge N$. -/
@[expose]
def PassesThroughCompacts (a : G) : Prop :=
  ∀ K : Set G, IsCompact K → ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
    Disjoint K ((· * a ^ m) '' K) ∧ Disjoint K ((· * a ^ (-(m : ℤ))) '' K)

theorem passesThroughCompacts_def :
    (PassesThroughCompacts (G := G)) = fun a ↦ ∀ K : Set G, IsCompact K →
      ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
        Disjoint K ((· * a ^ m) '' K) ∧ Disjoint K ((· * a ^ (-(m : ℤ))) '' K) :=
  rfl

@[simp, grind =]
theorem passesThroughCompacts_iff (a : G) :
    PassesThroughCompacts a ↔ ∀ K : Set G, IsCompact K → ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      Disjoint K ((· * a ^ m) '' K) ∧ Disjoint K ((· * a ^ (-(m : ℤ))) '' K) :=
  Iff.rfl

theorem PassesThroughCompacts.exists_disjoint {a : G} (ha : PassesThroughCompacts a)
    {K : Set G} (hK : IsCompact K) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      Disjoint K ((· * a ^ m) '' K) ∧ Disjoint K ((· * a ^ (-(m : ℤ))) '' K) :=
  ha K hK

end PassesThroughCompacts

/-! ### Forward and inverse backward weight products -/

section WeightProducts

variable {G : Type*} [Group G] (a : G) (ω : G → ℝ)

/-- The forward weight product $\omega_m(x) = \prod_{i=1}^m \omega(x a^i)$ for $m \in \mathbb{N}$
and $x \in G$, defined via `MeasureTheory.backwardWeightProd`. -/
@[expose]
def forwardWeightProd (m : ℕ) (x : G) : ℝ :=
  MeasureTheory.backwardWeightProd a ω m x

@[simp, grind =]
theorem forwardWeightProd_apply (m : ℕ) (x : G) :
    forwardWeightProd a ω m x = ∏ i ∈ Finset.range m, ω (x * a ^ (i + 1)) := by
  rw [forwardWeightProd, MeasureTheory.backwardWeightProd_def]
  symm
  refine Finset.prod_bij (fun i _ ↦ i + 1)
    (fun i hi ↦ Finset.mem_Icc.mpr ⟨by omega, Finset.mem_range.mp hi⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega),
      by have := Finset.mem_Icc.mp hj; omega⟩)
    (fun i _ ↦ by simp [MeasureTheory.rightTranslateFun_apply, inv_pow])

theorem forwardWeightProd_def :
    forwardWeightProd a ω = fun m x ↦ ∏ i ∈ Finset.range m, ω (x * a ^ (i + 1)) := by
  funext m x
  exact forwardWeightProd_apply a ω m x

theorem forwardWeightProd_zero (x : G) : forwardWeightProd a ω 0 x = 1 := by
  simp [forwardWeightProd_apply]

theorem forwardWeightProd_succ (m : ℕ) (x : G) :
    forwardWeightProd a ω (m + 1) x = forwardWeightProd a ω m x * ω (x * a ^ (m + 1)) := by
  simp [forwardWeightProd_apply, Finset.prod_range_succ]

theorem forwardWeightProd_succ' (m : ℕ) (x : G) :
    forwardWeightProd a ω (m + 1) x = ω (x * a) * forwardWeightProd a ω m (x * a) := by
  simp only [forwardWeightProd_apply, Finset.prod_range_succ', mul_comm]
  rw [zero_add, pow_one]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [mul_assoc, ← pow_succ']

/-- The inverse backward weight product
$\tilde{\omega}_m(x) = \bigl(\prod_{i=0}^{m-1} \omega(x a^{-i})\bigr)^{-1}$ for $m \in \mathbb{N}$
and $x \in G$, defined via `MeasureTheory.forwardWeightProd`. -/
@[expose]
noncomputable def invBackwardWeightProd (m : ℕ) (x : G) : ℝ :=
  (MeasureTheory.forwardWeightProd a ω m x)⁻¹

@[simp, grind =]
theorem invBackwardWeightProd_apply (m : ℕ) (x : G) :
    invBackwardWeightProd a ω m x = (∏ i ∈ Finset.range m, ω (x * a ^ (-(i : ℤ))))⁻¹ := by
  rw [invBackwardWeightProd, MeasureTheory.forwardWeightProd_def]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [MeasureTheory.rightTranslateFun_apply, zpow_neg, zpow_natCast]

theorem invBackwardWeightProd_def :
    invBackwardWeightProd a ω = fun m x ↦ (∏ i ∈ Finset.range m, ω (x * a ^ (-(i : ℤ))))⁻¹ := by
  funext m x
  exact invBackwardWeightProd_apply a ω m x

theorem invBackwardWeightProd_zero (x : G) : invBackwardWeightProd a ω 0 x = 1 := by
  simp [invBackwardWeightProd_apply]

theorem forwardWeightProd_pos {ω : G → ℝ} (hω_pos : ∀ x, 0 < ω x) (m : ℕ) (x : G) :
    0 < forwardWeightProd a ω m x := by
  rw [forwardWeightProd_apply]
  exact Finset.prod_pos fun _ _ ↦ hω_pos _

theorem forwardWeightProd_ne_zero {ω : G → ℝ} (hω_pos : ∀ x, 0 < ω x) (m : ℕ) (x : G) :
    forwardWeightProd a ω m x ≠ 0 :=
  (forwardWeightProd_pos a hω_pos m x).ne'

theorem invBackwardWeightProd_pos {ω : G → ℝ} (hω_pos : ∀ x, 0 < ω x) (m : ℕ) (x : G) :
    0 < invBackwardWeightProd a ω m x := by
  rw [invBackwardWeightProd_apply]
  exact inv_pos.mpr (Finset.prod_pos fun _ _ ↦ hω_pos _)

theorem invBackwardWeightProd_ne_zero {ω : G → ℝ} (hω_pos : ∀ x, 0 < ω x) (m : ℕ) (x : G) :
    invBackwardWeightProd a ω m x ≠ 0 :=
  (invBackwardWeightProd_pos a hω_pos m x).ne'

/-- Relation $\tilde{\omega}_m(x a^m) = \omega_m(x)^{-1}$. -/
theorem invBackwardWeightProd_mul_pow_eq_inv_forwardWeightProd (m : ℕ) (x : G) :
    invBackwardWeightProd a ω m (x * a ^ m) = (forwardWeightProd a ω m x)⁻¹ := by
  simp only [invBackwardWeightProd_apply, forwardWeightProd_apply]
  congr 1
  rw [← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have him : i < m := Finset.mem_range.mp hi
  have hexp : (m : ℤ) + -((m - 1 - i : ℕ) : ℤ) = ((i + 1 : ℕ) : ℤ) := by omega
  rw [mul_assoc, ← zpow_natCast a m, ← zpow_add, hexp, zpow_natCast]

/-- Relation $\tilde{\omega}_m(x)^{-1} = \omega_m(x a^{-m})$. -/
theorem inv_invBackwardWeightProd_eq_forwardWeightProd_mul_zpow (m : ℕ) (x : G) :
    (invBackwardWeightProd a ω m x)⁻¹ = forwardWeightProd a ω m (x * a ^ (-(m : ℤ))) := by
  have h := invBackwardWeightProd_mul_pow_eq_inv_forwardWeightProd a ω m (x * a ^ (-(m : ℤ)))
  have hx : x * a ^ (-(m : ℤ)) * a ^ m = x := by
    rw [mul_assoc, ← zpow_natCast a m, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
  rw [hx] at h
  rw [h, inv_inv]

/-- Multiplicative cocycle property $\omega_{m+n}(x) = \omega_m(x)\,\omega_n(x a^m)$. -/
theorem forwardWeightProd_add (m n : ℕ) (x : G) :
    forwardWeightProd a ω (m + n) x =
      forwardWeightProd a ω m x * forwardWeightProd a ω n (x * a ^ m) := by
  simp only [forwardWeightProd_apply]
  rw [Finset.prod_range_add]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hexp : m + i + 1 = m + (i + 1) := by omega
  rw [hexp, pow_add, mul_assoc]

/-- Recursive factorization
$\tilde{\omega}_{m+1}(x)^{-1} = \omega(x)\,\tilde{\omega}_m(x a^{-1})^{-1}$. -/
theorem inv_invBackwardWeightProd_succ (m : ℕ) (x : G) :
    (invBackwardWeightProd a ω (m + 1) x)⁻¹ =
      ω x * (invBackwardWeightProd a ω m (x * a⁻¹))⁻¹ := by
  simp only [invBackwardWeightProd_apply, inv_inv]
  rw [Finset.prod_range_succ']
  simp only [Nat.cast_zero, neg_zero, zpow_zero, mul_one, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hexp : -((i + 1 : ℕ) : ℤ) = (-1 : ℤ) + -(i : ℤ) := by omega
  rw [hexp, zpow_add, zpow_neg_one, mul_assoc]

/-- Multiplicative cocycle property
$\tilde{\omega}_{m+n}(x) = \tilde{\omega}_m(x)\,\tilde{\omega}_n(x a^{-m})$. -/
theorem invBackwardWeightProd_add (m n : ℕ) (x : G) :
    invBackwardWeightProd a ω (m + n) x =
      invBackwardWeightProd a ω m x * invBackwardWeightProd a ω n (x * a ^ (-(m : ℤ))) := by
  simp only [invBackwardWeightProd_apply]
  rw [Finset.prod_range_add, mul_inv]
  congr 2
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hexp : -((m + i : ℕ) : ℤ) = -(m : ℤ) + -(i : ℤ) := by omega
  rw [hexp, zpow_add, mul_assoc]

end WeightProducts

/-! ### Weighted translation operator on $L^p(G, \lambda)$ -/

section WeightedTranslation

/-- The bounded linear weighted translation operator $T_{a,\omega} : L^p(G, \mu) \to L^p(G, \mu)$
defined by $(T_{a,\omega} f)(x) = \omega(x) f(x a^{-1})$, reusing
`MeasureTheory.weightedTranslationLp`. -/
noncomputable def weightedTranslation {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsMulRightInvariant] {p : ℝ≥0∞} [Fact (1 ≤ p)] (a : G) (ω : G → ℝ)
    (hω_meas : Measurable ω) (_hω_pos : ∀ x, 0 < ω x) (hω_bdd : MemLp ω ∞ μ) :
    Lp ℂ p μ →L[ℂ] Lp ℂ p μ :=
  MeasureTheory.weightedTranslationLp μ p a ω hω_meas.aestronglyMeasurable
    hω_bdd.eLpNorm_lt_top.ne

/-- Almost-everywhere action of $T_{a,\omega}$ on $f \in L^p(G, \mu)$:
$(T_{a,\omega} f)(x) = \omega(x) f(x a^{-1})$ for $\mu$-a.e. $x \in G$. -/
theorem weightedTranslation_ae {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsMulRightInvariant] {p : ℝ≥0∞} [Fact (1 ≤ p)] (a : G) (ω : G → ℝ)
    (hω_meas : Measurable ω) (_hω_pos : ∀ x, 0 < ω x) (hω_bdd : MemLp ω ∞ μ)
    (f : Lp ℂ p μ) :
    ((weightedTranslation μ a ω hω_meas _hω_pos hω_bdd f : Lp ℂ p μ) : G → ℂ) =ᵐ[μ]
      fun x ↦ (ω x : ℂ) * f (x * a⁻¹) := by
  simpa only [weightedTranslation, MeasureTheory.rightTranslateFun_apply] using
    MeasureTheory.weightedTranslationLp_ae_eq μ p a ω hω_meas.aestronglyMeasurable
      hω_bdd.eLpNorm_lt_top.ne f

/-- Almost-everywhere formula for the $m$-th iterate $T_{a,\omega}^m f$:
$(T_{a,\omega}^m f)(x) = \tilde{\omega}_m(x)^{-1} f(x a^{-m})$ for $\mu$-a.e. $x \in G$. -/
theorem weightedTranslation_pow_ae {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsMulRightInvariant] {p : ℝ≥0∞} [Fact (1 ≤ p)] (a : G) (ω : G → ℝ)
    (hω_meas : Measurable ω) (_hω_pos : ∀ x, 0 < ω x) (hω_bdd : MemLp ω ∞ μ)
    (m : ℕ) (f : Lp ℂ p μ) :
    (((weightedTranslation μ a ω hω_meas _hω_pos hω_bdd ^ m) f : Lp ℂ p μ) : G → ℂ) =ᵐ[μ]
      fun x ↦ ((invBackwardWeightProd a ω m x)⁻¹ : ℂ) * f (x * a ^ (-(m : ℤ))) := by
  simpa only [weightedTranslation, invBackwardWeightProd, Complex.ofReal_inv, inv_inv,
    MeasureTheory.rightTranslateFun_apply, zpow_neg, zpow_natCast] using
    MeasureTheory.weightedTranslationLp_pow_ae_eq μ p a ω hω_meas.aestronglyMeasurable
      hω_bdd.eLpNorm_lt_top.ne m f

/-- Change-of-variables $L^p$ seminorm identity for $T_{a,\omega}^m f$:
$\|T_{a,\omega}^m f\|_{L^p(\mu)} = \|\omega_m \cdot f\|_{L^p(\mu)}$. -/
theorem eLpNorm_weightedTranslation_pow {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsMulRightInvariant] {p : ℝ≥0∞} [Fact (1 ≤ p)] (a : G) (ω : G → ℝ)
    (hω_meas : Measurable ω) (hω_pos : ∀ x, 0 < ω x) (hω_bdd : MemLp ω ∞ μ)
    (m : ℕ) (f : Lp ℂ p μ) :
    eLpNorm ((weightedTranslation μ a ω hω_meas hω_pos hω_bdd ^ m) f) p μ =
      eLpNorm (fun x ↦ (forwardWeightProd a ω m x : ℂ) * f x) p μ := by
  have hae : (((weightedTranslation μ a ω hω_meas hω_pos hω_bdd ^ m) f : Lp ℂ p μ) : G → ℂ) =ᵐ[μ]
      (fun y ↦ (forwardWeightProd a ω m y : ℂ) * f y) ∘ (fun x ↦ x * a ^ (-(m : ℤ))) := by
    filter_upwards [weightedTranslation_pow_ae μ a ω hω_meas hω_pos hω_bdd m f] with x hx
    rw [hx, Function.comp_apply, ← Complex.ofReal_inv,
      inv_invBackwardWeightProd_eq_forwardWeightProd_mul_zpow]
  have hmp : MeasurePreserving (fun x : G ↦ x * a ^ (-(m : ℤ))) μ μ := by
    have hdiv : (fun x : G ↦ x / a ^ m) = (fun x : G ↦ x * a ^ (-(m : ℤ))) := by
      ext x
      rw [div_eq_mul_inv, zpow_neg, zpow_natCast]
    simpa only [hdiv] using measurePreserving_div_right μ (a ^ m)
  have hmeas_fw : Measurable (forwardWeightProd a ω m) := by
    simp only [forwardWeightProd_def]
    refine Finset.measurable_prod _ fun i _ ↦ hω_meas.comp (measurable_mul_const _)
  have hmeas_prod : AEStronglyMeasurable (fun y ↦ (forwardWeightProd a ω m y : ℂ) * f y) μ :=
    ((Complex.continuous_ofReal.measurable.comp hmeas_fw).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable f)
  rw [eLpNorm_congr_ae hae, eLpNorm_comp_measurePreserving hmeas_prod hmp]

/-- Power-of-$p$ seminorm identity for $T_{a,\omega}^m f$:
$\|T_{a,\omega}^m f\|_{L^p(\mu)}^p = \int^- \omega_m(x)^p \|f(x)\|^p \, d\mu(x)$. -/
theorem eLpNorm_pow_weightedTranslation_pow_eq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsMulRightInvariant] {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (a : G) (ω : G → ℝ) (hω_meas : Measurable ω) (hω_pos : ∀ x, 0 < ω x)
    (hω_bdd : MemLp ω ∞ μ) (m : ℕ) (f : Lp ℂ p μ) :
    eLpNorm ((weightedTranslation μ a ω hω_meas hω_pos hω_bdd ^ m) f) p μ ^ p.toReal =
      ∫⁻ x, ENNReal.ofReal (forwardWeightProd a ω m x ^ p.toReal) * ‖f x‖ₑ ^ p.toReal ∂μ := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp.out).ne' hp_top
  rw [eLpNorm_weightedTranslation_pow, eLpNorm_eq_lintegral_rpow_eNorm_toReal
    (zero_lt_one.trans_le hp.out).ne' hp_top]
  · rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
    refine lintegral_congr fun x ↦ ?_
    rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ofReal_norm,
      Complex.norm_real, Real.norm_of_nonneg (forwardWeightProd_pos a hω_pos m x).le,
      ENNReal.ofReal_rpow_of_pos (forwardWeightProd_pos a hω_pos m x)]
  · have hmeas_fw : Measurable (forwardWeightProd a ω m) := by
      simp only [forwardWeightProd_def]
      refine Finset.measurable_prod _ fun i _ ↦ hω_meas.comp (measurable_mul_const _)
    exact ((Complex.continuous_ofReal.measurable.comp hmeas_fw).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable f)

/-- Bochner $L^p$ integral identity for $T_{a,\omega}^m f$:
$\int \|(T_{a,\omega}^m f)(x)\|^p \, d\mu(x) = \int \omega_m(x)^p \|f(x)\|^p \, d\mu(x)$. -/
theorem integral_norm_rpow_weightedTranslation_pow_eq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsMulRightInvariant] {p : ℝ≥0∞} [Fact (1 ≤ p)] (a : G) (ω : G → ℝ)
    (hω_meas : Measurable ω) (hω_pos : ∀ x, 0 < ω x) (hω_bdd : MemLp ω ∞ μ)
    (m : ℕ) (f : Lp ℂ p μ) :
    ∫ x, ‖((weightedTranslation μ a ω hω_meas hω_pos hω_bdd ^ m) f) x‖ ^ p.toReal ∂μ =
      ∫ x, forwardWeightProd a ω m x ^ p.toReal * ‖f x‖ ^ p.toReal ∂μ := by
  have hmp : MeasurePreserving (fun x : G ↦ x * a ^ (-(m : ℤ))) μ μ := by
    have hdiv : (fun x : G ↦ x / a ^ m) = (fun x : G ↦ x * a ^ (-(m : ℤ))) := by
      ext x
      rw [div_eq_mul_inv, zpow_neg, zpow_natCast]
    simpa only [hdiv] using measurePreserving_div_right μ (a ^ m)
  let e : G ≃ᵐ G := MeasurableEquiv.mulRight (a ^ (-(m : ℤ)))
  have hmp' : MeasurePreserving e μ μ := hmp
  have hae :
      (fun x ↦ ‖((weightedTranslation μ a ω hω_meas hω_pos hω_bdd ^ m) f) x‖ ^ p.toReal) =ᵐ[μ]
      fun x ↦ forwardWeightProd a ω m (e x) ^ p.toReal * ‖f (e x)‖ ^ p.toReal := by
    filter_upwards [weightedTranslation_pow_ae μ a ω hω_meas hω_pos hω_bdd m f] with x hx
    simp only [e, MeasurableEquiv.coe_mulRight]
    rw [hx, ← Complex.ofReal_inv, inv_invBackwardWeightProd_eq_forwardWeightProd_mul_zpow, norm_mul,
      Real.mul_rpow (norm_nonneg _) (norm_nonneg _), Complex.norm_real,
      Real.norm_of_nonneg (forwardWeightProd_pos a hω_pos m _).le]
  exact (integral_congr_ae hae).trans
    (hmp'.integral_comp' fun y ↦ forwardWeightProd a ω m y ^ p.toReal * ‖f y‖ ^ p.toReal)

end WeightedTranslation

/-! ### Right-Haar inner regularity, compact-indicator density, and Chebyshev bounds -/

section HaarAndLpBounds

/-- The inversion pushforward $\mu.\mathrm{inv}$ of a right-invariant Borel Haar measure $\mu$ on a
topological group is a left Haar measure. -/
theorem isHaarMeasure_inv {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsMulRightInvariant]
    [IsFiniteMeasureOnCompacts μ] [Measure.IsOpenPosMeasure μ] :
    Measure.IsHaarMeasure μ.inv :=
  {}

/-- If the left Haar measure $\mu.\mathrm{inv}$ is inner regular by compacts on finite-measure
sets, then so is the right-invariant measure $\mu$. -/
theorem innerRegularCompactLTTop_of_isMulRightInvariant {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μ]
    [Measure.IsOpenPosMeasure μ] [μ.inv.InnerRegularCompactLTTop] :
    μ.InnerRegularCompactLTTop := by
  have _ : Measure.IsHaarMeasure μ.inv := isHaarMeasure_inv μ
  rw [← μ.inv_inv]
  exact Measure.InnerRegularCompactLTTop.map_of_continuous continuous_inv

/-- On a second-countable locally compact Hausdorff topological group, every Borel measure that is
finite on compact sets is inner regular by compacts on finite-measure sets. -/
theorem innerRegularCompactLTTop_of_secondCountable {G : Type*} [TopologicalSpace G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ] :
    μ.InnerRegularCompactLTTop := by
  have _ : TopologicalSpace.MetrizableSpace G :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable G
  have _ : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
  infer_instance

/-- Compactly supported simple functions are dense in $L^p(G, \mu)$ for $1 \le p < \infty$
whenever $\mu$ is inner regular by compacts on finite-measure sets. -/
theorem exists_compact_simple_approx_Lp {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.InnerRegularCompactLTTop] {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (f : Lp ℂ p μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (c : Fin n → ℂ) (K : Fin n → Set G) (g : Lp ℂ p μ),
      (∀ i, IsCompact (K i)) ∧ (∀ i, IsClosed (K i)) ∧
      ‖f - g‖ < ε ∧ (g : G → ℂ) =ᵐ[μ] fun x ↦ ∑ i, c i * (K i).indicator 1 x := by
  have hp_ne_zero : p ≠ 0 := (zero_lt_one.trans_le hp.out).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp_ne_zero hp_top
  obtain ⟨s_val, hs_mem, hs_dist⟩ := (Lp.simpleFunc.dense hp_top).exists_dist_lt f (half_pos hε)
  let s : Lp.simpleFunc ℂ p μ := ⟨s_val, hs_mem⟩
  have hfs : ‖f - (s : Lp ℂ p μ)‖ < ε / 2 := by
    rwa [dist_eq_norm] at hs_dist
  let φ : SimpleFunc G ℂ := Lp.simpleFunc.toSimpleFunc s
  have hφ_ae : ((s : Lp ℂ p μ) : G → ℂ) =ᵐ[μ] φ := (Lp.simpleFunc.toSimpleFunc_eq_toFun s).symm
  have hφ_mem : MemLp φ p μ := Lp.simpleFunc.memLp s
  let S : Finset ℂ := φ.range.erase 0
  let n : ℕ := S.card
  let e : Fin n ≃ S := S.equivFin.symm
  let c : Fin n → ℂ := fun i ↦ (e i).1
  have hc_ne : ∀ i, c i ≠ 0 := fun i ↦ (Finset.mem_erase.mp (e i).2).1
  let A : Fin n → Set G := fun i ↦ φ ⁻¹' {c i}
  have hA_meas : ∀ i, MeasurableSet (A i) := fun i ↦ φ.measurableSet_fiber (c i)
  have hA_fin : ∀ i, μ (A i) ≠ ∞ := fun i ↦
    (SimpleFunc.measure_preimage_lt_top_of_memLp hp_ne_zero hp_top φ hφ_mem (c i) (hc_ne i)).ne
  have hφ_eq : ∀ x, φ x = ∑ i : Fin n, c i * (A i).indicator 1 x := by
    intro x
    by_cases hx : φ x = 0
    · rw [hx]
      symm
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hxA : x ∉ A i := by
        simp only [A, Set.mem_preimage, Set.mem_singleton_iff, hx]
        exact (hc_ne i).symm
      simp [Set.indicator_of_notMem hxA]
    · have hxS : φ x ∈ S := Finset.mem_erase.mpr ⟨hx, SimpleFunc.mem_range_self φ x⟩
      let i₀ : Fin n := e.symm ⟨φ x, hxS⟩
      rw [Finset.sum_eq_single i₀]
      · have hci₀ : c i₀ = φ x := by simp [c, i₀]
        have hxAi₀ : x ∈ A i₀ := by simp [A, hci₀]
        simp [hci₀, Set.indicator_of_mem hxAi₀]
      · intro i _ hi
        have hci_ne : c i ≠ φ x := by
          intro h_eq
          apply hi
          apply e.injective
          ext
          simpa [c, i₀] using h_eq
        have hxAi : x ∉ A i := by simp [A, Ne.symm hci_ne]
        simp [Set.indicator_of_notMem hxAi]
      · intro hi
        exact absurd (Finset.mem_univ i₀) hi
  by_cases hn : n = 0
  · refine ⟨0, Fin.elim0, Fin.elim0, (0 : Lp ℂ p μ), fun i ↦ i.elim0, fun i ↦ i.elim0, ?_, ?_⟩
    · have hs0 : (s : Lp ℂ p μ) = 0 := by
        rw [Lp.ext_iff]
        filter_upwards [hφ_ae, Lp.coeFn_zero (E := ℂ) (p := p) (μ := μ)] with x hx0 hzero
        rw [hx0, hzero, Pi.zero_apply, hφ_eq]
        have hS0 : S = ∅ := Finset.card_eq_zero.mp hn
        simp [n, hS0]
      simpa [hs0] using hfs.trans (half_lt_self hε)
    · filter_upwards [Lp.coeFn_zero (E := ℂ) (p := p) (μ := μ)] with x hzero
      simpa using hzero
  · have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have _ : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    let δ : Fin n → ℝ := fun i ↦ ε / (2 * (n : ℝ) * (‖c i‖ + 1))
    have hδ_pos : ∀ i, 0 < δ i := fun i ↦ by
      have hden : 0 < 2 * (n : ℝ) * (‖c i‖ + 1) := by positivity
      exact div_pos hε hden
    have hK_ex : ∀ i, ∃ K : Set G,
        K ⊆ A i ∧ IsCompact K ∧ IsClosed K ∧ μ (A i \ K) < ENNReal.ofReal (δ i ^ p.toReal) := by
      intro i
      have hr : ENNReal.ofReal (δ i ^ p.toReal) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (hδ_pos i) _)).ne'
      exact (hA_meas i).exists_isCompact_isClosed_sdiff_lt (hA_fin i) hr
    choose K hKA hK_comp hK_closed hK_diff using hK_ex
    let ψ : G → ℂ := fun x ↦ ∑ i : Fin n, c i * (K i).indicator 1 x
    have hψ_mem : MemLp ψ p μ := by
      have hψ_eq : ψ = ∑ i : Fin n, fun x ↦ c i * (K i).indicator 1 x := by
        funext x
        simp [ψ]
      rw [hψ_eq]
      refine Finset.sum_induction _ (fun u ↦ MemLp u p μ) (fun _ _ ha hb ↦ ha.add hb)
        MemLp.zero fun i _ ↦ ?_
      have hK_fin : μ (K i) ≠ ∞ :=
        ((measure_mono (hKA i)).trans_lt (lt_top_iff_ne_top.mpr (hA_fin i))).ne
      exact (memLp_indicator_const p (hK_closed i).measurableSet.nullMeasurableSet (1 : ℂ)
        (Or.inr hK_fin)).const_mul (c i)
    let g : Lp ℂ p μ := hψ_mem.toLp ψ
    have hg_ae : (g : G → ℂ) =ᵐ[μ] ψ := MemLp.coeFn_toLp hψ_mem
    have hsg : ‖(s : Lp ℂ p μ) - g‖ < ε / 2 := by
      rw [Lp.norm_def]
      have hae_sub : (((s : Lp ℂ p μ) - g : Lp ℂ p μ) : G → ℂ) =ᵐ[μ] fun x ↦ φ x - ψ x := by
        filter_upwards [Lp.coeFn_sub (s : Lp ℂ p μ) g, hφ_ae, hg_ae] with x hx hsx hgx
        rw [hx, Pi.sub_apply, hsx, hgx]
      rw [eLpNorm_congr_ae hae_sub]
      have hpoint : (fun x ↦ φ x - ψ x) =
          fun x ↦ ∑ i : Fin n, c i * (A i \ K i).indicator (1 : G → ℂ) x := by
        funext x
        rw [hφ_eq]
        simp only [ψ, ← Finset.sum_sub_distrib, ← mul_sub, ← Pi.sub_apply,
          Set.indicator_sdiff (hKA _)]
      rw [hpoint]
      have hterm_le : ∀ i : Fin n,
          eLpNorm (fun x ↦ c i * (A i \ K i).indicator (1 : G → ℂ) x) p μ ≤
            ‖c i‖ₑ * ENNReal.ofReal (δ i) := by
        intro i
        have hdiff_meas : MeasurableSet (A i \ K i) :=
          (hA_meas i).diff (hK_closed i).measurableSet
        calc
          eLpNorm (fun x ↦ c i * (A i \ K i).indicator (1 : G → ℂ) x) p μ
            = ‖c i‖ₑ * eLpNorm ((A i \ K i).indicator fun _ ↦ (1 : ℂ)) p μ :=
              eLpNorm_const_smul (c i) _ p μ
          _ = ‖c i‖ₑ * (‖(1 : ℂ)‖ₑ * μ (A i \ K i) ^ (1 / p.toReal)) := by
              rw [eLpNorm_indicator_const hdiff_meas.nullMeasurableSet hp_ne_zero hp_top]
          _ = ‖c i‖ₑ * μ (A i \ K i) ^ (1 / p.toReal) := by simp
          _ ≤ ‖c i‖ₑ * ENNReal.ofReal (δ i ^ p.toReal) ^ (1 / p.toReal) := by
              gcongr
              exact (hK_diff i).le
          _ = ‖c i‖ₑ * ENNReal.ofReal (δ i) := by
              rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos (hδ_pos i) _),
                ← Real.rpow_mul (hδ_pos i).le, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
      have hsum_le : eLpNorm (fun x ↦ ∑ i : Fin n, c i * (A i \ K i).indicator (1 : G → ℂ) x) p μ ≤
          ∑ i : Fin n, ‖c i‖ₑ * ENNReal.ofReal (δ i) := by
        have hfn : (fun x ↦ ∑ i : Fin n, c i * (A i \ K i).indicator (1 : G → ℂ) x) =
            ∑ i : Fin n, fun x ↦ c i * (A i \ K i).indicator (1 : G → ℂ) x := by
          funext x
          simp
        rw [hfn]
        exact (eLpNorm_sum_le hp.out).trans (Finset.sum_le_sum fun i _ ↦ hterm_le i)
      have hsum_ne_top : (∑ i : Fin n, ‖c i‖ₑ * ENNReal.ofReal (δ i)) ≠ ∞ :=
        ENNReal.sum_ne_top.mpr fun i _ ↦ ENNReal.mul_ne_top eNorm_ne_top ENNReal.ofReal_ne_top
      calc
        (eLpNorm (fun x ↦ ∑ i : Fin n, c i * (A i \ K i).indicator (1 : G → ℂ) x) p μ).toReal
          ≤ (∑ i : Fin n, ‖c i‖ₑ * ENNReal.ofReal (δ i)).toReal :=
            ENNReal.toReal_mono hsum_ne_top hsum_le
        _ = ∑ i : Fin n, ‖c i‖ * δ i := by
            rw [ENNReal.toReal_sum fun i _ ↦ ENNReal.mul_ne_top eNorm_ne_top ENNReal.ofReal_ne_top]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [ENNReal.toReal_mul, toReal_eNorm, ENNReal.toReal_ofReal (hδ_pos i).le]
        _ < ∑ _i : Fin n, ε / (2 * (n : ℝ)) := by
            refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
            have hlt : ‖c i‖ / (‖c i‖ + 1) < 1 :=
              (div_lt_one (by positivity)).mpr (lt_add_one _)
            calc
              ‖c i‖ * δ i = (ε / (2 * (n : ℝ))) * (‖c i‖ / (‖c i‖ + 1)) := by
                simp only [δ]
                field_simp
              _ < (ε / (2 * (n : ℝ))) * 1 :=
                mul_lt_mul_of_pos_left hlt (div_pos hε (by positivity))
              _ = ε / (2 * (n : ℝ)) := mul_one _
        _ = ε / 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hn_pos.ne']
    refine ⟨n, c, K, g, hK_comp, hK_closed, ?_, hg_ae⟩
    calc
      ‖f - g‖ ≤ ‖f - (s : Lp ℂ p μ)‖ + ‖(s : Lp ℂ p μ) - g‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add hfs hsg
      _ = ε := add_halves ε

/-- Chebyshev $L^p$ measure bound: if $g \in L^p(G, \mu)$ ($1 \le p < \infty$) satisfies
$\|g\|_{L^p} < \delta^2$ with $\delta > 0$, then
$\mu(\{x \in G : \delta \le \|g(x)\|\}) < \delta^p$. -/
theorem measure_ge_lt_of_norm_Lp_lt {G : Type*} [MeasurableSpace G] {μ : Measure G}
    {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp_top : p ≠ ∞) (g : Lp ℂ p μ)
    {δ : ℝ} (hδ : 0 < δ) (hg : ‖g‖ < δ ^ 2) :
    μ {x | δ ≤ ‖g x‖} < ENNReal.ofReal (δ ^ p.toReal) := by
  have hp_ne_zero : p ≠ 0 := (zero_lt_one.trans_le hp.out).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp_ne_zero hp_top
  have hset : {x | δ ≤ ‖g x‖} = {x | ENNReal.ofReal δ ≤ ‖g x‖ₑ} := by
    ext x
    simp only [Set.mem_ofPred_eq, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)]
  have hcheb : ENNReal.ofReal δ ^ p.toReal * μ {x | δ ≤ ‖g x‖} ≤
      eLpNorm (g : G → ℂ) p μ ^ p.toReal := by
    rw [hset]
    exact mul_meas_ge_le_pow_eLpNorm' (μ := μ) hp_ne_zero hp_top (ENNReal.ofReal δ)
  have hnorm_eq : eLpNorm (g : G → ℂ) p μ = ENNReal.ofReal ‖g‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top g)]
  have hright : eLpNorm (g : G → ℂ) p μ ^ p.toReal <
      ENNReal.ofReal (δ ^ p.toReal) * ENNReal.ofReal (δ ^ p.toReal) := by
    rw [hnorm_eq, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg g) hp_pos.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hδ.le _),
      ← Real.rpow_add hδ, ← two_mul, Real.rpow_mul hδ.le, Real.rpow_two]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      (Real.rpow_lt_rpow (norm_nonneg g) hg hp_pos)
  rw [ENNReal.ofReal_rpow_of_pos hδ] at hcheb
  have hlt : ENNReal.ofReal (δ ^ p.toReal) * μ {x | δ ≤ ‖g x‖} <
      ENNReal.ofReal (δ ^ p.toReal) * ENNReal.ofReal (δ ^ p.toReal) :=
    hcheb.trans_lt hright
  have hc_pos : 0 < ENNReal.ofReal (δ ^ p.toReal) :=
    ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hδ _)
  exact (ENNReal.mul_lt_mul_iff_right hc_pos.ne' ENNReal.ofReal_ne_top).mp hlt

end HaarAndLpBounds

end Papers.arxiv_2506_04730
