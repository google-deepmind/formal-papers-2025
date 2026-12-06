module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiyoharu Kawana, "Landau theory for lattice
   higher gauge theory and Kramers-Wannier duality", arXiv:2507.06555 (v1),
   https://arxiv.org/abs/2507.06555. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2507_06555.LatticeComplex

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lattice Higher Gauge Theory and Higher-Form Global Symmetry

This module formalizes lattice abelian $p$-form higher gauge theories on the periodic hypercubic
lattice $\Lambda_D(L)$, including Wilson-surface operators, higher-form local gauge
transformations, the lattice Wilson action and partition functions for finite abelian groups $G$
and $\mathrm{U}(1)$, the $p = 0$ Ising reduction, and $p$-form global symmetry Ward identities.

## Main declarations

- `wilsonSurface`: Wilson-surface operator $W[C_p] = \prod_{c} U(c)^{C(c)}$ on $p$-chains.
- `wilsonSurface_surfaceSum_circle`: fundamental surface-plaquette relation
  $W[C_p]^* W[C_p + \mathrm{P}_p] = W[\mathrm{P}_p]$.
- `gaugeTransform`, `addGaugeTransform`: $p$-form local gauge transformations and $p = 0$ check.
- `wilsonSurface_gaugeTransform_of_bdry_eq_zero`: gauge invariance of closed Wilson surfaces.
- `wilsonAction`, `wilsonAction_eq_half_sum`, `wilsonAction_gaugeTransform`: lattice Wilson action
  and its gauge invariance.
- `finiteGaugeAction`, `finitePartitionFun`, `finiteExpectation`, `u1LinkMeasure`,
  `u1PartitionFun`: finite abelian and $\mathrm{U}(1)$ higher-gauge path integrals.
- `IsFlatCochain`, `wilsonAction_globalShift`, `finiteExpectation_wilsonSurface_eq_zero_of_flat`:
  $p$-form global symmetry transformations, $p$-form Ward identities, and $p = 0$ Ising reduction.

## Source correspondence

- Source: `arXiv_ver1.tex` (`arXiv:2507.06555v1`),
  Section 2.1 (lines 288–367),
  Section 2.2 (lines 368–432), Section 3.1 (Eq. (19), lines 547–554), and
  Section 5.1 (Eq. (123), lines 1966–1971).

## Formalization Notes

None in Section 2; the surface-sum identity $W[C_p]^* W[C_p + \mathrm{P}_p] = W[\mathrm{P}_p]$
holds unconditionally when $C_p + \mathrm{P}_p$ denotes chain addition and agrees with symmetric
difference precisely when $C_p + \mathrm{P}_p \in \Gamma_p$.
-/

public section

namespace Papers.arxiv_2507_06555

open Finset MeasureTheory

private lemma addChar_map_sum {ι G H : Type*} [AddCommMonoid G] [CommMonoid H]
    (χ : AddChar G H) (s : Finset ι) (f : ι → G) :
    χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, χ.map_add_eq_mul, ih]

private lemma zpow_finset_sum {ι H : Type*} [CommGroup H] (a : H)
    (s : Finset ι) (f : ι → ℤ) :
    a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx, zpow_add, ih]

section WilsonSurface

/-- Wilson-surface operator $W[C_p] = \prod_{c} U(c)^{C(c)}$ evaluated on an arbitrary $p$-chain
`C` with link variables `U : HypercubicCell D L p → H` in an abelian group `H`
(equations (2)–(6)). -/
def wilsonSurface {D L p : ℕ} [NeZero L] {H : Type*} [CommGroup H]
    (U : HypercubicCell D L p → H) (C : HypercubicCell D L p → ℤ) : H :=
  ∏ c : HypercubicCell D L p, U c ^ C c

lemma wilsonSurface_def {D L p : ℕ} [NeZero L] {H : Type*} [CommGroup H]
    (U : HypercubicCell D L p → H) (C : HypercubicCell D L p → ℤ) :
    wilsonSurface U C = ∏ c : HypercubicCell D L p, U c ^ C c := by rfl

@[simp]
lemma wilsonSurface_zero {D L p : ℕ} [NeZero L] {H : Type*} [CommGroup H]
    (U : HypercubicCell D L p → H) :
    wilsonSurface U 0 = 1 := by
  simp [wilsonSurface_def U]

/-- Orientation reversal $W[-C_p] = W[C_p]^{-1}$ (equation (3)). -/
@[simp]
lemma wilsonSurface_neg {D L p : ℕ} [NeZero L] {H : Type*} [CommGroup H]
    (U : HypercubicCell D L p → H) (C : HypercubicCell D L p → ℤ) :
    wilsonSurface U (-C) = (wilsonSurface U C)⁻¹ := by
  simp only [wilsonSurface_def U (-C), wilsonSurface_def U C,
    Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib]

/-- Composition rule $W[C_1 + C_2] = W[C_1] W[C_2]$ for Wilson-surface operators
(equation (10)). -/
@[simp]
lemma wilsonSurface_add {D L p : ℕ} [NeZero L] {H : Type*} [CommGroup H]
    (U : HypercubicCell D L p → H) (C₁ C₂ : HypercubicCell D L p → ℤ) :
    wilsonSurface U (C₁ + C₂) = wilsonSurface U C₁ * wilsonSurface U C₂ := by
  simp only [wilsonSurface_def U, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

lemma wilsonSurface_sub {D L p : ℕ} [NeZero L] {H : Type*} [CommGroup H]
    (U : HypercubicCell D L p → H) (C₁ C₂ : HypercubicCell D L p → ℤ) :
    wilsonSurface U (C₁ - C₂) = wilsonSurface U C₁ * (wilsonSurface U C₂)⁻¹ := by
  rw [sub_eq_add_neg, wilsonSurface_add U, wilsonSurface_neg U]

lemma wilsonSurface_neg_circle_coe {D L p : ℕ} [NeZero L]
    (U : HypercubicCell D L p → Circle) (C : HypercubicCell D L p → ℤ) :
    ((wilsonSurface U (-C) : Circle) : ℂ) = star ((wilsonSurface U C : Circle) : ℂ) := by
  rw [wilsonSurface_neg U C, Circle.coe_inv_eq_conj, Complex.star_def]

/-- Surface-plaquette factorization $W[C_p]^* W[C_p + \mathrm{P}_p] = W[\mathrm{P}_p]$
(equation (19)), which matches the combinatorial erasure-and-attachment operation whenever
$C_p + \mathrm{P}_p \in \Gamma_p$. -/
theorem wilsonSurface_surfaceSum_circle {D L p : ℕ} [NeZero L]
    (U : HypercubicCell D L p → Circle) (C : HypercubicCell D L p → ℤ)
    (P : OrientedPlaquette D L p) :
    star ((wilsonSurface U C : Circle) : ℂ) *
        ((wilsonSurface U (C + P.toChain) : Circle) : ℂ) =
      ((wilsonSurface U P.toChain : Circle) : ℂ) := by
  rw [← wilsonSurface_neg_circle_coe U C, ← Circle.coe_mul, ← wilsonSurface_add U]
  congr 2
  abel

/-- Pointwise multiplication of link configurations multiplies Wilson surfaces. -/
lemma wilsonSurface_mul {D L p : ℕ} [NeZero L] {H : Type*} [CommGroup H]
    (U₁ U₂ : HypercubicCell D L p → H) (C : HypercubicCell D L p → ℤ) :
    wilsonSurface (fun c ↦ U₁ c * U₂ c) C = wilsonSurface U₁ C * wilsonSurface U₂ C := by
  simp only [wilsonSurface_def _ C, mul_zpow, Finset.prod_mul_distrib]

/-- Explicit $\mathbb{Z}_N$ link variable $U_{L_p} = e^{2\pi i m / N}$ (equation (2), top). -/
lemma wilsonSurface_zmod_single {D L p N : ℕ} [NeZero L] [NeZero N]
    (m : HypercubicCell D L p → ZMod N) (c : HypercubicCell D L p) :
    ((wilsonSurface (fun x ↦ ZMod.toCircle (m x)) (Pi.single c 1) : Circle) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * (m c).val / N) := by
  rw [wilsonSurface_def (fun x ↦ ZMod.toCircle (m x)), Finset.prod_eq_single c]
  · simp [ZMod.toCircle_apply]
  · intro x _ hne
    simp [Pi.single_eq_of_ne hne]
  · intro hnot
    exact absurd (mem_univ _) hnot

/-- Explicit $\mathrm{U}(1)$ link variable $U_{L_p} = e^{i\theta}$ on `AddCircle (2 * π)`
(equation (2), bottom). -/
lemma wilsonSurface_u1_single {D L p : ℕ} [NeZero L]
    (θ : HypercubicCell D L p → ℝ) (c : HypercubicCell D L p) :
    ((wilsonSurface (fun x ↦ AddCircle.toCircle_addChar (T := 2 * Real.pi) (θ x))
        (Pi.single c 1) : Circle) : ℂ) =
      Complex.exp (Complex.I * θ c) := by
  rw [wilsonSurface_def, Finset.prod_eq_single c]
  · simp only [Pi.single_eq_same, zpow_one]
    change ((AddCircle.toCircle (θ c : AddCircle (2 * Real.pi)) : Circle) : ℂ) = _
    rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
    congr 1
    push_cast
    have hpi : (2 * Real.pi : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    field_simp
  · intro x _ hne
    simp [Pi.single_eq_of_ne hne]
  · intro hnot
    exact absurd (mem_univ _) hnot

/-- A Wilson surface evaluated through an additive character `χ : AddChar G H` equals `χ` applied
to the linear pairing $\sum_c C(c) \bullet \theta(c)$. -/
theorem wilsonSurface_addChar {D L p : ℕ} [NeZero L] {G H : Type*} [AddCommGroup G]
    [CommGroup H] (χ : AddChar G H) (θ : HypercubicCell D L p → G)
    (C : HypercubicCell D L p → ℤ) :
    wilsonSurface (fun c ↦ χ (θ c)) C = χ (∑ c : HypercubicCell D L p, C c • θ c) := by
  rw [wilsonSurface_def _ C, addChar_map_sum]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  rw [← χ.map_zsmul_eq_zpow]

/-- On an oriented $p$-plaquette `plaquette c₁`, `wilsonSurface` of `χ ∘ θ` equals
`χ (cobdry θ c₁)`. -/
theorem wilsonSurface_addChar_plaquette {D L p : ℕ} [NeZero L] {G H : Type*} [AddCommGroup G]
    [CommGroup H] (χ : AddChar G H) (θ : HypercubicCell D L p → G)
    (c₁ : HypercubicCell D L (p + 1)) :
    wilsonSurface (fun c₀ ↦ χ (θ c₀)) (plaquette c₁) = χ (cobdry θ c₁) := by
  rw [wilsonSurface_addChar, plaquette_sum_smul]

end WilsonSurface

section GaugeTransformation

/-- Higher-form local gauge transformation of $(p+1)$-link variables by a $p$-link gauge
parameter `g` (equation (4)). -/
def gaugeTransform {D L p : ℕ} [NeZero L] {H : Type*} [CommGroup H]
    (g : HypercubicCell D L p → H) (U : HypercubicCell D L (p + 1) → H)
    (c₁ : HypercubicCell D L (p + 1)) : H :=
  U c₁ * ∏ c₀ : HypercubicCell D L p, g c₀ ^ inc c₁ c₀

lemma gaugeTransform_def {D L p : ℕ} [NeZero L] {H : Type*} [CommGroup H]
    (g : HypercubicCell D L p → H) (U : HypercubicCell D L (p + 1) → H)
    (c₁ : HypercubicCell D L (p + 1)) :
    gaugeTransform g U c₁ = U c₁ * ∏ c₀ : HypercubicCell D L p, g c₀ ^ inc c₁ c₀ := by rfl

/-- Additive gauge transformation $\theta \mapsto \theta + \nabla g$ on $(p+1)$-cochains. -/
def addGaugeTransform {D L p : ℕ} [NeZero L] {G : Type*} [AddCommGroup G]
    (g : HypercubicCell D L p → G) (θ : HypercubicCell D L (p + 1) → G) :
    HypercubicCell D L (p + 1) → G :=
  θ + cobdry g

lemma addGaugeTransform_def {D L p : ℕ} [NeZero L] {G : Type*} [AddCommGroup G]
    (g : HypercubicCell D L p → G) (θ : HypercubicCell D L (p + 1) → G) :
    addGaugeTransform g θ = θ + cobdry g := by rfl

lemma addGaugeTransform_compat {D L p : ℕ} [NeZero L] {G H : Type*} [AddCommGroup G]
    [CommGroup H] (χ : AddChar G H) (g : HypercubicCell D L p → G)
    (θ : HypercubicCell D L (p + 1) → G) (c₁ : HypercubicCell D L (p + 1)) :
    χ (addGaugeTransform g θ c₁) =
      gaugeTransform (fun c₀ ↦ χ (g c₀)) (fun c ↦ χ (θ c)) c₁ := by
  simp only [addGaugeTransform_def g, Pi.add_apply, gaugeTransform_def, cobdry_apply]
  rw [χ.map_add_eq_mul, addChar_map_sum]
  congr 1
  refine Finset.prod_congr rfl fun c₀ _ ↦ ?_
  rw [χ.map_zsmul_eq_zpow]

private lemma cobdry_zero_cell_eq {D L : ℕ} [NeZero L] {G : Type*} [AddCommGroup G]
    (g : HypercubicCell D L 0 → G) (x : Fin D → ZMod L) (μ : Fin D)
    (hcard : ({μ} : Finset (Fin D)).card = 1) :
    cobdry g ⟨x, {μ}, hcard⟩ =
      g ⟨x, ∅, Finset.card_empty⟩ - g ⟨x + unitVec D L μ, ∅, Finset.card_empty⟩ := by
  rw [cobdry_apply]
  have hterm : ∀ c₀ : HypercubicCell D L 0,
      inc ⟨x, {μ}, hcard⟩ c₀ • g c₀ =
        ((if c₀.pos = x then (1 : ℤ) else 0) -
          (if c₀.pos = x + unitVec D L μ then 1 else 0)) • g c₀ := by
    intro c₀
    have hc0 : c₀.dirs = ∅ := Finset.card_eq_zero.mp c₀.card_eq
    have hmem : μ ∈ ({μ} : Finset (Fin D)) := Finset.mem_singleton_self μ
    have herase : c₀.dirs = ({μ} : Finset (Fin D)).erase μ := by simp [hc0]
    rw [inc_eq_of_mem_erase ⟨x, {μ}, hcard⟩ c₀ hmem herase]
    have hrank : dirRank ({μ} : Finset (Fin D)) μ = 0 := by
      simp [dirRank_def, Finset.filter_singleton]
    rw [hrank, pow_zero, one_mul]
  simp_rw [hterm, sub_smul, Finset.sum_sub_distrib]
  have hpick : ∀ y : Fin D → ZMod L,
      (∑ c₀ : HypercubicCell D L 0, (if c₀.pos = y then (1 : ℤ) else 0) • g c₀) =
        g ⟨y, ∅, Finset.card_empty⟩ := by
    intro y
    rw [Finset.sum_eq_single ⟨y, ∅, Finset.card_empty⟩]
    · simp
    · intro c₀ _ hne
      have hp : c₀.pos ≠ y := fun h ↦
        hne (HypercubicCell.ext h (Finset.card_eq_zero.mp c₀.card_eq))
      simp [hp]
    · intro hnot; exact absurd (mem_univ _) hnot
  rw [hpick x, hpick (x + unitVec D L μ)]

/-- For $p = 1$, the general higher-form gauge transformation reproduces the ordinary lattice gauge
transformation $U_\mu(x) \mapsto g(x) U_\mu(x) g(x + e_\mu)^{-1}$ (equation (5)). -/
theorem gaugeTransform_one_apply {D L : ℕ} [NeZero L] {H : Type*} [CommGroup H]
    (g : HypercubicCell D L 0 → H) (U : HypercubicCell D L 1 → H)
    (x : Fin D → ZMod L) (μ : Fin D) (hcard : ({μ} : Finset (Fin D)).card = 1) :
    gaugeTransform g U ⟨x, {μ}, hcard⟩ =
      U ⟨x, {μ}, hcard⟩ * g ⟨x, ∅, Finset.card_empty⟩ *
        (g ⟨x + unitVec D L μ, ∅, Finset.card_empty⟩)⁻¹ := by
  rw [gaugeTransform_def]
  have hprod : ∏ c₀ : HypercubicCell D L 0, g c₀ ^ inc ⟨x, {μ}, hcard⟩ c₀ =
      g ⟨x, ∅, Finset.card_empty⟩ * (g ⟨x + unitVec D L μ, ∅, Finset.card_empty⟩)⁻¹ := by
    have hterm : ∀ c₀ : HypercubicCell D L 0,
        g c₀ ^ inc ⟨x, {μ}, hcard⟩ c₀ =
          g c₀ ^ (if c₀.pos = x then (1 : ℤ) else 0) *
            (g c₀ ^ (if c₀.pos = x + unitVec D L μ then (1 : ℤ) else 0))⁻¹ := by
      intro c₀
      have hc0 : c₀.dirs = ∅ := Finset.card_eq_zero.mp c₀.card_eq
      have hmem : μ ∈ ({μ} : Finset (Fin D)) := Finset.mem_singleton_self μ
      have herase : c₀.dirs = ({μ} : Finset (Fin D)).erase μ := by simp [hc0]
      rw [inc_eq_of_mem_erase ⟨x, {μ}, hcard⟩ c₀ hmem herase]
      have hrank : dirRank ({μ} : Finset (Fin D)) μ = 0 := by
        simp [dirRank_def, Finset.filter_singleton]
      rw [hrank, pow_zero, one_mul]
      change g c₀ ^ ((if c₀.pos = x then (1 : ℤ) else 0) -
          if c₀.pos = x + unitVec D L μ then (1 : ℤ) else 0) = _
      rw [zpow_sub]
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
    have hpick : ∀ y : Fin D → ZMod L,
        (∏ c₀ : HypercubicCell D L 0, g c₀ ^ (if c₀.pos = y then (1 : ℤ) else 0)) =
          g ⟨y, ∅, Finset.card_empty⟩ := by
      intro y
      rw [Finset.prod_eq_single ⟨y, ∅, Finset.card_empty⟩]
      · simp
      · intro c₀ _ hne
        have hp : c₀.pos ≠ y := fun h ↦
          hne (HypercubicCell.ext h (Finset.card_eq_zero.mp c₀.card_eq))
        simp [hp]
      · intro hnot; exact absurd (mem_univ _) hnot
    rw [hpick x, hpick (x + unitVec D L μ)]
  rw [hprod, mul_assoc]

/-- Gauge invariance of Wilson-surface operators on every closed $(p+1)$-chain `C` with
$\Delta C = 0$ (equation (6)). -/
theorem wilsonSurface_gaugeTransform_of_bdry_eq_zero {D L p : ℕ} [NeZero L] {H : Type*}
    [CommGroup H] (g : HypercubicCell D L p → H) (U : HypercubicCell D L (p + 1) → H)
    {C : HypercubicCell D L (p + 1) → ℤ} (hC : bdry C = 0) :
    wilsonSurface (gaugeTransform g U) C = wilsonSurface U C := by
  simp only [wilsonSurface_def _ C, gaugeTransform_def g U, mul_zpow, Finset.prod_mul_distrib]
  have htriv : ∏ c₁ : HypercubicCell D L (p + 1),
      (∏ c₀ : HypercubicCell D L p, g c₀ ^ inc c₁ c₀) ^ C c₁ = 1 := by
    simp_rw [← Finset.prod_zpow, ← zpow_mul]
    rw [Finset.prod_comm]
    refine Finset.prod_eq_one fun c₀ _ ↦ ?_
    have hpow : ∑ c₁ : HypercubicCell D L (p + 1), inc c₁ c₀ * C c₁ = 0 := by
      have h0 := congrFun hC c₀
      rw [bdry_apply, Pi.zero_apply] at h0
      simpa [mul_comm] using h0
    rw [← zpow_finset_sum, hpow, zpow_zero]
  rw [htriv, mul_one]

/-- Gauge invariance of every $(p+1)$-plaquette Wilson surface. -/
theorem wilsonSurface_gaugeTransform_plaquette {D L p : ℕ} [NeZero L] {H : Type*} [CommGroup H]
    (g : HypercubicCell D L p → H) (U : HypercubicCell D L (p + 1) → H)
    (c₂ : HypercubicCell D L (p + 2)) :
    wilsonSurface (gaugeTransform g U) (plaquette c₂) = wilsonSurface U (plaquette c₂) := by
  rw [plaquette_def]
  exact wilsonSurface_gaugeTransform_of_bdry_eq_zero g U (bdry_bdry_eq_zero (Pi.single c₂ 1))

/-- Additive coboundary gauge invariance: $\nabla(\theta + \nabla g) = \nabla \theta$. -/
@[simp]
theorem cobdry_addGaugeTransform {D L p : ℕ} [NeZero L] {G : Type*} [AddCommGroup G]
    (g : HypercubicCell D L p → G) (θ : HypercubicCell D L (p + 1) → G) :
    cobdry (addGaugeTransform g θ) = cobdry θ := by
  rw [addGaugeTransform_def g, map_add, cobdry_cobdry_eq_zero, add_zero]

end GaugeTransformation

section ActionsAndPartitionFunctions

/-- Euclidean lattice Wilson action $S_{\mathrm{E}} = \beta \sum_{\mathrm{P}_p}
\left[1 - \frac{1}{2}(W[\mathrm{P}_p] + W[\mathrm{P}_p^{-1}])\right]$
for `Circle`-valued $p$-link variables (equation (7)). -/
noncomputable def wilsonAction {D L p : ℕ} [NeZero L] (β : ℝ)
    (U : HypercubicCell D L p → Circle) : ℝ :=
  β * ∑ c₁ : HypercubicCell D L (p + 1),
    (1 - ((wilsonSurface U (plaquette c₁) : Circle) : ℂ).re)

lemma wilsonAction_def {D L p : ℕ} [NeZero L] (β : ℝ)
    (U : HypercubicCell D L p → Circle) :
    wilsonAction β U =
      β * ∑ c₁ : HypercubicCell D L (p + 1),
        (1 - ((wilsonSurface U (plaquette c₁) : Circle) : ℂ).re) := by rfl

/-- Exact complex-conjugate form of the lattice Wilson action (equation (7)). -/
theorem wilsonAction_eq_half_sum {D L p : ℕ} [NeZero L] (β : ℝ)
    (U : HypercubicCell D L p → Circle) :
    (wilsonAction β U : ℂ) =
      (β : ℂ) * ∑ c₁ : HypercubicCell D L (p + 1),
        (1 - (1 / 2 : ℂ) *
          (((wilsonSurface U (plaquette c₁) : Circle) : ℂ) +
            ((wilsonSurface U (-plaquette c₁) : Circle) : ℂ))) := by
  rw [wilsonAction_def β U]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
  rw [wilsonSurface_neg_circle_coe, Complex.star_def, Complex.add_conj]
  push_cast
  ring

/-- The lattice Wilson action is non-negative when `0 ≤ β`. -/
theorem wilsonAction_nonneg {D L p : ℕ} [NeZero L] {β : ℝ} (hβ : 0 ≤ β)
    (U : HypercubicCell D L p → Circle) :
    0 ≤ wilsonAction β U := by
  rw [wilsonAction_def]
  refine mul_nonneg hβ (Finset.sum_nonneg fun c₁ _ ↦ ?_)
  have hre : ((wilsonSurface U (plaquette c₁) : Circle) : ℂ).re ≤ 1 := by
    calc ((wilsonSurface U (plaquette c₁) : Circle) : ℂ).re
        ≤ ‖((wilsonSurface U (plaquette c₁) : Circle) : ℂ)‖ := Complex.re_le_norm _
      _ = 1 := Circle.norm_coe _
  linarith

/-- Gauge invariance of the lattice Wilson action under $p$-form local gauge transformations
on $(p+1)$-link variables. -/
theorem wilsonAction_gaugeTransform {D L p : ℕ} [NeZero L] (β : ℝ)
    (g : HypercubicCell D L p → Circle) (U : HypercubicCell D L (p + 1) → Circle) :
    wilsonAction β (gaugeTransform g U) = wilsonAction β U := by
  simp only [wilsonAction_def β, wilsonSurface_gaugeTransform_plaquette g U]

/-- General gauge-invariant lattice higher-gauge action
$S^{(p)} = \beta \sum_{L_{p+1}} F(\nabla \theta(L_{p+1}))$ (equation (123)). -/
noncomputable def finiteGaugeAction {D L p : ℕ} [NeZero L] {G : Type*} [AddCommGroup G]
    (β : ℝ) (F : G → ℝ) (θ : HypercubicCell D L p → G) : ℝ :=
  β * ∑ c₁ : HypercubicCell D L (p + 1), F (cobdry θ c₁)

lemma finiteGaugeAction_def {D L p : ℕ} [NeZero L] {G : Type*} [AddCommGroup G]
    (β : ℝ) (F : G → ℝ) (θ : HypercubicCell D L p → G) :
    finiteGaugeAction β F θ = β * ∑ c₁ : HypercubicCell D L (p + 1), F (cobdry θ c₁) := by rfl

/-- Gauge invariance of `finiteGaugeAction` under additive local gauge transformations. -/
@[simp]
theorem finiteGaugeAction_addGaugeTransform {D L p : ℕ} [NeZero L] {G : Type*} [AddCommGroup G]
    (β : ℝ) (F : G → ℝ) (g : HypercubicCell D L p → G)
    (θ : HypercubicCell D L (p + 1) → G) :
    finiteGaugeAction β F (addGaugeTransform g θ) = finiteGaugeAction β F θ := by
  simp only [finiteGaugeAction_def, cobdry_addGaugeTransform g]

/-- Matching the Wilson action `wilsonAction` with `finiteGaugeAction` for
$F(g) = 1 - \mathrm{Re}\,\chi(g)$. -/
theorem finiteGaugeAction_eq_wilsonAction {D L p : ℕ} [NeZero L] {G : Type*} [AddCommGroup G]
    (χ : AddChar G Circle) (β : ℝ) (θ : HypercubicCell D L p → G) :
    finiteGaugeAction β (fun a ↦ 1 - ((χ a : Circle) : ℂ).re) θ =
      wilsonAction β (fun c₀ ↦ χ (θ c₀)) := by
  simp only [finiteGaugeAction_def, wilsonAction_def, wilsonSurface_addChar_plaquette]

/-- At $p = 0$, the lattice higher gauge action reduces to the nearest-neighbor Ising/spin
model over directed 1-links $(x, \mu)$ (line 356). -/
theorem finiteGaugeAction_zero_eq_ising {D L : ℕ} [NeZero L] {G : Type*} [AddCommGroup G]
    (β : ℝ) (F : G → ℝ) (θ : HypercubicCell D L 0 → G) :
    finiteGaugeAction β F θ =
      β * ∑ c₁ : HypercubicCell D L 1,
        F (∑ μ ∈ c₁.dirs,
          (θ ⟨c₁.pos, ∅, Finset.card_empty⟩ -
            θ ⟨c₁.pos + unitVec D L μ, ∅, Finset.card_empty⟩)) := by
  rw [finiteGaugeAction_def]
  congr 1
  refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
  rcases Finset.card_eq_one.mp c₁.card_eq with ⟨μ, hμ⟩
  have hc₁ : c₁ = ⟨c₁.pos, {μ}, by rw [← hμ]; exact c₁.card_eq⟩ := by
    ext : 1 <;> simp [hμ]
  conv_lhs => rw [hc₁, cobdry_zero_cell_eq]
  rw [hμ, Finset.sum_singleton]

/-- Normalized partition function $Z_G^{(p)}(\beta)$ for a finite abelian gauge group `G`
(equation (8), top, and equation (123)). -/
noncomputable def finitePartitionFun (D L p : ℕ) [NeZero L] (G : Type*) [AddCommGroup G]
    [Fintype G] (β : ℝ) (F : G → ℝ) : ℝ :=
  (Fintype.card G : ℝ)⁻¹ ^ Fintype.card (HypercubicCell D L p) *
    ∑ θ : HypercubicCell D L p → G, Real.exp (-finiteGaugeAction β F θ)

lemma finitePartitionFun_def (D L p : ℕ) [NeZero L] (G : Type*) [AddCommGroup G] [Fintype G]
    (β : ℝ) (F : G → ℝ) :
    finitePartitionFun D L p G β F =
      (Fintype.card G : ℝ)⁻¹ ^ Fintype.card (HypercubicCell D L p) *
        ∑ θ : HypercubicCell D L p → G, Real.exp (-finiteGaugeAction β F θ) := by rfl

/-- Positivity of the finite-abelian lattice partition function. -/
theorem finitePartitionFun_pos (D L p : ℕ) [NeZero L] (G : Type*) [AddCommGroup G] [Fintype G]
    (β : ℝ) (F : G → ℝ) :
    0 < finitePartitionFun D L p G β F := by
  rw [finitePartitionFun_def]
  have hcard : 0 < (Fintype.card G : ℝ) := by positivity
  have hexp : 0 < ∑ θ : HypercubicCell D L p → G, Real.exp (-finiteGaugeAction β F θ) :=
    Finset.sum_pos (fun θ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  positivity

/-- Normalized complex expectation value $\langle \mathcal{O} \rangle$ in the finite abelian
lattice higher gauge theory. -/
noncomputable def finiteExpectation (D L p : ℕ) [NeZero L] (G : Type*) [AddCommGroup G]
    [Fintype G] (β : ℝ) (F : G → ℝ) (O : (HypercubicCell D L p → G) → ℂ) : ℂ :=
  (((Fintype.card G : ℝ)⁻¹ ^ Fintype.card (HypercubicCell D L p) : ℂ) *
    ∑ θ : HypercubicCell D L p → G, (Real.exp (-finiteGaugeAction β F θ) : ℂ) * O θ) /
    (finitePartitionFun D L p G β F : ℂ)

lemma finiteExpectation_def (D L p : ℕ) [NeZero L] (G : Type*) [AddCommGroup G] [Fintype G]
    (β : ℝ) (F : G → ℝ) (O : (HypercubicCell D L p → G) → ℂ) :
    finiteExpectation D L p G β F O =
      (((Fintype.card G : ℝ)⁻¹ ^ Fintype.card (HypercubicCell D L p) : ℂ) *
        ∑ θ : HypercubicCell D L p → G, (Real.exp (-finiteGaugeAction β F θ) : ℂ) * O θ) /
        (finitePartitionFun D L p G β F : ℂ) := by rfl

/-- Normalized Haar product measure $\prod_{L_p} \frac{1}{2\pi}\int_{-\pi}^{\pi} d\theta_{L_p}$
on $\mathrm{U}(1) \cong \mathbb{R}/2\pi\mathbb{Z}$ link configurations (equation (8), bottom). -/
noncomputable def u1LinkMeasure (D L p : ℕ) [NeZero L] :
    Measure (HypercubicCell D L p → AddCircle (2 * Real.pi)) :=
  Measure.pi fun _ ↦ @AddCircle.haarAddCircle (2 * Real.pi) ⟨by positivity⟩

lemma u1LinkMeasure_def (D L p : ℕ) [NeZero L] :
    u1LinkMeasure D L p =
      Measure.pi fun _ ↦ @AddCircle.haarAddCircle (2 * Real.pi) ⟨by positivity⟩ := by rfl

instance instIsProbabilityMeasureU1LinkMeasure (D L p : ℕ) [NeZero L] :
    IsProbabilityMeasure (u1LinkMeasure D L p) := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  rw [u1LinkMeasure_def]
  infer_instance

instance instIsAddLeftInvariantU1LinkMeasure (D L p : ℕ) [NeZero L] :
    (u1LinkMeasure D L p).IsAddLeftInvariant := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  rw [u1LinkMeasure_def]
  infer_instance

/-- Partition function $Z_{\mathrm{U}(1)}^{(p)}(\beta)$ of compact $\mathrm{U}(1)$ $p$-form
lattice gauge theory (equation (8), bottom). -/
noncomputable def u1PartitionFun (D L p : ℕ) [NeZero L] (β : ℝ)
    (F : AddCircle (2 * Real.pi) → ℝ) : ℝ :=
  ∫ θ, Real.exp (-finiteGaugeAction β F θ) ∂(u1LinkMeasure D L p)

lemma u1PartitionFun_def (D L p : ℕ) [NeZero L] (β : ℝ)
    (F : AddCircle (2 * Real.pi) → ℝ) :
    u1PartitionFun D L p β F =
      ∫ θ, Real.exp (-finiteGaugeAction β F θ) ∂(u1LinkMeasure D L p) := by rfl

/-- Positivity of the $\mathrm{U}(1)$ lattice partition function for continuous action density
`F`. -/
theorem u1PartitionFun_pos (D L p : ℕ) [NeZero L] (β : ℝ)
    {F : AddCircle (2 * Real.pi) → ℝ} (hF : Continuous F) :
    0 < u1PartitionFun D L p β F := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have hcont_act : Continuous (fun θ : HypercubicCell D L p → AddCircle (2 * Real.pi) ↦
      Real.exp (-finiteGaugeAction β F θ)) := by
    simp only [finiteGaugeAction_def, cobdry_apply]
    fun_prop
  obtain ⟨θ₀, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont_act.continuousOn
  have hpos_min : 0 < Real.exp (-finiteGaugeAction β F θ₀) := Real.exp_pos _
  have hint : Integrable (fun θ ↦ Real.exp (-finiteGaugeAction β F θ)) (u1LinkMeasure D L p) :=
    integrableOn_univ.mp (hcont_act.continuousOn.integrableOn_compact isCompact_univ)
  have hle : (∫ _ : HypercubicCell D L p → AddCircle (2 * Real.pi),
        Real.exp (-finiteGaugeAction β F θ₀) ∂(u1LinkMeasure D L p)) ≤
      u1PartitionFun D L p β F := by
    rw [u1PartitionFun_def]
    exact integral_mono (integrable_const _) hint fun θ ↦ hmin (Set.mem_univ θ)
  have hconst : (∫ _ : HypercubicCell D L p → AddCircle (2 * Real.pi),
      Real.exp (-finiteGaugeAction β F θ₀) ∂(u1LinkMeasure D L p)) =
      Real.exp (-finiteGaugeAction β F θ₀) := by simp
  linarith

/-- Normalized expectation value $\langle \mathcal{O} \rangle$ in compact $\mathrm{U}(1)$
lattice higher gauge theory. -/
noncomputable def u1Expectation (D L p : ℕ) [NeZero L] (β : ℝ)
    (F : AddCircle (2 * Real.pi) → ℝ)
    (O : (HypercubicCell D L p → AddCircle (2 * Real.pi)) → ℂ) : ℂ :=
  (∫ θ, (Real.exp (-finiteGaugeAction β F θ) : ℂ) * O θ ∂(u1LinkMeasure D L p)) /
    (u1PartitionFun D L p β F : ℂ)

lemma u1Expectation_def (D L p : ℕ) [NeZero L] (β : ℝ) (F : AddCircle (2 * Real.pi) → ℝ)
    (O : (HypercubicCell D L p → AddCircle (2 * Real.pi)) → ℂ) :
    u1Expectation D L p β F O =
      (∫ θ, (Real.exp (-finiteGaugeAction β F θ) : ℂ) * O θ ∂(u1LinkMeasure D L p)) /
        (u1PartitionFun D L p β F : ℂ) := by rfl

end ActionsAndPartitionFunctions

section GlobalSymmetry

/-- A $p$-cochain `Λ` is locally flat (closed) when its Wilson surface vanishes trivially on every
$p$-plaquette (lines 401, 422). -/
def IsFlatCochain {D L p : ℕ} [NeZero L] {H : Type*} [CommGroup H]
    (Λ : HypercubicCell D L p → H) : Prop :=
  ∀ c₁ : HypercubicCell D L (p + 1), wilsonSurface Λ (plaquette c₁) = 1

lemma isFlatCochain_iff {D L p : ℕ} [NeZero L] {H : Type*} [CommGroup H]
    (Λ : HypercubicCell D L p → H) :
    IsFlatCochain Λ ↔ ∀ c₁ : HypercubicCell D L (p + 1), wilsonSurface Λ (plaquette c₁) = 1 := by
  rfl

/-- Every additive cocycle $\nabla \Lambda = 0$ induces a locally flat multiplicative shift
via any character $\chi$. -/
lemma isFlatCochain_of_cobdry_eq_zero {D L p : ℕ} [NeZero L] {G H : Type*} [AddCommGroup G]
    [CommGroup H] (χ : AddChar G H) {Λ : HypercubicCell D L p → G} (hΛ : cobdry Λ = 0) :
    IsFlatCochain fun c ↦ χ (Λ c) := by
  intro c₁
  rw [wilsonSurface_addChar_plaquette, hΛ, Pi.zero_apply, χ.map_zero_eq_one]

/-- Multiplicative $p$-form global transformation $U(c) \mapsto \Lambda(c) U(c)$
(equation (9)). -/
def globalShift {D L p : ℕ} {H : Type*} [CommGroup H]
    (Λ U : HypercubicCell D L p → H) (c : HypercubicCell D L p) : H :=
  Λ c * U c

lemma globalShift_def {D L p : ℕ} {H : Type*} [CommGroup H]
    (Λ U : HypercubicCell D L p → H) (c : HypercubicCell D L p) :
    globalShift Λ U c = Λ c * U c := by rfl

/-- Transformation law of the Wilson-surface operator under a $p$-form global shift:
$W[C_p] \mapsto g(C_p) W[C_p]$ (equation (9)). -/
theorem wilsonSurface_globalShift {D L p : ℕ} [NeZero L] {H : Type*} [CommGroup H]
    (Λ U : HypercubicCell D L p → H) (C : HypercubicCell D L p → ℤ) :
    wilsonSurface (globalShift Λ U) C = wilsonSurface Λ C * wilsonSurface U C :=
  wilsonSurface_mul Λ U C

/-- Multiplicativity of the symmetry factor $g(C_1 + C_2) = g(C_1) g(C_2)$ (equation (10)). -/
theorem globalFactor_add {D L p : ℕ} [NeZero L] {H : Type*} [CommGroup H]
    (Λ : HypercubicCell D L p → H) (C₁ C₂ : HypercubicCell D L p → ℤ) :
    wilsonSurface Λ (C₁ + C₂) = wilsonSurface Λ C₁ * wilsonSurface Λ C₂ :=
  wilsonSurface_add Λ C₁ C₂

/-- Locally flat $p$-form shifts leave the lattice Wilson action invariant. -/
theorem wilsonAction_globalShift {D L p : ℕ} [NeZero L] (β : ℝ)
    {Λ : HypercubicCell D L p → Circle} (hΛ : IsFlatCochain Λ)
    (U : HypercubicCell D L p → Circle) :
    wilsonAction β (globalShift Λ U) = wilsonAction β U := by
  rw [wilsonAction_def β (globalShift Λ U), wilsonAction_def β U]
  refine congrArg (β * ·) (Finset.sum_congr rfl fun c₁ _ ↦ ?_)
  rw [wilsonSurface_globalShift, hΛ c₁, one_mul]

/-- Closed additive $p$-cochains $\nabla \Lambda = 0$ leave `finiteGaugeAction` invariant. -/
@[simp]
theorem finiteGaugeAction_add_of_cobdry_eq_zero {D L p : ℕ} [NeZero L] {G : Type*}
    [AddCommGroup G] (β : ℝ) (F : G → ℝ) (θ : HypercubicCell D L p → G)
    {Λ : HypercubicCell D L p → G} (hΛ : cobdry Λ = 0) :
    finiteGaugeAction β F (θ + Λ) = finiteGaugeAction β F θ := by
  simp only [finiteGaugeAction_def, map_add, hΛ, Pi.add_apply, Pi.zero_apply, add_zero]

/-- $p$-form global Ward identity for finite abelian lattice gauge theory: shifting the path
integral by a flat $p$-cochain $\Lambda$ ($\nabla \Lambda = 0$) scales $\langle W[C_p] \rangle$
by $\chi(\sum_c C(c)\Lambda(c))$ (equations (9) and (12)). -/
theorem finiteExpectation_wilsonSurface_add_of_cobdry_eq_zero {D L p : ℕ} [NeZero L]
    {G : Type*} [AddCommGroup G] [Fintype G] (β : ℝ) (F : G → ℝ)
    (χ : AddChar G Circle) (C : HypercubicCell D L p → ℤ)
    {Λ : HypercubicCell D L p → G} (hΛ : cobdry Λ = 0) :
    ((χ (∑ c, C c • Λ c) : Circle) : ℂ) *
        finiteExpectation D L p G β F
          (fun θ ↦ ((wilsonSurface (fun c ↦ χ (θ c)) C : Circle) : ℂ)) =
      finiteExpectation D L p G β F
        (fun θ ↦ ((wilsonSurface (fun c ↦ χ (θ c)) C : Circle) : ℂ)) := by
  rw [finiteExpectation_def]
  have hshift :
      (∑ θ : HypercubicCell D L p → G,
          (Real.exp (-finiteGaugeAction β F θ) : ℂ) *
            ((wilsonSurface (fun c ↦ χ (θ c)) C : Circle) : ℂ)) =
        ∑ θ : HypercubicCell D L p → G,
          (Real.exp (-finiteGaugeAction β F (θ + Λ)) : ℂ) *
            ((wilsonSurface (fun c ↦ χ ((θ + Λ) c)) C : Circle) : ℂ) := by
    exact (Fintype.sum_equiv (Equiv.addRight Λ) _ _ fun θ ↦ rfl).symm
  have hfactor :
      (∑ θ : HypercubicCell D L p → G,
          (Real.exp (-finiteGaugeAction β F (θ + Λ)) : ℂ) *
            ((wilsonSurface (fun c ↦ χ ((θ + Λ) c)) C : Circle) : ℂ)) =
        ((χ (∑ c, C c • Λ c) : Circle) : ℂ) *
          ∑ θ : HypercubicCell D L p → G,
            (Real.exp (-finiteGaugeAction β F θ) : ℂ) *
              ((wilsonSurface (fun c ↦ χ (θ c)) C : Circle) : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun θ _ ↦ ?_
    rw [finiteGaugeAction_add_of_cobdry_eq_zero β F θ hΛ]
    have hmul : ((wilsonSurface (fun c ↦ χ ((θ + Λ) c)) C : Circle) : ℂ) =
        ((χ (∑ c, C c • Λ c) : Circle) : ℂ) *
          ((wilsonSurface (fun c ↦ χ (θ c)) C : Circle) : ℂ) := by
      have hchar : (fun c ↦ χ ((θ + Λ) c)) = fun c ↦ χ (Λ c) * χ (θ c) := by
        ext c
        rw [Pi.add_apply, χ.map_add_eq_mul, mul_comm]
      rw [hchar, wilsonSurface_mul, wilsonSurface_addChar, Circle.coe_mul]
    rw [hmul]
    ring
  conv_rhs => rw [hshift, hfactor]
  ring

/-- Vanishing of a non-contractible Wilson-surface expectation in finite volume when detected
by a flat $p$-cochain shift ($\chi(\sum_c C(c)\Lambda(c)) \neq 1$). -/
theorem finiteExpectation_wilsonSurface_eq_zero_of_flat {D L p : ℕ} [NeZero L]
    {G : Type*} [AddCommGroup G] [Fintype G] (β : ℝ) (F : G → ℝ)
    (χ : AddChar G Circle) (C : HypercubicCell D L p → ℤ)
    {Λ : HypercubicCell D L p → G} (hΛ : cobdry Λ = 0)
    (hdetect : χ (∑ c, C c • Λ c) ≠ 1) :
    finiteExpectation D L p G β F
      (fun θ ↦ ((wilsonSurface (fun c ↦ χ (θ c)) C : Circle) : ℂ)) = 0 := by
  have hward := finiteExpectation_wilsonSurface_add_of_cobdry_eq_zero β F χ C hΛ
  set z : ℂ := ((χ (∑ c, C c • Λ c) : Circle) : ℂ)
  set w : ℂ := finiteExpectation D L p G β F
    (fun θ ↦ ((wilsonSurface (fun c ↦ χ (θ c)) C : Circle) : ℂ))
  have hz1 : z - 1 ≠ 0 := by
    intro heq
    apply hdetect
    apply Circle.coe_injective
    exact sub_eq_zero.mp heq
  have hzw : (z - 1) * w = 0 := by
    calc (z - 1) * w = z * w - w := by ring
      _ = 0 := sub_eq_zero.mpr hward
  exact (mul_eq_zero.mp hzw).resolve_left hz1

/-- Background-shift / operator-commutation Ward identity (lattice analog of equation (12) and
Appendix A): shifting the link variables by an arbitrary $p$-cochain `δ` transforms the action
into the shifted action $S'^{(p)}(\theta) = S^{(p)}(\theta + \delta)$ while multiplying the
Wilson surface $W[C_p]$ by the phase $\chi(\sum_c C(c)\delta(c))$. -/
theorem finiteExpectation_backgroundShift {D L p : ℕ} [NeZero L]
    {G : Type*} [AddCommGroup G] [Fintype G] (β : ℝ) (F : G → ℝ)
    (χ : AddChar G Circle) (C : HypercubicCell D L p → ℤ)
    (δ : HypercubicCell D L p → G) :
    (((Fintype.card G : ℝ)⁻¹ ^ Fintype.card (HypercubicCell D L p) : ℂ) *
      ∑ θ : HypercubicCell D L p → G,
        (Real.exp (-finiteGaugeAction β F (θ + δ)) : ℂ) *
          ((wilsonSurface (fun c ↦ χ (θ c)) C : Circle) : ℂ)) /
        (finitePartitionFun D L p G β F : ℂ) =
      ((χ (-∑ c, C c • δ c) : Circle) : ℂ) *
        finiteExpectation D L p G β F
          (fun θ ↦ ((wilsonSurface (fun c ↦ χ (θ c)) C : Circle) : ℂ)) := by
  rw [finiteExpectation_def]
  have hshift :
      (∑ θ : HypercubicCell D L p → G,
          (Real.exp (-finiteGaugeAction β F (θ + δ)) : ℂ) *
            ((wilsonSurface (fun c ↦ χ (θ c)) C : Circle) : ℂ)) =
        ∑ θ' : HypercubicCell D L p → G,
          (Real.exp (-finiteGaugeAction β F θ') : ℂ) *
            ((wilsonSurface (fun c ↦ χ ((θ' - δ) c)) C : Circle) : ℂ) := by
    refine Fintype.sum_equiv (Equiv.addRight δ) _ _ fun θ ↦ ?_
    simp [add_sub_cancel_right]
  have hfactor :
      (∑ θ' : HypercubicCell D L p → G,
          (Real.exp (-finiteGaugeAction β F θ') : ℂ) *
            ((wilsonSurface (fun c ↦ χ ((θ' - δ) c)) C : Circle) : ℂ)) =
        ((χ (-∑ c, C c • δ c) : Circle) : ℂ) *
          ∑ θ' : HypercubicCell D L p → G,
            (Real.exp (-finiteGaugeAction β F θ') : ℂ) *
              ((wilsonSurface (fun c ↦ χ (θ' c)) C : Circle) : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun θ' _ ↦ ?_
    have hmul : ((wilsonSurface (fun c ↦ χ ((θ' - δ) c)) C : Circle) : ℂ) =
        ((χ (-∑ c, C c • δ c) : Circle) : ℂ) *
          ((wilsonSurface (fun c ↦ χ (θ' c)) C : Circle) : ℂ) := by
      have hchar : (fun c ↦ χ ((θ' - δ) c)) = fun c ↦ χ (-δ c) * χ (θ' c) := by
        ext c
        rw [Pi.sub_apply, sub_eq_neg_add, χ.map_add_eq_mul]
      rw [hchar, wilsonSurface_mul, wilsonSurface_addChar]
      have hneg : ∑ c, C c • (-δ c) = -∑ c, C c • δ c := by
        simp [smul_neg, Finset.sum_neg_distrib]
      rw [hneg, Circle.coe_mul]
    rw [hmul]
    ring
  rw [hshift, hfactor]
  ring

/-- $\mathrm{U}(1)$ Haar-integral $p$-form Ward identity: shifting by a flat $p$-cochain
$\Lambda$ ($\nabla \Lambda = 0$) leaves `u1LinkMeasure` and `finiteGaugeAction` invariant while
multiplying $W[C_p]$ by $\chi(\sum_c C(c)\Lambda(c))$. -/
theorem u1Expectation_wilsonSurface_add_of_cobdry_eq_zero {D L p : ℕ} [NeZero L]
    (β : ℝ) (F : AddCircle (2 * Real.pi) → ℝ) (C : HypercubicCell D L p → ℤ)
    {Λ : HypercubicCell D L p → AddCircle (2 * Real.pi)} (hΛ : cobdry Λ = 0) :
    ((AddCircle.toCircle_addChar (T := 2 * Real.pi) (∑ c, C c • Λ c) : Circle) : ℂ) *
        u1Expectation D L p β F
          (fun θ ↦ ((wilsonSurface
            (fun c ↦ AddCircle.toCircle_addChar (T := 2 * Real.pi) (θ c)) C : Circle) : ℂ)) =
      u1Expectation D L p β F
        (fun θ ↦ ((wilsonSurface
          (fun c ↦ AddCircle.toCircle_addChar (T := 2 * Real.pi) (θ c)) C : Circle) : ℂ)) := by
  rw [u1Expectation_def]
  set χ := AddCircle.toCircle_addChar (T := 2 * Real.pi)
  have hshift :
      (∫ θ, (Real.exp (-finiteGaugeAction β F θ) : ℂ) *
          ((wilsonSurface (fun c ↦ χ (θ c)) C : Circle) : ℂ) ∂(u1LinkMeasure D L p)) =
        ∫ θ, (Real.exp (-finiteGaugeAction β F (θ + Λ)) : ℂ) *
          ((wilsonSurface (fun c ↦ χ ((θ + Λ) c)) C : Circle) : ℂ) ∂(u1LinkMeasure D L p) := by
    have hadd := (integral_add_left_eq_self
      (μ := u1LinkMeasure D L p)
      (fun θ ↦ (Real.exp (-finiteGaugeAction β F θ) : ℂ) *
        ((wilsonSurface (fun c ↦ χ (θ c)) C : Circle) : ℂ)) Λ).symm
    simpa only [add_comm] using hadd
  have hintegrand :
      (fun θ : HypercubicCell D L p → AddCircle (2 * Real.pi) ↦
          (Real.exp (-finiteGaugeAction β F (θ + Λ)) : ℂ) *
            ((wilsonSurface (fun c ↦ χ ((θ + Λ) c)) C : Circle) : ℂ)) =
        fun θ ↦ ((χ (∑ c, C c • Λ c) : Circle) : ℂ) *
          ((Real.exp (-finiteGaugeAction β F θ) : ℂ) *
            ((wilsonSurface (fun c ↦ χ (θ c)) C : Circle) : ℂ)) := by
    ext θ
    rw [finiteGaugeAction_add_of_cobdry_eq_zero β F θ hΛ]
    have hchar : (fun c ↦ χ ((θ + Λ) c)) = fun c ↦ χ (Λ c) * χ (θ c) := by
      ext c
      rw [Pi.add_apply, χ.map_add_eq_mul, mul_comm]
    rw [hchar, wilsonSurface_mul, wilsonSurface_addChar, Circle.coe_mul]
    ring
  conv_rhs => rw [hshift, hintegrand, integral_const_mul]
  ring

end GlobalSymmetry

-- Suppress `defsWithUnderscore` triggered by the underscore in `Papers.arxiv_2507_06555`.
attribute [nolint defsWithUnderscore]
  wilsonSurface gaugeTransform addGaugeTransform wilsonAction finiteGaugeAction
  finitePartitionFun finiteExpectation u1LinkMeasure u1PartitionFun u1Expectation
  IsFlatCochain globalShift

end Papers.arxiv_2507_06555
