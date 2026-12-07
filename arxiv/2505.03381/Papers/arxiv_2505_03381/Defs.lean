/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mariia O. Savchenko, Igor I. Skrypnik,
   Yevgeniia A. Yevgenieva, "On the continuity of solutions to the anisotropic N-Laplacian with
   $L^1$ lower order term", arXiv:2505.03381v1, https://arxiv.org/abs/2505.03381v1, DOI:
   https://doi.org/10.1007/s10231-026-01742-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.NonlinearPotentialPDE.WolffPotential
public import PaperLib.Analysis.Sobolev.AnisotropicW1p.Basic

import TauCeti.MeasureTheory.Function.EssSup

/-!
# Problem Setup, Weak Solutions, Anisotropic Boxes, and Wolff Oscillation Modulus

Foundational definitions and structural API for anisotropic critical $N$-Laplacian equations
with $L^1$ lower-order term on open subsets $\Omega \subseteq \mathbb{R}^N$:

1. **Critical anisotropic exponents (`IsAnisotropicExponents`, `pMin`, `pMax`)**:
   ordered exponents $1 < p_0 \le \dots \le p_{N-1}$ with $\sum_i p_i^{-1} = 1$, forcing
   $2 \le N$ and $N \le p_{\max}$.
2. **Elliptic structure and weak solutions (`IsAnisotropicEllipticCoeff`,
   `IsWeakSolution`, `IsBoundedWeakSolution`)**: Carathéodory measurable coefficients with
   anisotropic $p_i$-coercivity and $p_i'$-growth, dual $L^{p_i'}(\Omega)$ integrability of
   $a_i(x, \nabla u)$, and bounded weak solutions tested against nonnegative bounded functions
   in $W^{1,\boldsymbol{p}}_0(\Omega)$.
3. **Rescaled anisotropic boxes and essential oscillation (`anisotropicBox`, `essSupOn`,
   `essInfOn`, `essOscOn`)**: DiBenedetto-type intrinsic boxes $B^{(\omega)}_\rho(x_0)$ with exact
   volume and cube/radius/scaling comparison lemmas, essential oscillation bounds, and bridges to
   `Sobolev.continuousOn_preciseRepresentative_of_osc`.
4. **Truncated Wolff potential and oscillation modulus (`zeroExtAbsMeasure`,
   `supWolffPotential`, `cubeWolffPotential`, `supCubeWolffPotential`,
   `IsWolffPotentialVanishing`, `anisotropicThetaPow`, `anisotropicTheta`)**: the
   $(1, N, N)$-truncated ball and cube Wolff potentials of $|f|\mathbf{1}_\Omega$, two-sided
   comparability with radius factor $\sqrt{N}$, uniform vanishing
   $\mathcal{W}^{|f|}_{1,N}(\rho) \to 0$, and $\theta(\rho) \to 0$ as $\rho \to 0^+$.

## Main declarations

* `IsAnisotropicExponents`, `pMin`, `pMax`, `natCast_le_pMax`, `two_le_pMax`,
  `one_lt_mul_pMax_sub_one`.
* `IsAnisotropicEllipticCoeff`, `IsWeakSolution`, `IsBoundedWeakSolution`,
  `integrableOn_mul_value_of_integrableOn`.
* `anisotropicBox`, `volume_anisotropicBox`, `anisotropicBox_subset_openCube`, `essSupOn`,
  `essInfOn`, `essOscOn`, `continuousOn_preciseRepresentative_of_essOscOn_ball`,
  `continuousOn_preciseRepresentative_of_essOscOn_openCube`.
* `zeroExtAbsMeasure`, `supWolffPotential`, `cubeWolffIntegrand`, `cubeWolffPotential`,
  `supCubeWolffPotential`, `IsWolffPotentialVanishing`, `IsCubeWolffPotentialVanishing`,
  `truncatedWolffPotential_le_cubeWolffPotential`,
  `cubeWolffPotential_le_truncatedWolffPotential`, `anisotropicThetaPow`, `anisotropicTheta`,
  `tendsto_anisotropicTheta_zero`.

## Source correspondence

* `main.tex` (`arXiv:2505.03381`):
  * `\label{eq1.1}`, `\label{eq1.2}`: `IsAnisotropicExponents`, `IsAnisotropicEllipticCoeff`.
  * `\label{eq1.4}`, `\label{eq1.5}`, `\label{eq1.7}`: `zeroExtAbsMeasure`, `supWolffPotential`,
    `cubeWolffPotential`, `supCubeWolffPotential`, `IsWolffPotentialVanishing`.
  * `\label{eq1.6}`: `IsWeakSolution`, `IsBoundedWeakSolution`.
  * Section 1 / Section 3 (`B^{(\omega)}_\rho(x_0)`, `\label{eq3.1}`, `\osc`):
    `anisotropicBox`, `essSupOn`, `essInfOn`, `essOscOn`, `anisotropicThetaPow`,
    `anisotropicTheta`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2505_03381

open TauCeti Sobolev

/-! ### Critical Anisotropic Exponents -/

section Exponents

/-- Critical ordered anisotropic exponent family `p : Fin N → ℝ`: each `p i > 1`, `p` is
nondecreasing, and `∑ i, (p i)⁻¹ = 1`. -/
@[expose] def IsAnisotropicExponents {N : ℕ} (p : Fin N → ℝ) : Prop :=
  (∀ i : Fin N, 1 < p i) ∧ Monotone p ∧ ∑ i : Fin N, (p i)⁻¹ = 1

/-- Definitional unfolding of `IsAnisotropicExponents`. -/
theorem isAnisotropicExponents_def {N : ℕ} (p : Fin N → ℝ) :
    IsAnisotropicExponents p ↔
      (∀ i : Fin N, 1 < p i) ∧ Monotone p ∧ ∑ i : Fin N, (p i)⁻¹ = 1 :=
  Iff.rfl

/-- Equivalence characterizing `IsAnisotropicExponents`. -/
@[simp, grind =]
theorem isAnisotropicExponents_iff {N : ℕ} (p : Fin N → ℝ) :
    IsAnisotropicExponents p ↔
      (∀ i : Fin N, 1 < p i) ∧ Monotone p ∧ ∑ i : Fin N, (p i)⁻¹ = 1 :=
  Iff.rfl

/-- Every coordinate exponent in `IsAnisotropicExponents p` exceeds `1`. -/
theorem IsAnisotropicExponents.one_lt {N : ℕ} {p : Fin N → ℝ}
    (hp : IsAnisotropicExponents p) (i : Fin N) : 1 < p i := hp.1 i

/-- Every coordinate exponent in `IsAnisotropicExponents p` is at least `1`. -/
theorem IsAnisotropicExponents.one_le {N : ℕ} {p : Fin N → ℝ}
    (hp : IsAnisotropicExponents p) (i : Fin N) : 1 ≤ p i := (hp.one_lt i).le

/-- Every coordinate exponent in `IsAnisotropicExponents p` is strictly positive. -/
theorem IsAnisotropicExponents.pos {N : ℕ} {p : Fin N → ℝ}
    (hp : IsAnisotropicExponents p) (i : Fin N) : 0 < p i := zero_lt_one.trans (hp.one_lt i)

/-- Monotonicity of `p` extracted from `IsAnisotropicExponents p`. -/
theorem IsAnisotropicExponents.monotone {N : ℕ} {p : Fin N → ℝ}
    (hp : IsAnisotropicExponents p) : Monotone p := hp.2.1

/-- The critical harmonic-sum identity `∑ i, (p i)⁻¹ = 1` from `IsAnisotropicExponents p`. -/
theorem IsAnisotropicExponents.sum_inv_eq_one {N : ℕ} {p : Fin N → ℝ}
    (hp : IsAnisotropicExponents p) : ∑ i : Fin N, (p i)⁻¹ = 1 := hp.2.2

/-- Every reciprocal exponent `(p i)⁻¹` is strictly positive. -/
theorem IsAnisotropicExponents.inv_pos {N : ℕ} {p : Fin N → ℝ}
    (hp : IsAnisotropicExponents p) (i : Fin N) : 0 < (p i)⁻¹ := _root_.inv_pos.2 (hp.pos i)

/-- Every reciprocal exponent `(p i)⁻¹` is strictly less than `1`. -/
theorem IsAnisotropicExponents.inv_lt_one {N : ℕ} {p : Fin N → ℝ}
    (hp : IsAnisotropicExponents p) (i : Fin N) : (p i)⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ (hp.one_lt i)

/-- Critical anisotropic exponents force spatial dimension `2 ≤ N`. -/
theorem IsAnisotropicExponents.two_le_dim {N : ℕ} {p : Fin N → ℝ}
    (hp : IsAnisotropicExponents p) : 2 ≤ N := by
  by_contra! hN
  rcases (by omega : N = 0 ∨ N = 1) with rfl | rfl
  · have hsum := hp.sum_inv_eq_one; simp at hsum
  · have hsum := hp.sum_inv_eq_one
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton] at hsum
    linarith [hp.inv_lt_one 0]

/-- Minimum coordinate exponent `p_0` for `1 ≤ N`. -/
@[expose] def pMin {N : ℕ} (hN : 1 ≤ N) (p : Fin N → ℝ) : ℝ := p ⟨0, hN⟩

/-- Maximum coordinate exponent `p_{N-1}` for `1 ≤ N`. -/
@[expose] def pMax {N : ℕ} (hN : 1 ≤ N) (p : Fin N → ℝ) : ℝ :=
  p ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩

/-- Definitional formula for `pMin`. -/
theorem pMin_def {N : ℕ} (hN : 1 ≤ N) (p : Fin N → ℝ) : pMin hN p = p ⟨0, hN⟩ := rfl

/-- Definitional formula for `pMax`. -/
theorem pMax_def {N : ℕ} (hN : 1 ≤ N) (p : Fin N → ℝ) :
    pMax hN p = p ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ := rfl

/-- When `p` is monotone, `pMin hN p ≤ p i` for every `i : Fin N`. -/
theorem pMin_le {N : ℕ} (hN : 1 ≤ N) {p : Fin N → ℝ} (hp : Monotone p) (i : Fin N) :
    pMin hN p ≤ p i := hp (Fin.mk_le_mk.2 (Nat.zero_le i.val))

/-- When `p` is monotone, `p i ≤ pMax hN p` for every `i : Fin N`. -/
theorem le_pMax {N : ℕ} (hN : 1 ≤ N) {p : Fin N → ℝ} (hp : Monotone p) (i : Fin N) :
    p i ≤ pMax hN p := hp (Fin.mk_le_mk.2 (Nat.le_pred_of_lt i.isLt))

/-- When `p` is monotone, `pMin hN p ≤ pMax hN p`. -/
theorem pMin_le_pMax {N : ℕ} (hN : 1 ≤ N) {p : Fin N → ℝ} (hp : Monotone p) :
    pMin hN p ≤ pMax hN p := pMin_le hN hp ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩

/-- Under `IsAnisotropicExponents p`, `1 < pMin hN p`. -/
theorem one_lt_pMin {N : ℕ} (hN : 1 ≤ N) {p : Fin N → ℝ} (hp : IsAnisotropicExponents p) :
    1 < pMin hN p := hp.one_lt ⟨0, hN⟩

/-- Under `IsAnisotropicExponents p`, `1 < pMax hN p`. -/
theorem one_lt_pMax {N : ℕ} (hN : 1 ≤ N) {p : Fin N → ℝ} (hp : IsAnisotropicExponents p) :
    1 < pMax hN p := hp.one_lt ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩

/-- Under `IsAnisotropicExponents p`, the largest exponent satisfies `(N : ℝ) ≤ pMax hN p`,
covering both `p_N > N` and the isotropic case `p_1 = ... = p_N = N`. -/
theorem natCast_le_pMax {N : ℕ} (hN : 1 ≤ N) {p : Fin N → ℝ} (hp : IsAnisotropicExponents p) :
    (N : ℝ) ≤ pMax hN p := by
  have hpmax : 0 < pMax hN p := zero_lt_one.trans (one_lt_pMax hN hp)
  have hsum : (N : ℝ) * (pMax hN p)⁻¹ ≤ 1 := by
    calc (N : ℝ) * (pMax hN p)⁻¹ = ∑ _i : Fin N, (pMax hN p)⁻¹ := by simp
      _ ≤ ∑ i : Fin N, (p i)⁻¹ :=
          Finset.sum_le_sum fun i _ ↦ inv_anti₀ (hp.pos i) (le_pMax hN hp.monotone i)
      _ = 1 := hp.sum_inv_eq_one
  calc (N : ℝ) = (N : ℝ) * (pMax hN p)⁻¹ * pMax hN p := by field_simp
    _ ≤ 1 * pMax hN p := by gcongr
    _ = pMax hN p := one_mul _

/-- For `2 ≤ N` and `IsAnisotropicExponents p`, `2 ≤ pMax hN p`. -/
theorem two_le_pMax {N : ℕ} (hN : 2 ≤ N) {p : Fin N → ℝ} (hp : IsAnisotropicExponents p) :
    2 ≤ pMax (Nat.le_of_succ_le hN) p :=
  (by exact_mod_cast hN : (2 : ℝ) ≤ N).trans (natCast_le_pMax (Nat.le_of_succ_le hN) hp)

/-- For `2 ≤ N`, `IsAnisotropicExponents p`, and `0 < lam`, the Kilpeläinen–Malý exponent
`(1 + lam) * (pMax hN p - 1)` is strictly greater than `1`. -/
theorem one_lt_mul_pMax_sub_one {N : ℕ} (hN : 2 ≤ N) {p : Fin N → ℝ}
    (hp : IsAnisotropicExponents p) {lam : ℝ} (hlam : 0 < lam) :
    1 < (1 + lam) * (pMax (Nat.le_of_succ_le hN) p - 1) := by
  have h2 : 1 ≤ pMax (Nat.le_of_succ_le hN) p - 1 := by linarith [two_le_pMax hN hp]
  nlinarith

end Exponents

/-! ### Elliptic Structure and Weak Solutions -/

section EllipticWeakSolution

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

/-- Anisotropic elliptic structure conditions on `Ω`: Carathéodory measurability on `Ω × ℝ^N`
(encoded via `Set.indicator` zero extension outside `Ω`), positive constants `K₁, K₂`,
critical ordered exponents `p`, and coercive/growth bounds. -/
class IsAnisotropicEllipticCoeff (Ω : Opens E) (a : Fin N → E → E → ℝ)
    (p : Fin N → ℝ) (K₁ K₂ : ℝ) : Prop where
  /-- Measurability on `Ω × ℝ^N` encoded via zero extension outside `Ω`. -/
  measurable : ∀ i : Fin N,
    Measurable fun q : E × E ↦ (Ω : Set E).indicator (fun x ↦ a i x q.2) q.1
  /-- Positivity of the coercivity constant `K₁`. -/
  k1_pos : 0 < K₁
  /-- Positivity of the growth constant `K₂`. -/
  k2_pos : 0 < K₂
  /-- Critical ordered anisotropic exponent conditions. -/
  exponents : IsAnisotropicExponents p
  /-- Anisotropic `p_i`-coercivity on `Ω`. -/
  coercive : ∀ x ∈ (Ω : Set E), ∀ ξ : E,
    K₁ * ∑ i : Fin N, |ξ i| ^ p i ≤ ∑ i : Fin N, a i x ξ * ξ i
  /-- Anisotropic `p_i'`-growth on `Ω`. -/
  growth : ∀ x ∈ (Ω : Set E), ∀ ξ : E, ∀ i : Fin N,
    |a i x ξ| ≤ K₂ * (∑ j : Fin N, |ξ j| ^ p j) ^ (1 - (p i)⁻¹)

/-- Construct `IsAnisotropicEllipticCoeff` from subtype-domain measurability on `(Ω : Set E) × E`
by extending by zero along the canonical measurable embedding `(Ω : Set E) × E → E × E`. -/
theorem IsAnisotropicEllipticCoeff.of_measurableOn_subtype {Ω : Opens E}
    {a : Fin N → E → E → ℝ} {p : Fin N → ℝ} {K₁ K₂ : ℝ}
    (hmeas : ∀ i : Fin N, Measurable fun q : ↥(Ω : Set E) × E ↦ a i (q.1 : E) q.2)
    (hk1 : 0 < K₁) (hk2 : 0 < K₂) (hp : IsAnisotropicExponents p)
    (hcoerc : ∀ x ∈ (Ω : Set E), ∀ ξ : E,
      K₁ * ∑ i : Fin N, |ξ i| ^ p i ≤ ∑ i : Fin N, a i x ξ * ξ i)
    (hgrowth : ∀ x ∈ (Ω : Set E), ∀ ξ : E, ∀ i : Fin N,
      |a i x ξ| ≤ K₂ * (∑ j : Fin N, |ξ j| ^ p j) ^ (1 - (p i)⁻¹)) :
    IsAnisotropicEllipticCoeff Ω a p K₁ K₂ where
  measurable i := by
    let e₁ : ↥(Ω : Set E) × E ≃ᵐ ↥((Ω : Set E) ×ˢ (Set.univ : Set E)) :=
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ↥(Ω : Set E))
        (MeasurableEquiv.Set.univ E).symm).trans
        (MeasurableEquiv.Set.prod (Ω : Set E) (Set.univ : Set E)).symm
    let emb : MeasurableEmbedding (fun q : ↥(Ω : Set E) × E ↦ ((q.1 : E), q.2)) :=
      (MeasurableEmbedding.subtype_coe (Ω.isOpen.measurableSet.prod MeasurableSet.univ)).comp
        e₁.measurableEmbedding
    have hext : Function.extend (fun q : ↥(Ω : Set E) × E ↦ ((q.1 : E), q.2))
        (fun q : ↥(Ω : Set E) × E ↦ a i (q.1 : E) q.2) (fun _ ↦ 0) =
        fun q : E × E ↦ (Ω : Set E).indicator (fun x ↦ a i x q.2) q.1 := by
      ext ⟨x, ξ⟩
      by_cases hx : x ∈ (Ω : Set E)
      · rw [Set.indicator_of_mem hx]
        exact emb.injective.extend_apply
          (fun q : ↥(Ω : Set E) × E ↦ a i (q.1 : E) q.2) (fun _ ↦ 0) (⟨x, hx⟩, ξ)
      · rw [Set.indicator_of_notMem hx]
        refine Function.extend_apply' _ _ _ ?_
        rintro ⟨y, hEq⟩
        have hy : (y.1 : E) = x := congrArg Prod.fst hEq
        exact hx (hy ▸ y.1.2)
    rw [← hext]
    exact emb.measurable_extend (hmeas i) measurable_const
  k1_pos := hk1
  k2_pos := hk2
  exponents := hp
  coercive := hcoerc
  growth := hgrowth

/-- Composition `x ↦ a i x (g x)` is almost everywhere strongly measurable on `Ω` whenever `g` is
almost everywhere strongly measurable on `Ω`. -/
theorem IsAnisotropicEllipticCoeff.aestronglyMeasurable_comp {Ω : Opens E}
    {a : Fin N → E → E → ℝ} {p : Fin N → ℝ} {K₁ K₂ : ℝ}
    (ha : IsAnisotropicEllipticCoeff Ω a p K₁ K₂) {g : E → E}
    (hg : AEStronglyMeasurable g ((volume : Measure E).restrict Ω)) (i : Fin N) :
    AEStronglyMeasurable (fun x ↦ a i x (g x)) ((volume : Measure E).restrict Ω) := by
  let F : E × E → ℝ := fun q ↦ (Ω : Set E).indicator (fun x ↦ a i x q.2) q.1
  have hF : AEStronglyMeasurable (fun x ↦ F (x, g x)) ((volume : Measure E).restrict Ω) :=
    ((ha.measurable i).comp_aemeasurable
      (aemeasurable_id.prodMk hg.aemeasurable)).aestronglyMeasurable
  refine hF.congr ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  exact Set.indicator_of_mem hx (fun y ↦ a i y (g x))

/-- Dual Lebesgue membership `a i · (g ·) ∈ L^{p_i'}(Ω)` whenever each component `g · j` belongs
to `L^{p_j}(Ω)`. -/
theorem IsAnisotropicEllipticCoeff.memLp_conj_comp {Ω : Opens E}
    {a : Fin N → E → E → ℝ} {p : Fin N → ℝ} {K₁ K₂ : ℝ}
    (ha : IsAnisotropicEllipticCoeff Ω a p K₁ K₂) {g : E → E}
    (hg : ∀ j : Fin N, MemLp (fun x ↦ g x j) (ENNReal.ofReal (p j))
      ((volume : Measure E).restrict Ω)) (i : Fin N) :
    MemLp (fun x ↦ a i x (g x)) (ENNReal.ofReal (Real.conjExponent (p i)))
      ((volume : Measure E).restrict Ω) := by
  let μ := (volume : Measure E).restrict (Ω : Set E)
  have hg_sum : ∀ x, g x = ∑ j : Fin N, g x j • EuclideanSpace.single j (1 : ℝ) := fun x ↦ by
    ext k; simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
  have hg_meas : AEStronglyMeasurable g μ := by
    have hsum : AEStronglyMeasurable
        (fun x ↦ ∑ j : Fin N, g x j • EuclideanSpace.single j (1 : ℝ)) μ :=
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
        (hg j).aestronglyMeasurable.smul_const _
    exact hsum.congr (ae_of_all _ fun x ↦ (hg_sum x).symm)
  have hcomp_meas : AEStronglyMeasurable (fun x ↦ a i x (g x)) μ :=
    ha.aestronglyMeasurable_comp hg_meas i
  have hconj : Real.HolderConjugate (p i) (Real.conjExponent (p i)) :=
    Real.HolderConjugate.conjExponent (ha.exponents.one_lt i)
  set q := Real.conjExponent (p i)
  have hq_pos : 0 < q := hconj.symm.pos
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq_pos).ne'
  rw [← integrable_norm_rpow_iff hcomp_meas hq0 ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hq_pos.le]
  have hint_j : ∀ j : Fin N, Integrable (fun x ↦ |g x j| ^ p j) μ := fun j ↦ by
    have hpj_pos : 0 < p j := ha.exponents.pos j
    have hpj0 : ENNReal.ofReal (p j) ≠ 0 := (ENNReal.ofReal_pos.2 hpj_pos).ne'
    have h := (integrable_norm_rpow_iff (hg j).aestronglyMeasurable
      hpj0 ENNReal.ofReal_ne_top).2 (hg j)
    simpa only [ENNReal.toReal_ofReal hpj_pos.le, Real.norm_eq_abs] using h
  have hint_rhs : Integrable (fun x ↦ K₂ ^ q * ∑ j : Fin N, |g x j| ^ p j) μ :=
    (integrable_finsetSum Finset.univ fun j _ ↦ hint_j j).const_mul (K₂ ^ q)
  refine Integrable.mono' hint_rhs
    ((hcomp_meas.norm.aemeasurable.pow_const q).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  have hle := ha.growth x hx (g x) i
  have hS : 0 ≤ ∑ j : Fin N, |g x j| ^ p j :=
    Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hexp : (1 - (p i)⁻¹) * q = 1 := by
    rw [hconj.one_sub_inv, inv_mul_cancel₀ hq_pos.ne']
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Real.norm_eq_abs]
  calc |a i x (g x)| ^ q
      ≤ (K₂ * (∑ j : Fin N, |g x j| ^ p j) ^ (1 - (p i)⁻¹)) ^ q :=
        Real.rpow_le_rpow (abs_nonneg _) hle hq_pos.le
    _ = K₂ ^ q * ((∑ j : Fin N, |g x j| ^ p j) ^ (1 - (p i)⁻¹)) ^ q :=
        Real.mul_rpow ha.k2_pos.le (Real.rpow_nonneg hS _)
    _ = K₂ ^ q * ∑ j : Fin N, |g x j| ^ p j := by
        rw [← Real.rpow_mul hS, hexp, Real.rpow_one]

/-- Dual Lebesgue membership `a i · (∇u ·) ∈ L^{p_i'}(Ω)` for `u ∈ W^{1,p}(Ω)`. -/
theorem IsAnisotropicEllipticCoeff.memLp_conj_gradient {Ω : Opens E}
    {a : Fin N → E → E → ℝ} {p : Fin N → ℝ} {K₁ K₂ : ℝ}
    (ha : IsAnisotropicEllipticCoeff Ω a p K₁ K₂) {u : W1p (volume : Measure E) Ω 1}
    (hu : MemAnisotropicW1p Ω p u) (i : Fin N) :
    MemLp (fun x ↦ a i x (W1p.gradient u x)) (ENNReal.ofReal (Real.conjExponent (p i)))
      ((volume : Measure E).restrict Ω) :=
  ha.memLp_conj_comp (fun j ↦ (hu.memLp_partialDeriv j).ae_eq (partialDeriv_ae j u)) i

/-- Each flux-derivative product `a i · (∇u ·) * ∂_i φ` is integrable on `Ω` for
`u, φ ∈ W^{1,p}(Ω)`. -/
theorem IsAnisotropicEllipticCoeff.integrableOn_mul_partialDeriv {Ω : Opens E}
    {a : Fin N → E → E → ℝ} {p : Fin N → ℝ} {K₁ K₂ : ℝ}
    (ha : IsAnisotropicEllipticCoeff Ω a p K₁ K₂) {u φ : W1p (volume : Measure E) Ω 1}
    (hu : MemAnisotropicW1p Ω p u) (hφ : MemAnisotropicW1p Ω p φ) (i : Fin N) :
    IntegrableOn (fun x ↦ a i x (W1p.gradient u x) * partialDeriv i φ x)
      (Ω : Set E) volume := by
  have hconj : Real.HolderConjugate (p i) (Real.conjExponent (p i)) :=
    Real.HolderConjugate.conjExponent (ha.exponents.one_lt i)
  have _ : ENNReal.HolderConjugate (ENNReal.ofReal (Real.conjExponent (p i)))
      (ENNReal.ofReal (p i)) := hconj.symm.ennrealOfReal
  exact (ha.memLp_conj_gradient hu i).integrable_mul (hφ.memLp_partialDeriv i)

/-- The summed flux-pairing integrand `∑ i, a i · (∇u ·) * ∂_i φ` is integrable on `Ω` for
`u, φ ∈ W^{1,p}(Ω)`. -/
theorem IsAnisotropicEllipticCoeff.integrableOn_sum_mul_partialDeriv {Ω : Opens E}
    {a : Fin N → E → E → ℝ} {p : Fin N → ℝ} {K₁ K₂ : ℝ}
    (ha : IsAnisotropicEllipticCoeff Ω a p K₁ K₂) {u φ : W1p (volume : Measure E) Ω 1}
    (hu : MemAnisotropicW1p Ω p u) (hφ : MemAnisotropicW1p Ω p φ) :
    IntegrableOn (fun x ↦ ∑ i : Fin N, a i x (W1p.gradient u x) * partialDeriv i φ x)
      (Ω : Set E) volume :=
  integrable_finsetSum Finset.univ fun i _ ↦ ha.integrableOn_mul_partialDeriv hu hφ i

/-- Weak solution `u ∈ W^{1,p}(Ω)` to `-\mathrm{div}\,a(x, \nabla u) = f`, tested against
nonnegative bounded functions `φ ∈ W^{1,p}_0(Ω) ∩ L^∞(Ω)`. -/
@[expose] def IsWeakSolution (Ω : Opens E) (a : Fin N → E → E → ℝ) (p : Fin N → ℝ) (f : E → ℝ)
    (u : W1p (volume : Measure E) Ω 1) : Prop :=
  MemAnisotropicW1p Ω p u ∧
    ∀ φ : W1p (volume : Measure E) Ω 1, MemAnisotropicW1p0 Ω p φ →
      (∀ᵐ x ∂(volume : Measure E).restrict Ω, 0 ≤ W1p.value φ x) →
      (∃ C : ℝ, ∀ᵐ x ∂(volume : Measure E).restrict Ω, |W1p.value φ x| ≤ C) →
      ∫ x in Ω, ∑ i : Fin N, a i x (W1p.gradient u x) * partialDeriv i φ x =
        ∫ x in Ω, f x * W1p.value φ x

/-- Definitional unfolding of `IsWeakSolution`. -/
theorem isWeakSolution_def (Ω : Opens E) (a : Fin N → E → E → ℝ) (p : Fin N → ℝ) (f : E → ℝ)
    (u : W1p (volume : Measure E) Ω 1) :
    IsWeakSolution Ω a p f u ↔ MemAnisotropicW1p Ω p u ∧
      ∀ φ : W1p (volume : Measure E) Ω 1, MemAnisotropicW1p0 Ω p φ →
        (∀ᵐ x ∂(volume : Measure E).restrict Ω, 0 ≤ W1p.value φ x) →
        (∃ C : ℝ, ∀ᵐ x ∂(volume : Measure E).restrict Ω, |W1p.value φ x| ≤ C) →
        ∫ x in Ω, ∑ i : Fin N, a i x (W1p.gradient u x) * partialDeriv i φ x =
          ∫ x in Ω, f x * W1p.value φ x := Iff.rfl

/-- Characterization of `IsWeakSolution`. -/
@[simp, grind =]
theorem isWeakSolution_iff {Ω : Opens E} {a : Fin N → E → E → ℝ} {p : Fin N → ℝ} {f : E → ℝ}
    {u : W1p (volume : Measure E) Ω 1} :
    IsWeakSolution Ω a p f u ↔ MemAnisotropicW1p Ω p u ∧
      ∀ φ : W1p (volume : Measure E) Ω 1, MemAnisotropicW1p0 Ω p φ →
        (∀ᵐ x ∂(volume : Measure E).restrict Ω, 0 ≤ W1p.value φ x) →
        (∃ C : ℝ, ∀ᵐ x ∂(volume : Measure E).restrict Ω, |W1p.value φ x| ≤ C) →
        ∫ x in Ω, ∑ i : Fin N, a i x (W1p.gradient u x) * partialDeriv i φ x =
          ∫ x in Ω, f x * W1p.value φ x := Iff.rfl

/-- Extract `MemAnisotropicW1p Ω p u` from `IsWeakSolution`. -/
theorem IsWeakSolution.memAnisotropicW1p {Ω : Opens E} {a : Fin N → E → E → ℝ} {p : Fin N → ℝ}
    {f : E → ℝ} {u : W1p (volume : Measure E) Ω 1} (hu : IsWeakSolution Ω a p f u) :
    MemAnisotropicW1p Ω p u := hu.1

/-- Extract the weak integral identity from `IsWeakSolution`. -/
theorem IsWeakSolution.test_eq {Ω : Opens E} {a : Fin N → E → E → ℝ} {p : Fin N → ℝ}
    {f : E → ℝ} {u : W1p (volume : Measure E) Ω 1} (hu : IsWeakSolution Ω a p f u)
    {φ : W1p (volume : Measure E) Ω 1} (hφ : MemAnisotropicW1p0 Ω p φ)
    (hnonneg : ∀ᵐ x ∂(volume : Measure E).restrict Ω, 0 ≤ W1p.value φ x)
    (hbdd : ∃ C : ℝ, ∀ᵐ x ∂(volume : Measure E).restrict Ω, |W1p.value φ x| ≤ C) :
    ∫ x in Ω, ∑ i : Fin N, a i x (W1p.gradient u x) * partialDeriv i φ x =
      ∫ x in Ω, f x * W1p.value φ x := hu.2 φ hφ hnonneg hbdd

/-- Bounded weak solution `u ∈ W^{1,p}(Ω) ∩ L^∞(Ω)` with `0 ≤ M`, `|u| ≤ M` a.e. on `Ω`,
and weak formulation against nonnegative bounded test functions in `W^{1,p}_0(Ω) ∩ L^∞(Ω)`. -/
@[expose] def IsBoundedWeakSolution (Ω : Opens E) (a : Fin N → E → E → ℝ) (p : Fin N → ℝ)
    (M : ℝ) (f : E → ℝ) (u : W1p (volume : Measure E) Ω 1) : Prop :=
  0 ≤ M ∧ (∀ᵐ x ∂(volume : Measure E).restrict Ω, |W1p.value u x| ≤ M) ∧
    MemAnisotropicW1p Ω p u ∧
    ∀ φ : W1p (volume : Measure E) Ω 1, MemAnisotropicW1p0 Ω p φ →
      (∀ᵐ x ∂(volume : Measure E).restrict Ω, 0 ≤ W1p.value φ x) →
      (∃ C : ℝ, ∀ᵐ x ∂(volume : Measure E).restrict Ω, |W1p.value φ x| ≤ C) →
      ∫ x in Ω, ∑ i : Fin N, a i x (W1p.gradient u x) * partialDeriv i φ x =
        ∫ x in Ω, f x * W1p.value φ x

/-- Definitional unfolding of `IsBoundedWeakSolution`. -/
theorem isBoundedWeakSolution_def (Ω : Opens E) (a : Fin N → E → E → ℝ) (p : Fin N → ℝ)
    (M : ℝ) (f : E → ℝ) (u : W1p (volume : Measure E) Ω 1) :
    IsBoundedWeakSolution Ω a p M f u ↔
      0 ≤ M ∧ (∀ᵐ x ∂(volume : Measure E).restrict Ω, |W1p.value u x| ≤ M) ∧
        MemAnisotropicW1p Ω p u ∧
        ∀ φ : W1p (volume : Measure E) Ω 1, MemAnisotropicW1p0 Ω p φ →
          (∀ᵐ x ∂(volume : Measure E).restrict Ω, 0 ≤ W1p.value φ x) →
          (∃ C : ℝ, ∀ᵐ x ∂(volume : Measure E).restrict Ω, |W1p.value φ x| ≤ C) →
          ∫ x in Ω, ∑ i : Fin N, a i x (W1p.gradient u x) * partialDeriv i φ x =
            ∫ x in Ω, f x * W1p.value φ x := Iff.rfl

/-- Characterization of `IsBoundedWeakSolution`. -/
@[simp, grind =]
theorem isBoundedWeakSolution_iff {Ω : Opens E} {a : Fin N → E → E → ℝ} {p : Fin N → ℝ}
    {M : ℝ} {f : E → ℝ} {u : W1p (volume : Measure E) Ω 1} :
    IsBoundedWeakSolution Ω a p M f u ↔
      0 ≤ M ∧ (∀ᵐ x ∂(volume : Measure E).restrict Ω, |W1p.value u x| ≤ M) ∧
        MemAnisotropicW1p Ω p u ∧
        ∀ φ : W1p (volume : Measure E) Ω 1, MemAnisotropicW1p0 Ω p φ →
          (∀ᵐ x ∂(volume : Measure E).restrict Ω, 0 ≤ W1p.value φ x) →
          (∃ C : ℝ, ∀ᵐ x ∂(volume : Measure E).restrict Ω, |W1p.value φ x| ≤ C) →
          ∫ x in Ω, ∑ i : Fin N, a i x (W1p.gradient u x) * partialDeriv i φ x =
            ∫ x in Ω, f x * W1p.value φ x := Iff.rfl

/-- Nonnegativity of the `L^∞` bound `M` in `IsBoundedWeakSolution`. -/
theorem IsBoundedWeakSolution.nonneg_bound {Ω : Opens E} {a : Fin N → E → E → ℝ} {p : Fin N → ℝ}
    {M : ℝ} {f : E → ℝ} {u : W1p (volume : Measure E) Ω 1}
    (hu : IsBoundedWeakSolution Ω a p M f u) : 0 ≤ M := hu.1

/-- Essential boundedness `|W1p.value u| ≤ M` a.e. on `Ω` from `IsBoundedWeakSolution`. -/
theorem IsBoundedWeakSolution.ae_abs_le {Ω : Opens E} {a : Fin N → E → E → ℝ} {p : Fin N → ℝ}
    {M : ℝ} {f : E → ℝ} {u : W1p (volume : Measure E) Ω 1}
    (hu : IsBoundedWeakSolution Ω a p M f u) :
    ∀ᵐ x ∂(volume : Measure E).restrict Ω, |W1p.value u x| ≤ M := hu.2.1

/-- Extract `MemAnisotropicW1p Ω p u` from `IsBoundedWeakSolution`. -/
theorem IsBoundedWeakSolution.memAnisotropicW1p {Ω : Opens E} {a : Fin N → E → E → ℝ}
    {p : Fin N → ℝ} {M : ℝ} {f : E → ℝ} {u : W1p (volume : Measure E) Ω 1}
    (hu : IsBoundedWeakSolution Ω a p M f u) : MemAnisotropicW1p Ω p u := hu.2.2.1

/-- A bounded weak solution is in particular a weak solution. -/
theorem IsBoundedWeakSolution.isWeakSolution {Ω : Opens E} {a : Fin N → E → E → ℝ}
    {p : Fin N → ℝ} {M : ℝ} {f : E → ℝ} {u : W1p (volume : Measure E) Ω 1}
    (hu : IsBoundedWeakSolution Ω a p M f u) : IsWeakSolution Ω a p f u := hu.2.2

/-- Extract the weak integral identity from `IsBoundedWeakSolution`. -/
theorem IsBoundedWeakSolution.test_eq {Ω : Opens E} {a : Fin N → E → E → ℝ} {p : Fin N → ℝ}
    {M : ℝ} {f : E → ℝ} {u : W1p (volume : Measure E) Ω 1}
    (hu : IsBoundedWeakSolution Ω a p M f u) {φ : W1p (volume : Measure E) Ω 1}
    (hφ : MemAnisotropicW1p0 Ω p φ)
    (hnonneg : ∀ᵐ x ∂(volume : Measure E).restrict Ω, 0 ≤ W1p.value φ x)
    (hbdd : ∃ C : ℝ, ∀ᵐ x ∂(volume : Measure E).restrict Ω, |W1p.value φ x| ≤ C) :
    ∫ x in Ω, ∑ i : Fin N, a i x (W1p.gradient u x) * partialDeriv i φ x =
      ∫ x in Ω, f x * W1p.value φ x := hu.isWeakSolution.test_eq hφ hnonneg hbdd

/-- Integrability of `f x * W1p.value φ x` on `Ω` when `f` is integrable on `Ω` and `φ` is
essentially bounded on `Ω`. -/
theorem integrableOn_mul_value_of_integrableOn {Ω : Opens E} {f : E → ℝ}
    (hf : IntegrableOn f (Ω : Set E) volume) {φ : W1p (volume : Measure E) Ω 1}
    (hbdd : ∃ C : ℝ, ∀ᵐ x ∂(volume : Measure E).restrict Ω, |W1p.value φ x| ≤ C) :
    IntegrableOn (fun x ↦ f x * W1p.value φ x) (Ω : Set E) volume := by
  obtain ⟨C, hC⟩ := hbdd
  have hprod : Integrable (fun x ↦ W1p.value φ x * f x) ((volume : Measure E).restrict Ω) :=
    hf.bdd_mul (Lp.aestronglyMeasurable (W1p.value φ))
      (hC.mono fun x hx ↦ by simpa [Real.norm_eq_abs] using hx)
  exact hprod.congr (ae_of_all _ fun x ↦ mul_comm _ _)

end EllipticWeakSolution

/-! ### Rescaled Anisotropic Boxes and Essential Oscillation -/

section AnisotropicBox

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

private lemma prod_rpow_eq_rpow_sum {ι : Type*} (s : Finset ι) {a : ℝ} (ha : 0 < a)
    (f : ι → ℝ) : (∏ i ∈ s, a ^ f i) = a ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, ih, Finset.sum_insert hi, Real.rpow_add ha]

/-- DiBenedetto-type rescaled open box `B^{(ω)}_ρ(x₀)` with coordinate half-sidelengths
`ρ ^ (p_max / p_i) / ω ^ ((p_max - p_i) / p_i)`. -/
@[expose] def anisotropicBox (hN : 1 ≤ N) (p : Fin N → ℝ) (ω : ℝ) (x₀ : E) (ρ : ℝ) : Opens E :=
  openBox x₀.ofLp (fun i ↦ ρ ^ (pMax hN p / p i) / ω ^ ((pMax hN p - p i) / p i))

/-- Definitional unfolding of `anisotropicBox`. -/
theorem anisotropicBox_def (hN : 1 ≤ N) (p : Fin N → ℝ) (ω : ℝ) (x₀ : E) (ρ : ℝ) :
    anisotropicBox hN p ω x₀ ρ =
      openBox x₀.ofLp (fun i ↦ ρ ^ (pMax hN p / p i) / ω ^ ((pMax hN p - p i) / p i)) := rfl

/-- Membership criterion for `anisotropicBox`. -/
@[simp, grind =]
theorem mem_anisotropicBox_iff (hN : 1 ≤ N) {p : Fin N → ℝ} {ω : ℝ} {x₀ x : E} {ρ : ℝ} :
    x ∈ anisotropicBox hN p ω x₀ ρ ↔
      ∀ i : Fin N, |x.ofLp i - x₀.ofLp i| <
        ρ ^ (pMax hN p / p i) / ω ^ ((pMax hN p - p i) / p i) := by
  rw [anisotropicBox_def, mem_openBox_iff]

/-- When `ω = ρ > 0` and all exponents are nonzero, `anisotropicBox hN p ρ x₀ ρ` coincides with
the standard open cube `openCube x₀.ofLp ρ`. -/
theorem anisotropicBox_eq_openCube_of_eq (hN : 1 ≤ N) {p : Fin N → ℝ} (hp : ∀ i : Fin N, p i ≠ 0)
    (x₀ : E) {ρ : ℝ} (hρ : 0 < ρ) :
    anisotropicBox hN p ρ x₀ ρ = openCube x₀.ofLp ρ := by
  have hside : (fun i : Fin N ↦ ρ ^ (pMax hN p / p i) / ρ ^ ((pMax hN p - p i) / p i)) =
      fun _ ↦ ρ := by
    ext i
    rw [← Real.rpow_sub hρ, show pMax hN p / p i - (pMax hN p - p i) / p i = 1 by
      field_simp [hp i]; ring, Real.rpow_one]
  rw [anisotropicBox_def, hside, openBox_eq_openCube x₀.ofLp hρ]

/-- For `ρ ≤ ω` (`0 < ρ`), the rescaled box `anisotropicBox hN p ω x₀ ρ` is contained in
`openCube x₀.ofLp ρ`. -/
theorem anisotropicBox_subset_openCube (hN : 1 ≤ N) {p : Fin N → ℝ}
    (hp : IsAnisotropicExponents p) {ω : ℝ} (x₀ : E) {ρ : ℝ} (hρ : 0 < ρ) (hρω : ρ ≤ ω) :
    anisotropicBox hN p ω x₀ ρ ≤ openCube x₀.ofLp ρ := by
  rw [← openBox_eq_openCube x₀.ofLp hρ, anisotropicBox_def]
  refine openBox_mono fun i ↦ ?_
  have hpi : 0 < p i := hp.pos i
  have hpow : ρ ^ ((pMax hN p - p i) / p i) ≤ ω ^ ((pMax hN p - p i) / p i) :=
    Real.rpow_le_rpow hρ.le hρω
      (div_nonneg (sub_nonneg.2 (le_pMax hN hp.monotone i)) hpi.le)
  calc ρ ^ (pMax hN p / p i) / ω ^ ((pMax hN p - p i) / p i)
      ≤ ρ ^ (pMax hN p / p i) / ρ ^ ((pMax hN p - p i) / p i) :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg hρ.le _) (Real.rpow_pos_of_pos hρ _) hpow
    _ = ρ := by
        rw [← Real.rpow_sub hρ, show pMax hN p / p i - (pMax hN p - p i) / p i = 1 by
          field_simp [hpi.ne']; ring, Real.rpow_one]

/-- Monotonicity of `anisotropicBox` in the radius `ρ` (`0 ≤ ρ₁ ≤ ρ₂`, `0 ≤ ω`). -/
theorem anisotropicBox_mono_radius (hN : 1 ≤ N) {p : Fin N → ℝ} (hp : IsAnisotropicExponents p)
    {ω : ℝ} (hω : 0 ≤ ω) (x₀ : E) {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 ≤ ρ₁) (hρ : ρ₁ ≤ ρ₂) :
    anisotropicBox hN p ω x₀ ρ₁ ≤ anisotropicBox hN p ω x₀ ρ₂ := by
  rw [anisotropicBox_def, anisotropicBox_def]
  refine openBox_mono fun i ↦ div_le_div_of_nonneg_right
    (Real.rpow_le_rpow hρ₁ hρ
      (div_nonneg (zero_lt_one.trans (one_lt_pMax hN hp)).le (hp.pos i).le))
    (Real.rpow_nonneg hω _)

/-- Antitonicity of `anisotropicBox` in the oscillation parameter `ω` (`0 < ω₁ ≤ ω₂`, `0 ≤ ρ`). -/
theorem anisotropicBox_antitone_omega (hN : 1 ≤ N) {p : Fin N → ℝ}
    (hp : IsAnisotropicExponents p) {ω₁ ω₂ : ℝ} (hω₁ : 0 < ω₁) (hω : ω₁ ≤ ω₂)
    (x₀ : E) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    anisotropicBox hN p ω₂ x₀ ρ ≤ anisotropicBox hN p ω₁ x₀ ρ := by
  rw [anisotropicBox_def, anisotropicBox_def]
  refine openBox_mono fun i ↦ div_le_div_of_nonneg_left (Real.rpow_nonneg hρ _)
    (Real.rpow_pos_of_pos hω₁ _)
    (Real.rpow_le_rpow hω₁.le hω
      (div_nonneg (sub_nonneg.2 (le_pMax hN hp.monotone i)) (hp.pos i).le))

/-- Nonemptiness of `anisotropicBox hN p ω x₀ ρ` when `0 < ρ` and `0 < ω`. -/
theorem anisotropicBox_nonempty (hN : 1 ≤ N) (p : Fin N → ℝ) {ω : ℝ} (hω : 0 < ω) (x₀ : E)
    {ρ : ℝ} (hρ : 0 < ρ) : (anisotropicBox hN p ω x₀ ρ : Set E).Nonempty := by
  rw [anisotropicBox_def, openBox_nonempty_iff]
  exact fun i ↦ div_pos (Real.rpow_pos_of_pos hρ _) (Real.rpow_pos_of_pos hω _)

/-- Exact Lebesgue volume of `anisotropicBox hN p ω x₀ ρ` under `IsAnisotropicExponents p` and
`0 < ρ`, `0 < ω`. -/
theorem volume_anisotropicBox (hN : 1 ≤ N) {p : Fin N → ℝ} (hp : IsAnisotropicExponents p)
    {ω : ℝ} (hω : 0 < ω) (x₀ : E) {ρ : ℝ} (hρ : 0 < ρ) :
    volume (anisotropicBox hN p ω x₀ ρ : Set E) =
      ENNReal.ofReal ((2 : ℝ) ^ N * ρ ^ pMax hN p / ω ^ (pMax hN p - N)) := by
  rw [anisotropicBox_def, volume_openBox _ _ fun i ↦
    div_pos (Real.rpow_pos_of_pos hρ _) (Real.rpow_pos_of_pos hω _)]
  congr 1
  have hsum_num : (∑ i : Fin N, pMax hN p / p i) = pMax hN p := by
    simp_rw [div_eq_mul_inv]; rw [← Finset.mul_sum, hp.sum_inv_eq_one, mul_one]
  have hsum_den : (∑ i : Fin N, (pMax hN p - p i) / p i) = pMax hN p - N := by
    have hsplit : ∀ i : Fin N, (pMax hN p - p i) / p i = pMax hN p * (p i)⁻¹ - 1 := fun i ↦ by
      have hpi : p i ≠ 0 := (hp.pos i).ne'; field_simp
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, hp.sum_inv_eq_one, mul_one]; simp
  calc ∏ i : Fin N, 2 * (ρ ^ (pMax hN p / p i) / ω ^ ((pMax hN p - p i) / p i))
      = (∏ _i : Fin N, (2 : ℝ)) *
          ((∏ i : Fin N, ρ ^ (pMax hN p / p i)) /
            (∏ i : Fin N, ω ^ ((pMax hN p - p i) / p i))) := by
        rw [Finset.prod_mul_distrib, Finset.prod_div_distrib]
    _ = (2 : ℝ) ^ N * ρ ^ pMax hN p / ω ^ (pMax hN p - N) := by
        rw [Finset.prod_const, Finset.card_fin, prod_rpow_eq_rpow_sum Finset.univ hρ, hsum_num,
          prod_rpow_eq_rpow_sum Finset.univ hω, hsum_den]; ring

/-- Strict positivity of the Lebesgue measure of `anisotropicBox hN p ω x₀ ρ` for `0 < ρ`, `0 < ω`.
-/
theorem volume_anisotropicBox_pos (hN : 1 ≤ N) (p : Fin N → ℝ) {ω : ℝ} (hω : 0 < ω) (x₀ : E)
    {ρ : ℝ} (hρ : 0 < ρ) : 0 < volume (anisotropicBox hN p ω x₀ ρ : Set E) :=
  volume_openBox_pos fun _ ↦ div_pos (Real.rpow_pos_of_pos hρ _) (Real.rpow_pos_of_pos hω _)

/-- Boundedness of `anisotropicBox hN p ω x₀ ρ`. -/
theorem isBounded_anisotropicBox (hN : 1 ≤ N) (p : Fin N → ℝ) (ω : ℝ) (x₀ : E) (ρ : ℝ) :
    Bornology.IsBounded (anisotropicBox hN p ω x₀ ρ : Set E) := isBounded_openBox _ _

/-- Convexity of `anisotropicBox hN p ω x₀ ρ`. -/
theorem convex_anisotropicBox (hN : 1 ≤ N) (p : Fin N → ℝ) (ω : ℝ) (x₀ : E) (ρ : ℝ) :
    Convex ℝ (anisotropicBox hN p ω x₀ ρ : Set E) := convex_openBox _ _

/-- An open Euclidean ball around `x₀` of radius `δ` at most every coordinate half-sidelength lies
in `anisotropicBox hN p ω x₀ ρ`. -/
theorem ball_subset_anisotropicBox (hN : 1 ≤ N) {p : Fin N → ℝ} {ω : ℝ} {x₀ : E} {ρ δ : ℝ}
    (hδ : ∀ i : Fin N, δ ≤ ρ ^ (pMax hN p / p i) / ω ^ ((pMax hN p - p i) / p i)) :
    Metric.ball x₀ δ ⊆ (anisotropicBox hN p ω x₀ ρ : Set E) := by
  rw [anisotropicBox_def]; simpa only [WithLp.toLp_ofLp] using ball_subset_openBox hδ

end AnisotropicBox

section EssentialOscillation

variable {E : Type*} [MeasureSpace E]

/-- Essential supremum of `u : E → ℝ` on a set `S : Set E` with respect to `volume`. -/
@[expose] def essSupOn (S : Set E) (u : E → ℝ) : ℝ := essSup u (volume.restrict S)

/-- Essential infimum of `u : E → ℝ` on a set `S : Set E` with respect to `volume`. -/
@[expose] def essInfOn (S : Set E) (u : E → ℝ) : ℝ := essInf u (volume.restrict S)

/-- Essential oscillation `essSupOn S u - essInfOn S u` of `u : E → ℝ` on `S : Set E`. -/
@[expose] def essOscOn (S : Set E) (u : E → ℝ) : ℝ := essSupOn S u - essInfOn S u

/-- Definitional unfolding of `essSupOn`. -/
theorem essSupOn_def (S : Set E) (u : E → ℝ) : essSupOn S u = essSup u (volume.restrict S) := rfl

/-- Definitional unfolding of `essInfOn`. -/
theorem essInfOn_def (S : Set E) (u : E → ℝ) : essInfOn S u = essInf u (volume.restrict S) := rfl

/-- Definitional unfolding of `essOscOn`. -/
theorem essOscOn_def (S : Set E) (u : E → ℝ) : essOscOn S u = essSupOn S u - essInfOn S u := rfl

/-- Congruence of `essSupOn` under almost-everywhere equality on `S`. -/
theorem essSupOn_congr_ae {S : Set E} {u v : E → ℝ} (huv : u =ᵐ[volume.restrict S] v) :
    essSupOn S u = essSupOn S v := essSup_congr_ae huv

/-- Congruence of `essInfOn` under almost-everywhere equality on `S`. -/
theorem essInfOn_congr_ae {S : Set E} {u v : E → ℝ} (huv : u =ᵐ[volume.restrict S] v) :
    essInfOn S u = essInfOn S v := essInf_congr_ae huv

/-- Congruence of `essOscOn` under almost-everywhere equality on `S`. -/
theorem essOscOn_congr_ae {S : Set E} {u v : E → ℝ} (huv : u =ᵐ[volume.restrict S] v) :
    essOscOn S u = essOscOn S v := by
  rw [essOscOn_def, essOscOn_def, essSupOn_congr_ae huv, essInfOn_congr_ae huv]

/-- Almost everywhere on `S`, `u x ∈ [essInfOn S u, essSupOn S u]` whenever `u` is essentially
bounded above and below on `S`. -/
theorem ae_mem_Icc_essInf_essSup {S : Set E} {u : E → ℝ}
    (hup : ∃ b : ℝ, ∀ᵐ x ∂volume.restrict S, u x ≤ b)
    (hlo : ∃ a : ℝ, ∀ᵐ x ∂volume.restrict S, a ≤ u x) :
    ∀ᵐ x ∂volume.restrict S, u x ∈ Set.Icc (essInfOn S u) (essSupOn S u) := by
  have hb₁ : Filter.IsBoundedUnder (· ≤ ·) (ae (volume.restrict S)) u := ⟨_, hup.choose_spec⟩
  have hb₂ : Filter.IsBoundedUnder (· ≥ ·) (ae (volume.restrict S)) u := ⟨_, hlo.choose_spec⟩
  filter_upwards [ae_essInf_le hb₂, ae_le_essSup hb₁] with x hx₁ hx₂
  exact ⟨hx₁, hx₂⟩

/-- Nonnegativity of `essOscOn S u` on sets of positive measure for essentially bounded `u`. -/
theorem essOscOn_nonneg {S : Set E} (hS : volume S ≠ 0) {u : E → ℝ}
    (hup : ∃ b : ℝ, ∀ᵐ x ∂volume.restrict S, u x ≤ b)
    (hlo : ∃ a : ℝ, ∀ᵐ x ∂volume.restrict S, a ≤ u x) : 0 ≤ essOscOn S u := by
  have _ : (ae (volume.restrict S)).NeBot := ae_restrict_neBot.2 hS
  rw [essOscOn_def, essSupOn_def, essInfOn_def]
  exact sub_nonneg.2 (Filter.liminf_le_limsup ⟨_, hup.choose_spec⟩ ⟨_, hlo.choose_spec⟩)

/-- Monotonicity of `essSupOn` under `S₁ ⊆ S₂` when `volume S₁ ≠ 0` and `u` is essentially bounded
on `S₂`. -/
theorem essSupOn_mono {S₁ S₂ : Set E} (hS : S₁ ⊆ S₂) (hS₁ : volume S₁ ≠ 0) {u : E → ℝ}
    (hup : ∃ b : ℝ, ∀ᵐ x ∂volume.restrict S₂, u x ≤ b)
    (hlo : ∃ a : ℝ, ∀ᵐ x ∂volume.restrict S₂, a ≤ u x) : essSupOn S₁ u ≤ essSupOn S₂ u := by
  have _ : (ae (volume.restrict S₁)).NeBot := ae_restrict_neBot.2 hS₁
  have hco : Filter.IsCoboundedUnder (· ≤ ·) (ae (volume.restrict S₁)) u :=
    Filter.isCoboundedUnder_le_of_eventually_le _
      (ae_restrict_of_ae_restrict_of_subset hS hlo.choose_spec)
  rw [essSupOn_def, essSupOn_def]
  exact essSup_mono_measure (Measure.absolutelyContinuous_of_le (Measure.restrict_mono hS le_rfl))
    hco ⟨_, hup.choose_spec⟩

/-- Antitonicity of `essInfOn` under `S₁ ⊆ S₂` when `volume S₁ ≠ 0` and `u` is essentially bounded
on `S₂`. -/
theorem essInfOn_anti {S₁ S₂ : Set E} (hS : S₁ ⊆ S₂) (hS₁ : volume S₁ ≠ 0) {u : E → ℝ}
    (hup : ∃ b : ℝ, ∀ᵐ x ∂volume.restrict S₂, u x ≤ b)
    (hlo : ∃ a : ℝ, ∀ᵐ x ∂volume.restrict S₂, a ≤ u x) : essInfOn S₂ u ≤ essInfOn S₁ u := by
  have _ : (ae (volume.restrict S₁)).NeBot := ae_restrict_neBot.2 hS₁
  have hco : Filter.IsCoboundedUnder (· ≥ ·) (ae (volume.restrict S₁)) u :=
    Filter.isCoboundedUnder_ge_of_eventually_le _
      (ae_restrict_of_ae_restrict_of_subset hS hup.choose_spec)
  rw [essInfOn_def, essInfOn_def]
  exact essInf_antitone_measure
    (Measure.absolutelyContinuous_of_le (Measure.restrict_mono hS le_rfl))
    ⟨_, hlo.choose_spec⟩ hco

/-- Monotonicity of `essOscOn` under `S₁ ⊆ S₂` when `volume S₁ ≠ 0` and `u` is essentially bounded
above and below on `S₂`. -/
theorem essOscOn_mono {S₁ S₂ : Set E} (hS : S₁ ⊆ S₂) (hS₁ : volume S₁ ≠ 0) {u : E → ℝ}
    (hup : ∃ b : ℝ, ∀ᵐ x ∂volume.restrict S₂, u x ≤ b)
    (hlo : ∃ a : ℝ, ∀ᵐ x ∂volume.restrict S₂, a ≤ u x) : essOscOn S₁ u ≤ essOscOn S₂ u := by
  have _ : (ae (volume.restrict S₁)).NeBot := ae_restrict_neBot.2 hS₁
  rw [essOscOn_def, essOscOn_def, essSupOn_def, essInfOn_def, essSupOn_def, essInfOn_def]
  exact essSup_sub_essInf_mono_measure
    (Measure.absolutelyContinuous_of_le (Measure.restrict_mono hS le_rfl))
    ⟨_, hup.choose_spec⟩ ⟨_, hlo.choose_spec⟩

/-- Monotonicity of `essOscOn` under `S₁ ⊆ S₂` from a symmetric a.e. bound `|u| ≤ M` on `S₂`. -/
theorem essOscOn_mono_of_abs_le {S₁ S₂ : Set E} (hS : S₁ ⊆ S₂) (hS₁ : volume S₁ ≠ 0)
    {u : E → ℝ} {M : ℝ} (hM : ∀ᵐ x ∂volume.restrict S₂, |u x| ≤ M) :
    essOscOn S₁ u ≤ essOscOn S₂ u :=
  essOscOn_mono hS hS₁ ⟨M, hM.mono fun _ hx ↦ (abs_le.1 hx).2⟩
    ⟨-M, hM.mono fun _ hx ↦ (abs_le.1 hx).1⟩

/-- A function taking values a.e. in `[a, b]` on `S` (`volume S ≠ 0`) has `essOscOn S u ≤ b - a`.
-/
theorem essOscOn_le_of_ae_mem_Icc {S : Set E} (hS : volume S ≠ 0) {u : E → ℝ} {a b : ℝ}
    (hu : ∀ᵐ x ∂volume.restrict S, u x ∈ Set.Icc a b) : essOscOn S u ≤ b - a := by
  have _ : (ae (volume.restrict S)).NeBot := ae_restrict_neBot.2 hS
  rw [essOscOn_def, essSupOn_def, essInfOn_def]
  exact essSup_sub_essInf_le (m := a) (L := b - a) (by simpa only [add_sub_cancel] using hu)

/-- Monotonicity of `essOscOn` between nonempty open sets for an open-positive measure. -/
theorem essOscOn_mono_opens [TopologicalSpace E]
    [(volume : Measure E).IsOpenPosMeasure] {U V : Opens E} (hUV : U ≤ V)
    (hU : (U : Set E).Nonempty) {u : E → ℝ}
    (hup : ∃ b : ℝ, ∀ᵐ x ∂volume.restrict V, u x ≤ b)
    (hlo : ∃ a : ℝ, ∀ᵐ x ∂volume.restrict V, a ≤ u x) :
    essOscOn (U : Set E) u ≤ essOscOn (V : Set E) u :=
  essOscOn_mono hUV (U.isOpen.measure_pos volume hU).ne' hup hlo

/-- Continuity bridge on `EuclideanSpace ℝ (Fin N)`: vanishing of `essOscOn` on Euclidean balls
implies continuity of `TauCeti.MeasureTheory.preciseRepresentative volume u` on `Ω`. -/
theorem continuousOn_preciseRepresentative_of_essOscOn_ball {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : LocallyIntegrableOn u (Ω : Set (EuclideanSpace ℝ (Fin N))) volume)
    (hosc : ∀ x₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))), ∀ ε > 0,
      ∃ r > 0, (∃ b : ℝ, ∀ᵐ y ∂(volume : Measure _).restrict (Metric.ball x₀ r), u y ≤ b) ∧
        (∃ a : ℝ, ∀ᵐ y ∂(volume : Measure _).restrict (Metric.ball x₀ r), a ≤ u y) ∧
        essOscOn (Metric.ball x₀ r) u ≤ ε) :
    ContinuousOn (TauCeti.MeasureTheory.preciseRepresentative volume u)
      (Ω : Set (EuclideanSpace ℝ (Fin N))) := by
  refine continuousOn_preciseRepresentative_of_osc hu fun x₀ hx₀ ε hε ↦ ?_
  obtain ⟨r, hr, hup, hlo, hoscle⟩ := hosc x₀ hx₀ ε hε
  exact ⟨r, hr, essInfOn (Metric.ball x₀ r) u, essSupOn (Metric.ball x₀ r) u,
    by simpa only [essOscOn_def] using hoscle, ae_mem_Icc_essInf_essSup hup hlo⟩

/-- Continuity bridge on `EuclideanSpace ℝ (Fin N)`: vanishing of `essOscOn` on open cubes
implies continuity of `TauCeti.MeasureTheory.preciseRepresentative volume u` on `Ω`. -/
theorem continuousOn_preciseRepresentative_of_essOscOn_openCube {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : LocallyIntegrableOn u (Ω : Set (EuclideanSpace ℝ (Fin N))) volume)
    (hosc : ∀ x₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))), ∀ ε > 0,
      ∃ r > 0,
        (∃ b : ℝ, ∀ᵐ y ∂(volume : Measure _).restrict (openCube x₀.ofLp r : Set _), u y ≤ b) ∧
        (∃ a : ℝ, ∀ᵐ y ∂(volume : Measure _).restrict (openCube x₀.ofLp r : Set _), a ≤ u y) ∧
        essOscOn (openCube x₀.ofLp r : Set (EuclideanSpace ℝ (Fin N))) u ≤ ε) :
    ContinuousOn (TauCeti.MeasureTheory.preciseRepresentative volume u)
      (Ω : Set (EuclideanSpace ℝ (Fin N))) := by
  refine continuousOn_preciseRepresentative_of_osc hu fun x₀ hx₀ ε hε ↦ ?_
  obtain ⟨r, hr, hup, hlo, hoscle⟩ := hosc x₀ hx₀ ε hε
  refine ⟨r, hr, essInfOn (openCube x₀.ofLp r : Set _) u,
    essSupOn (openCube x₀.ofLp r : Set _) u, by simpa only [essOscOn_def] using hoscle, ?_⟩
  exact ae_restrict_of_ae_restrict_of_subset (ball_subset_openCube_ofLp x₀ r)
    (ae_mem_Icc_essInf_essSup hup hlo)

end EssentialOscillation

/-! ### Truncated Wolff Potential and Oscillation Modulus -/

section WolffAndTheta

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

/-- Measure `|f| dx` restricted to `Ω` (i.e., `f` extended by `0` outside `Ω`). -/
@[expose] def zeroExtAbsMeasure (Ω : Opens E) (f : E → ℝ) : Measure E :=
  ((volume : Measure E).restrict (Ω : Set E)).withDensity fun x ↦ ENNReal.ofReal |f x|

/-- Definitional unfolding of `zeroExtAbsMeasure`. -/
theorem zeroExtAbsMeasure_def (Ω : Opens E) (f : E → ℝ) :
    zeroExtAbsMeasure Ω f =
      ((volume : Measure E).restrict (Ω : Set E)).withDensity fun x ↦ ENNReal.ofReal |f x| := rfl

/-- Evaluation of `zeroExtAbsMeasure` on measurable sets. -/
@[simp, grind =]
theorem zeroExtAbsMeasure_apply (Ω : Opens E) (f : E → ℝ) {S : Set E} (hS : MeasurableSet S) :
    zeroExtAbsMeasure Ω f S = ∫⁻ x in S, ENNReal.ofReal |f x| ∂(volume.restrict Ω) :=
  withDensity_apply _ hS

/-- The zero function induces the zero measure `zeroExtAbsMeasure Ω 0 = 0`. -/
@[simp, grind =]
theorem zeroExtAbsMeasure_zero (Ω : Opens E) : zeroExtAbsMeasure Ω 0 = 0 := by
  rw [zeroExtAbsMeasure_def]; simp

/-- Congruence of `zeroExtAbsMeasure` under almost-everywhere equality on `Ω`. -/
theorem zeroExtAbsMeasure_congr_ae {Ω : Opens E} {f g : E → ℝ}
    (hfg : f =ᵐ[(volume : Measure E).restrict Ω] g) :
    zeroExtAbsMeasure Ω f = zeroExtAbsMeasure Ω g :=
  withDensity_congr_ae (hfg.mono fun x hx ↦ by simp [hx])

/-- Exact formula for `zeroExtAbsMeasure Ω f` on a set `S` when `f` is integrable on `S ∩ Ω`. -/
theorem zeroExtAbsMeasure_apply_eq_ofReal {Ω : Opens E} {f : E → ℝ} {S : Set E}
    (hS : MeasurableSet S) (hf : IntegrableOn f (S ∩ (Ω : Set E)) volume) :
    zeroExtAbsMeasure Ω f S = ENNReal.ofReal (∫ x in S ∩ (Ω : Set E), |f x| ∂volume) := by
  rw [zeroExtAbsMeasure_apply Ω f hS, Measure.restrict_restrict hS]
  exact (ofReal_integral_eq_lintegral_ofReal hf.abs (ae_of_all _ fun _ ↦ abs_nonneg _)).symm

/-- Uniform ball truncated Wolff potential `W^{|f|}_{1,N}(ρ) = sup_{x ∈ Ω} W^{|f|}_{1,N}(x, ρ)`.
-/
@[expose] def supWolffPotential (Ω : Opens E) (f : E → ℝ) (ρ : ℝ) : ℝ≥0∞ :=
  ⨆ x ∈ (Ω : Set E), truncatedWolffPotential (zeroExtAbsMeasure Ω f) 1 N N ρ x

/-- Definitional unfolding of `supWolffPotential`. -/
theorem supWolffPotential_def (Ω : Opens E) (f : E → ℝ) (ρ : ℝ) :
    supWolffPotential Ω f ρ =
      ⨆ x ∈ (Ω : Set E), truncatedWolffPotential (zeroExtAbsMeasure Ω f) 1 N N ρ x := rfl

/-- For `ρ ≤ 0`, `supWolffPotential Ω f ρ = 0`. -/
@[simp]
theorem supWolffPotential_of_nonpos (Ω : Opens E) (f : E → ℝ) {ρ : ℝ} (hρ : ρ ≤ 0) :
    supWolffPotential Ω f ρ = 0 := by
  rw [supWolffPotential_def]; simp [truncatedWolffPotential_of_nonpos _ _ _ _ hρ]

/-- For `2 ≤ N`, the zero source has `supWolffPotential Ω 0 ρ = 0`. -/
@[simp]
theorem supWolffPotential_zero (hN : 2 ≤ N) (Ω : Opens E) (ρ : ℝ) :
    supWolffPotential Ω 0 ρ = 0 := by
  have h1N : (1 : ℝ) < N := by exact_mod_cast hN
  rw [supWolffPotential_def, zeroExtAbsMeasure_zero]; simp [truncatedWolffPotential_zero _ h1N]

/-- Monotonicity of `supWolffPotential` in the truncation radius `ρ`. -/
theorem supWolffPotential_mono (Ω : Opens E) (f : E → ℝ) {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) :
    supWolffPotential Ω f ρ₁ ≤ supWolffPotential Ω f ρ₂ :=
  iSup₂_mono fun x _ ↦ truncatedWolffPotential_mono_radius _ _ _ _ hρ x

/-- Pointwise domination of `truncatedWolffPotential` on `x ∈ Ω` by `supWolffPotential`. -/
theorem truncatedWolffPotential_le_supWolffPotential {Ω : Opens E} (f : E → ℝ) {x : E}
    (hx : x ∈ (Ω : Set E)) (ρ : ℝ) :
    truncatedWolffPotential (zeroExtAbsMeasure Ω f) 1 N N ρ x ≤ supWolffPotential Ω f ρ :=
  le_iSup₂ (f := fun y _ ↦ truncatedWolffPotential (zeroExtAbsMeasure Ω f) 1 N N ρ y) x hx

/-- Uniform vanishing hypothesis `lim_{ρ → 0⁺} W^{|f|}_{1,N}(ρ) = 0`. -/
@[expose] def IsWolffPotentialVanishing (Ω : Opens E) (f : E → ℝ) : Prop :=
  Tendsto (fun ρ ↦ supWolffPotential Ω f ρ) (𝓝[>] 0) (𝓝 0)

/-- Definitional unfolding of `IsWolffPotentialVanishing`. -/
theorem isWolffPotentialVanishing_def (Ω : Opens E) (f : E → ℝ) :
    IsWolffPotentialVanishing Ω f ↔
      Tendsto (fun ρ ↦ supWolffPotential Ω f ρ) (𝓝[>] 0) (𝓝 0) := Iff.rfl

/-- Characterization of `IsWolffPotentialVanishing`. -/
@[simp, grind =]
theorem isWolffPotentialVanishing_iff {Ω : Opens E} {f : E → ℝ} :
    IsWolffPotentialVanishing Ω f ↔
      Tendsto (fun ρ ↦ supWolffPotential Ω f ρ) (𝓝[>] 0) (𝓝 0) := Iff.rfl

/-- `f = 0` satisfies `IsWolffPotentialVanishing` for `2 ≤ N`. -/
theorem isWolffPotentialVanishing_zero (hN : 2 ≤ N) (Ω : Opens E) :
    IsWolffPotentialVanishing Ω 0 := by
  rw [isWolffPotentialVanishing_def]; simp only [supWolffPotential_zero hN]
  exact tendsto_const_nhds

private lemma tendsto_nhds_zero_iff_forall_lt_of_mono {g : ℝ → ℝ≥0∞}
    (hmono : ∀ {a b : ℝ}, a ≤ b → g a ≤ g b) :
    Tendsto g (𝓝[>] 0) (𝓝 0) ↔ ∀ ε : ℝ≥0∞, 0 < ε → ∃ ρ > 0, g ρ < ε := by
  rw [ENNReal.tendsto_nhds_zero]
  constructor
  · intro h ε hε
    let ε' : ℝ≥0∞ := min (ε / 2) 1
    have hε' : 0 < ε' := lt_min (ENNReal.half_pos hε.ne') zero_lt_one
    have hε'_lt : ε' < ε := by
      rcases eq_or_ne ε ⊤ with rfl | htop
      · exact (min_le_right _ _).trans_lt ENNReal.one_lt_top
      · exact (min_le_left _ _).trans_lt (ENNReal.half_lt_self hε.ne' htop)
    rcases Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 (h ε' hε'))
      with ⟨δ, hδ, hmem⟩
    have hpt : min δ 1 / 2 ∈ Ioo 0 δ := ⟨by positivity, by linarith [min_le_left δ 1]⟩
    refine ⟨min δ 1 / 2, hpt.1, (hmem ?_ hpt.1).trans_lt hε'_lt⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hpt.1]
    exact hpt.2
  · intro h ε hε
    obtain ⟨ρ, hρ, hlt⟩ := h ε hε
    refine eventually_nhdsWithin_iff.2 (Metric.eventually_nhds_iff.2 ⟨ρ, hρ, fun r hr hpos ↦ ?_⟩)
    rw [Real.dist_eq, sub_zero, abs_of_pos hpos] at hr
    exact (hmono hr.le).trans hlt.le

/-- Monotone `ε`-`ρ` characterization of `IsWolffPotentialVanishing Ω f`. -/
theorem tendsto_supWolffPotential_zero {Ω : Opens E} {f : E → ℝ} :
    IsWolffPotentialVanishing Ω f ↔
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ ρ > 0, supWolffPotential Ω f ρ < ε :=
  tendsto_nhds_zero_iff_forall_lt_of_mono fun h ↦ supWolffPotential_mono Ω f h

private lemma tendsto_const_mul_nhdsGT {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ρ : ℝ ↦ c * ρ) (𝓝[>] 0) (𝓝[>] 0) := by
  have hcont : Continuous fun ρ : ℝ ↦ c * ρ := continuous_const.mul continuous_id
  have h0 : Tendsto (fun ρ : ℝ ↦ c * ρ) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using hcont.tendsto 0
  exact tendsto_nhdsWithin_iff.2 ⟨h0.mono_left nhdsWithin_le_nhds,
    eventually_nhdsWithin_of_forall fun _ hρ ↦ mul_pos hc hρ⟩

/-- Doubling the radius preserves the `𝓝[>] 0` vanishing of `supWolffPotential`. -/
theorem IsWolffPotentialVanishing.tendsto_two_mul {Ω : Opens E} {f : E → ℝ}
    (hf : IsWolffPotentialVanishing Ω f) :
    Tendsto (fun ρ ↦ supWolffPotential Ω f (2 * ρ)) (𝓝[>] 0) (𝓝 0) :=
  hf.comp (tendsto_const_mul_nhdsGT two_pos)

/-- Under `IsWolffPotentialVanishing Ω f`, `(supWolffPotential Ω f ρ).toReal → 0` as `ρ → 0⁺`. -/
theorem IsWolffPotentialVanishing.tendsto_toReal {Ω : Opens E} {f : E → ℝ}
    (hf : IsWolffPotentialVanishing Ω f) :
    Tendsto (fun ρ ↦ (supWolffPotential Ω f ρ).toReal) (𝓝[>] 0) (𝓝 0) :=
  (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hf

/-- Under `IsWolffPotentialVanishing Ω f`, `supWolffPotential Ω f ρ < ⊤` for all sufficiently
small `ρ > 0`. -/
theorem IsWolffPotentialVanishing.eventually_lt_top {Ω : Opens E} {f : E → ℝ}
    (hf : IsWolffPotentialVanishing Ω f) :
    ∀ᶠ ρ in 𝓝[>] 0, supWolffPotential Ω f ρ < ⊤ :=
  hf.eventually (Iio_mem_nhds ENNReal.zero_lt_top)

/-- Cube-based radial $(1, N, N)$-Wolff integrand `(μ (openCube x.ofLp r)) ^ (1 / (N - 1)) / r`.
-/
@[expose] def cubeWolffIntegrand (μ : Measure E) (x : E) (r : ℝ) : ℝ≥0∞ :=
  (μ (openCube x.ofLp r : Set E)) ^ (1 / ((N : ℝ) - 1)) / ENNReal.ofReal r

/-- Definitional unfolding of `cubeWolffIntegrand`. -/
theorem cubeWolffIntegrand_def (μ : Measure E) (x : E) (r : ℝ) :
    cubeWolffIntegrand μ x r =
      (μ (openCube x.ofLp r : Set E)) ^ (1 / ((N : ℝ) - 1)) / ENNReal.ofReal r := rfl

/-- For `2 ≤ N`, the cube Wolff integrand of the zero measure vanishes identically. -/
@[simp, grind =]
theorem cubeWolffIntegrand_zero (hN : 2 ≤ N) (x : E) (r : ℝ) :
    cubeWolffIntegrand (0 : Measure E) x r = 0 := by
  have h1N : (1 : ℝ) < N := by exact_mod_cast hN
  rw [cubeWolffIntegrand_def, FunLike.coe_zero, Pi.zero_apply,
    ENNReal.zero_rpow_of_pos (div_pos one_pos (sub_pos.mpr h1N)), ENNReal.zero_div]

/-- Monotonicity of `cubeWolffIntegrand` in the measure `μ` for `2 ≤ N`. -/
theorem cubeWolffIntegrand_mono (hN : 2 ≤ N) {μ₁ μ₂ : Measure E} (hμ : μ₁ ≤ μ₂) (x : E) (r : ℝ) :
    cubeWolffIntegrand μ₁ x r ≤ cubeWolffIntegrand μ₂ x r := by
  have h1N : (1 : ℝ) < N := by exact_mod_cast hN
  rw [cubeWolffIntegrand_def, cubeWolffIntegrand_def]
  exact ENNReal.div_le_div_right (ENNReal.rpow_le_rpow (hμ _)
    (div_nonneg zero_le_one (sub_pos.mpr h1N).le)) _

/-- Cube-based $R$-truncated $(1, N, N)$-Wolff potential on $(0, R]$. -/
@[expose] def cubeWolffPotential (μ : Measure E) (R : ℝ) (x : E) : ℝ≥0∞ :=
  ∫⁻ r in Ioc (0 : ℝ) R, cubeWolffIntegrand μ x r

/-- Definitional unfolding of `cubeWolffPotential`. -/
theorem cubeWolffPotential_def (μ : Measure E) (R : ℝ) (x : E) :
    cubeWolffPotential μ R x = ∫⁻ r in Ioc (0 : ℝ) R, cubeWolffIntegrand μ x r := rfl

/-- For `R ≤ 0`, `cubeWolffPotential μ R x = 0`. -/
@[simp, grind =]
theorem cubeWolffPotential_of_nonpos (μ : Measure E) {R : ℝ} (hR : R ≤ 0) (x : E) :
    cubeWolffPotential μ R x = 0 := by
  rw [cubeWolffPotential_def, Ioc_eq_empty_of_le hR, Measure.restrict_empty, lintegral_zero_measure]

/-- For `2 ≤ N`, the cube Wolff potential of the zero measure vanishes identically. -/
@[simp, grind =]
theorem cubeWolffPotential_zero (hN : 2 ≤ N) (R : ℝ) (x : E) :
    cubeWolffPotential (0 : Measure E) R x = 0 := by
  simp [cubeWolffPotential_def, cubeWolffIntegrand_zero hN]

/-- Monotonicity of `cubeWolffPotential` in the measure `μ` for `2 ≤ N`. -/
theorem cubeWolffPotential_mono (hN : 2 ≤ N) {μ₁ μ₂ : Measure E} (hμ : μ₁ ≤ μ₂) (R : ℝ) (x : E) :
    cubeWolffPotential μ₁ R x ≤ cubeWolffPotential μ₂ R x :=
  lintegral_mono fun r ↦ cubeWolffIntegrand_mono hN hμ x r

/-- Monotonicity of `cubeWolffPotential` in the truncation radius `R`. -/
theorem cubeWolffPotential_mono_radius (μ : Measure E) {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) (x : E) :
    cubeWolffPotential μ R₁ x ≤ cubeWolffPotential μ R₂ x :=
  lintegral_mono_set (Ioc_subset_Ioc_right hR)

/-- Uniform cube-based truncated Wolff potential `sup_{x ∈ Ω} cubeWolffPotential (|f| dx) ρ x`.
-/
@[expose] def supCubeWolffPotential (Ω : Opens E) (f : E → ℝ) (ρ : ℝ) : ℝ≥0∞ :=
  ⨆ x ∈ (Ω : Set E), cubeWolffPotential (zeroExtAbsMeasure Ω f) ρ x

/-- Definitional unfolding of `supCubeWolffPotential`. -/
theorem supCubeWolffPotential_def (Ω : Opens E) (f : E → ℝ) (ρ : ℝ) :
    supCubeWolffPotential Ω f ρ =
      ⨆ x ∈ (Ω : Set E), cubeWolffPotential (zeroExtAbsMeasure Ω f) ρ x := rfl

/-- For `ρ ≤ 0`, `supCubeWolffPotential Ω f ρ = 0`. -/
@[simp]
theorem supCubeWolffPotential_of_nonpos (Ω : Opens E) (f : E → ℝ) {ρ : ℝ} (hρ : ρ ≤ 0) :
    supCubeWolffPotential Ω f ρ = 0 := by
  rw [supCubeWolffPotential_def]; simp [cubeWolffPotential_of_nonpos _ hρ]

/-- For `2 ≤ N`, the zero source has `supCubeWolffPotential Ω 0 ρ = 0`. -/
@[simp]
theorem supCubeWolffPotential_zero (hN : 2 ≤ N) (Ω : Opens E) (ρ : ℝ) :
    supCubeWolffPotential Ω 0 ρ = 0 := by
  rw [supCubeWolffPotential_def, zeroExtAbsMeasure_zero]; simp [cubeWolffPotential_zero hN]

/-- Monotonicity of `supCubeWolffPotential` in the truncation radius `ρ`. -/
theorem supCubeWolffPotential_mono (Ω : Opens E) (f : E → ℝ) {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) :
    supCubeWolffPotential Ω f ρ₁ ≤ supCubeWolffPotential Ω f ρ₂ :=
  iSup₂_mono fun x _ ↦ cubeWolffPotential_mono_radius _ hρ x

/-- Pointwise domination of `cubeWolffPotential` on `x ∈ Ω` by `supCubeWolffPotential`. -/
theorem cubeWolffPotential_le_supCubeWolffPotential {Ω : Opens E} (f : E → ℝ) {x : E}
    (hx : x ∈ (Ω : Set E)) (ρ : ℝ) :
    cubeWolffPotential (zeroExtAbsMeasure Ω f) ρ x ≤ supCubeWolffPotential Ω f ρ :=
  le_iSup₂ (f := fun y _ ↦ cubeWolffPotential (zeroExtAbsMeasure Ω f) ρ y) x hx

/-- Uniform vanishing hypothesis `lim_{ρ → 0⁺} supCubeWolffPotential Ω f ρ = 0`. -/
@[expose] def IsCubeWolffPotentialVanishing (Ω : Opens E) (f : E → ℝ) : Prop :=
  Tendsto (fun ρ ↦ supCubeWolffPotential Ω f ρ) (𝓝[>] 0) (𝓝 0)

/-- Definitional unfolding of `IsCubeWolffPotentialVanishing`. -/
theorem isCubeWolffPotentialVanishing_def (Ω : Opens E) (f : E → ℝ) :
    IsCubeWolffPotentialVanishing Ω f ↔
      Tendsto (fun ρ ↦ supCubeWolffPotential Ω f ρ) (𝓝[>] 0) (𝓝 0) := Iff.rfl

/-- Characterization of `IsCubeWolffPotentialVanishing`. -/
@[simp, grind =]
theorem isCubeWolffPotentialVanishing_iff {Ω : Opens E} {f : E → ℝ} :
    IsCubeWolffPotentialVanishing Ω f ↔
      Tendsto (fun ρ ↦ supCubeWolffPotential Ω f ρ) (𝓝[>] 0) (𝓝 0) := Iff.rfl

/-- `f = 0` satisfies `IsCubeWolffPotentialVanishing` for `2 ≤ N`. -/
theorem isCubeWolffPotentialVanishing_zero (hN : 2 ≤ N) (Ω : Opens E) :
    IsCubeWolffPotentialVanishing Ω 0 := by
  rw [isCubeWolffPotentialVanishing_def]; simp only [supCubeWolffPotential_zero hN]
  exact tendsto_const_nhds

/-- Doubling the radius preserves the `𝓝[>] 0` vanishing of `supCubeWolffPotential`. -/
theorem IsCubeWolffPotentialVanishing.tendsto_two_mul {Ω : Opens E} {f : E → ℝ}
    (hf : IsCubeWolffPotentialVanishing Ω f) :
    Tendsto (fun ρ ↦ supCubeWolffPotential Ω f (2 * ρ)) (𝓝[>] 0) (𝓝 0) :=
  hf.comp (tendsto_const_mul_nhdsGT two_pos)

/-- Under `IsCubeWolffPotentialVanishing Ω f`, `supCubeWolffPotential Ω f ρ < ⊤` eventually as
`ρ → 0⁺`. -/
theorem IsCubeWolffPotentialVanishing.eventually_lt_top {Ω : Opens E} {f : E → ℝ}
    (hf : IsCubeWolffPotentialVanishing Ω f) :
    ∀ᶠ ρ in 𝓝[>] 0, supCubeWolffPotential Ω f ρ < ⊤ :=
  hf.eventually (Iio_mem_nhds ENNReal.zero_lt_top)

/-- Lower comparability of `cubeWolffPotential` by `truncatedWolffPotential` for `2 ≤ N`
(from `ball_subset_openCube_ofLp`). -/
theorem truncatedWolffPotential_le_cubeWolffPotential (hN : 2 ≤ N) (μ : Measure E) (R : ℝ)
    (x : E) : truncatedWolffPotential μ 1 N N R x ≤ cubeWolffPotential μ R x := by
  have h1N : (1 : ℝ) < N := by exact_mod_cast hN
  rw [truncatedWolffPotential_def, cubeWolffPotential_def]
  refine setLIntegral_mono_ae' measurableSet_Ioc (Eventually.of_forall fun r _ ↦ ?_)
  rw [wolffIntegrand_def, cubeWolffIntegrand_def, one_mul, sub_self, Real.rpow_zero,
    ENNReal.ofReal_one, mul_one]
  exact ENNReal.div_le_div_right (ENNReal.rpow_le_rpow
    (measure_mono (ball_subset_openCube_ofLp x r)) (div_nonneg zero_le_one (sub_pos.mpr h1N).le)) _

/-- Upper comparability of `cubeWolffPotential` by `truncatedWolffPotential` at radius
`Real.sqrt N * R` for `2 ≤ N` (via `openCube_subset_ball` and radial rescaling). -/
theorem cubeWolffPotential_le_truncatedWolffPotential (hN : 2 ≤ N) (μ : Measure E) (R : ℝ)
    (x : E) :
    cubeWolffPotential μ R x ≤ truncatedWolffPotential μ 1 N N (Real.sqrt N * R) x := by
  have h1N : (1 : ℝ) < N := by exact_mod_cast hN
  have hc_pos : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < N))
  have _ : NeZero N := ⟨by omega⟩
  rcases le_or_gt R 0 with hR | hR
  · simp [cubeWolffPotential_of_nonpos _ hR]
  set c := Real.sqrt N
  have hpt : ∀ r ∈ Ioc (0 : ℝ) R,
      cubeWolffIntegrand μ x r ≤ ENNReal.ofReal c * wolffIntegrand μ 1 N N x (c * r) := by
    intro r _
    rw [cubeWolffIntegrand_def, wolffIntegrand_def, one_mul, sub_self, Real.rpow_zero,
      ENNReal.ofReal_one, mul_one]
    have hsub : (openCube x.ofLp r : Set E) ⊆ Metric.ball x (c * r) := by
      simpa only [WithLp.toLp_ofLp] using openCube_subset_ball x.ofLp r
    have hpow : (μ (openCube x.ofLp r : Set E)) ^ (1 / ((N : ℝ) - 1)) ≤
        (μ (Metric.ball x (c * r))) ^ (1 / ((N : ℝ) - 1)) :=
      ENNReal.rpow_le_rpow (measure_mono hsub) (div_nonneg zero_le_one (sub_pos.mpr h1N).le)
    have hmul : ENNReal.ofReal c * ((μ (Metric.ball x (c * r))) ^ (1 / ((N : ℝ) - 1)) /
        ENNReal.ofReal (c * r)) =
        (μ (Metric.ball x (c * r))) ^ (1 / ((N : ℝ) - 1)) / ENNReal.ofReal r := by
      rw [ENNReal.ofReal_mul hc_pos.le, div_eq_mul_inv, div_eq_mul_inv,
        ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.2 hc_pos).ne') (Or.inl ENNReal.ofReal_ne_top)]
      calc ENNReal.ofReal c * (μ (Metric.ball x (c * r)) ^ (1 / ((N : ℝ) - 1)) *
            ((ENNReal.ofReal c)⁻¹ * (ENNReal.ofReal r)⁻¹))
          = μ (Metric.ball x (c * r)) ^ (1 / ((N : ℝ) - 1)) *
              ((ENNReal.ofReal c * (ENNReal.ofReal c)⁻¹) * (ENNReal.ofReal r)⁻¹) := by ring
        _ = μ (Metric.ball x (c * r)) ^ (1 / ((N : ℝ) - 1)) * (ENNReal.ofReal r)⁻¹ := by
              rw [ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 hc_pos).ne' ENNReal.ofReal_ne_top,
                one_mul]
    rw [hmul]; exact ENNReal.div_le_div_right hpow _
  have hle_int : cubeWolffPotential μ R x ≤
      ENNReal.ofReal c * ∫⁻ r in Ioc (0 : ℝ) R, wolffIntegrand μ 1 N N x (c * r) := by
    rw [cubeWolffPotential_def, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_mono_ae' measurableSet_Ioc (Eventually.of_forall hpt)
  have hmeas_w : Measurable (wolffIntegrand μ 1 N N x) := by
    have hball : Measurable fun r : ℝ ↦ μ (Metric.ball x r) :=
      Monotone.measurable fun _ _ hr ↦ measure_mono (Metric.ball_subset_ball hr)
    rw [show wolffIntegrand μ 1 N N x =
        fun r ↦ (μ (Metric.ball x r) * ENNReal.ofReal (r ^ ((1 : ℝ) * N - N))) ^
          (1 / ((N : ℝ) - 1)) / ENNReal.ofReal r from funext fun r ↦ wolffIntegrand_def _ _ _ _ _ r]
    exact ((hball.mul (by fun_prop)).pow_const _).div (by fun_prop)
  have hind : ∀ r : ℝ,
      (Ioc (0 : ℝ) R).indicator (fun t ↦ wolffIntegrand μ 1 N N x (c * t)) r =
        (Ioc (0 : ℝ) (c * R)).indicator (wolffIntegrand μ 1 N N x) (c * r) := by
    intro r
    by_cases hr : r ∈ Ioc (0 : ℝ) R
    · have hcr : c * r ∈ Ioc (0 : ℝ) (c * R) :=
        ⟨mul_pos hc_pos hr.1, mul_le_mul_of_nonneg_left hr.2 hc_pos.le⟩
      simp [Set.indicator_of_mem hr, Set.indicator_of_mem hcr]
    · have hcr : c * r ∉ Ioc (0 : ℝ) (c * R) := fun hmem ↦
        hr ⟨pos_of_mul_pos_right hmem.1 hc_pos.le, le_of_mul_le_mul_left hmem.2 hc_pos⟩
      simp [Set.indicator_of_notMem hr, Set.indicator_of_notMem hcr]
  have hscale : ENNReal.ofReal c * ∫⁻ r in Ioc (0 : ℝ) R, wolffIntegrand μ 1 N N x (c * r) =
      truncatedWolffPotential μ 1 N N (c * R) x := by
    rw [truncatedWolffPotential_def, ← lintegral_indicator measurableSet_Ioc,
      ← lintegral_indicator measurableSet_Ioc]
    simp_rw [hind]
    have hvol := Real.smul_map_volume_mul_left hc_pos.ne'
    rw [abs_of_pos hc_pos] at hvol
    conv_rhs => rw [← hvol]
    rw [lintegral_smul_measure, smul_eq_mul,
      lintegral_map (hmeas_w.indicator measurableSet_Ioc) (measurable_const_mul c)]
  exact hle_int.trans_eq hscale

/-- Uniform lower comparability `supWolffPotential Ω f R ≤ supCubeWolffPotential Ω f R` for `2 ≤ N`.
-/
theorem supWolffPotential_le_supCubeWolffPotential (hN : 2 ≤ N) (Ω : Opens E) (f : E → ℝ)
    (R : ℝ) : supWolffPotential Ω f R ≤ supCubeWolffPotential Ω f R :=
  iSup₂_mono fun x _ ↦ truncatedWolffPotential_le_cubeWolffPotential hN _ R x

/-- Uniform upper comparability
`supCubeWolffPotential Ω f R ≤ supWolffPotential Ω f (Real.sqrt N * R)` for `2 ≤ N`. -/
theorem supCubeWolffPotential_le_supWolffPotential (hN : 2 ≤ N) (Ω : Opens E) (f : E → ℝ)
    (R : ℝ) : supCubeWolffPotential Ω f R ≤ supWolffPotential Ω f (Real.sqrt N * R) :=
  iSup₂_mono fun x _ ↦ cubeWolffPotential_le_truncatedWolffPotential hN _ R x

/-- Equivalence of ball-based and cube-based uniform Wolff vanishing for `2 ≤ N`. -/
theorem isCubeWolffPotentialVanishing_iff_isWolffPotentialVanishing (hN : 2 ≤ N) (Ω : Opens E)
    (f : E → ℝ) : IsCubeWolffPotentialVanishing Ω f ↔ IsWolffPotentialVanishing Ω f := by
  constructor
  · exact fun hc ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc
      (fun _ ↦ zero_le) (fun ρ ↦ supWolffPotential_le_supCubeWolffPotential hN Ω f ρ)
  · intro hball
    have hc_pos : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < N))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hball.comp (tendsto_const_mul_nhdsGT hc_pos)) (fun _ ↦ zero_le)
      (fun ρ ↦ supCubeWolffPotential_le_supWolffPotential hN Ω f ρ)

/-- Right-hand side `θ(ρ)^{γ₀}` of the anisotropic oscillation modulus in `ℝ≥0∞`:
`∑ i, ‖∂_i u‖_{L^{p_i}(B_ρ(x₀) ∩ Ω)} + supCubeWolffPotential Ω f (2 * ρ) + ρ`. -/
@[expose] def anisotropicThetaPow (Ω : Opens E) (f : E → ℝ) (p : Fin N → ℝ)
    (u : W1p (volume : Measure E) Ω 1) (x₀ : E) (ρ : ℝ) : ℝ≥0∞ :=
  (∑ i : Fin N, eLpNorm (partialDeriv i u) (ENNReal.ofReal (p i))
    (((volume : Measure E).restrict (Ω : Set E)).restrict (openCube x₀.ofLp ρ : Set E))) +
    supCubeWolffPotential Ω f (2 * ρ) + ENNReal.ofReal ρ

/-- Definitional unfolding of `anisotropicThetaPow`. -/
theorem anisotropicThetaPow_def (Ω : Opens E) (f : E → ℝ) (p : Fin N → ℝ)
    (u : W1p (volume : Measure E) Ω 1) (x₀ : E) (ρ : ℝ) :
    anisotropicThetaPow Ω f p u x₀ ρ =
      (∑ i : Fin N, eLpNorm (partialDeriv i u) (ENNReal.ofReal (p i))
        (((volume : Measure E).restrict (Ω : Set E)).restrict (openCube x₀.ofLp ρ : Set E))) +
        supCubeWolffPotential Ω f (2 * ρ) + ENNReal.ofReal ρ := rfl

/-- Monotonicity of `anisotropicThetaPow` in the radius `ρ`. -/
theorem anisotropicThetaPow_mono (Ω : Opens E) (f : E → ℝ) (p : Fin N → ℝ)
    (u : W1p (volume : Measure E) Ω 1) (x₀ : E) {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) :
    anisotropicThetaPow Ω f p u x₀ ρ₁ ≤ anisotropicThetaPow Ω f p u x₀ ρ₂ := by
  rw [anisotropicThetaPow_def, anisotropicThetaPow_def]
  have hcube : (openCube x₀.ofLp ρ₁ : Set E) ⊆ (openCube x₀.ofLp ρ₂ : Set E) := by
    rw [openCube_def, openCube_def]; exact preimage_mono (Metric.ball_subset_ball hρ)
  refine add_le_add (add_le_add ?_ (supCubeWolffPotential_mono Ω f (by linarith)))
    (ENNReal.ofReal_le_ofReal hρ)
  exact Finset.sum_le_sum fun i _ ↦ eLpNorm_mono_measure _ (Measure.restrict_mono hcube le_rfl)

/-- When `openCube x₀.ofLp ρ ⊆ Ω`, the restricted `L^{p_i}` seminorms in `anisotropicThetaPow`
collapse to `volume.restrict (openCube x₀.ofLp ρ)`. -/
theorem anisotropicThetaPow_eq_of_subset {Ω : Opens E} (f : E → ℝ) (p : Fin N → ℝ)
    (u : W1p (volume : Measure E) Ω 1) {x₀ : E} {ρ : ℝ}
    (hsub : (openCube x₀.ofLp ρ : Set E) ⊆ (Ω : Set E)) :
    anisotropicThetaPow Ω f p u x₀ ρ =
      (∑ i : Fin N, eLpNorm (partialDeriv i u) (ENNReal.ofReal (p i))
        ((volume : Measure E).restrict (openCube x₀.ofLp ρ : Set E))) +
        supCubeWolffPotential Ω f (2 * ρ) + ENNReal.ofReal ρ := by
  rw [anisotropicThetaPow_def]; congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Measure.restrict_restrict_of_subset hsub]

/-- Finiteness of `anisotropicThetaPow` whenever `u ∈ W^{1,p}(Ω)` and
`supCubeWolffPotential Ω f (2 * ρ) < ⊤`. -/
theorem anisotropicThetaPow_lt_top {Ω : Opens E} {f : E → ℝ} {p : Fin N → ℝ}
    {u : W1p (volume : Measure E) Ω 1} (hu : MemAnisotropicW1p Ω p u) (x₀ : E) {ρ : ℝ}
    (hf : supCubeWolffPotential Ω f (2 * ρ) < ⊤) : anisotropicThetaPow Ω f p u x₀ ρ < ⊤ := by
  rw [anisotropicThetaPow_def]
  refine ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨?_, hf⟩, ENNReal.ofReal_lt_top⟩
  refine ENNReal.sum_lt_top.2 fun i _ ↦ ?_
  have hle : ((volume : Measure E).restrict (Ω : Set E)).restrict (openCube x₀.ofLp ρ : Set E) ≤
      (volume : Measure E).restrict (Ω : Set E) := Measure.restrict_le_self
  exact ((hu.memLp_partialDeriv i).mono_measure hle).eLpNorm_lt_top

/-- Anisotropic oscillation modulus `θ(ρ) := (anisotropicThetaPow Ω f p u x₀ ρ).toReal ^ γ₀⁻¹`. -/
@[expose] def anisotropicTheta (Ω : Opens E) (f : E → ℝ) (p : Fin N → ℝ)
    (u : W1p (volume : Measure E) Ω 1) (γ₀ : ℝ) (x₀ : E) (ρ : ℝ) : ℝ :=
  (anisotropicThetaPow Ω f p u x₀ ρ).toReal ^ γ₀⁻¹

/-- Definitional unfolding of `anisotropicTheta`. -/
theorem anisotropicTheta_def (Ω : Opens E) (f : E → ℝ) (p : Fin N → ℝ)
    (u : W1p (volume : Measure E) Ω 1) (γ₀ : ℝ) (x₀ : E) (ρ : ℝ) :
    anisotropicTheta Ω f p u γ₀ x₀ ρ = (anisotropicThetaPow Ω f p u x₀ ρ).toReal ^ γ₀⁻¹ := rfl

/-- Nonnegativity of `anisotropicTheta`. -/
@[simp]
theorem anisotropicTheta_nonneg (Ω : Opens E) (f : E → ℝ) (p : Fin N → ℝ)
    (u : W1p (volume : Measure E) Ω 1) (γ₀ : ℝ) (x₀ : E) (ρ : ℝ) :
    0 ≤ anisotropicTheta Ω f p u γ₀ x₀ ρ := by
  rw [anisotropicTheta_def]; exact Real.rpow_nonneg ENNReal.toReal_nonneg _

/-- Monotonicity of `anisotropicTheta` in `ρ` for `0 ≤ γ₀` whenever the larger radius
has finite `anisotropicThetaPow`. -/
theorem anisotropicTheta_mono {Ω : Opens E} {f : E → ℝ} {p : Fin N → ℝ}
    {u : W1p (volume : Measure E) Ω 1} {γ₀ : ℝ} (hγ₀ : 0 ≤ γ₀) (x₀ : E) {ρ₁ ρ₂ : ℝ}
    (hρ : ρ₁ ≤ ρ₂) (htop : anisotropicThetaPow Ω f p u x₀ ρ₂ ≠ ⊤) :
    anisotropicTheta Ω f p u γ₀ x₀ ρ₁ ≤ anisotropicTheta Ω f p u γ₀ x₀ ρ₂ := by
  rw [anisotropicTheta_def, anisotropicTheta_def]
  exact Real.rpow_le_rpow ENNReal.toReal_nonneg
    (ENNReal.toReal_mono htop (anisotropicThetaPow_mono Ω f p u x₀ hρ)) (inv_nonneg.2 hγ₀)

/-- Lower bound `ρ ≤ θ(ρ)` whenever `1 ≤ γ₀` and `anisotropicThetaPow Ω f p u x₀ ρ ≤ 1`. -/
theorem rho_le_anisotropicTheta {Ω : Opens E} {f : E → ℝ} {p : Fin N → ℝ}
    {u : W1p (volume : Measure E) Ω 1} {γ₀ : ℝ} (hγ₀ : 1 ≤ γ₀) (x₀ : E) {ρ : ℝ}
    (hle : anisotropicThetaPow Ω f p u x₀ ρ ≤ 1) :
    ρ ≤ anisotropicTheta Ω f p u γ₀ x₀ ρ := by
  rcases le_or_gt ρ 0 with hρ | hρ
  · exact hρ.trans (anisotropicTheta_nonneg Ω f p u γ₀ x₀ ρ)
  · have htop : anisotropicThetaPow Ω f p u x₀ ρ ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top hle
    have h1 : (anisotropicThetaPow Ω f p u x₀ ρ).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle
    have hρ_le_pow : ENNReal.ofReal ρ ≤ anisotropicThetaPow Ω f p u x₀ ρ := by
      rw [anisotropicThetaPow_def]; exact le_add_self
    have hρ_le_toReal : ρ ≤ (anisotropicThetaPow Ω f p u x₀ ρ).toReal := by
      simpa [ENNReal.toReal_ofReal hρ.le] using ENNReal.toReal_mono htop hρ_le_pow
    have hpos : 0 < (anisotropicThetaPow Ω f p u x₀ ρ).toReal := hρ.trans_le hρ_le_toReal
    rw [anisotropicTheta_def]
    calc ρ ≤ (anisotropicThetaPow Ω f p u x₀ ρ).toReal := hρ_le_toReal
      _ = (anisotropicThetaPow Ω f p u x₀ ρ).toReal ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (anisotropicThetaPow Ω f p u x₀ ρ).toReal ^ γ₀⁻¹ :=
          Real.rpow_le_rpow_of_exponent_ge hpos h1 (inv_le_one_of_one_le₀ hγ₀)

/-- Upper bound `θ(ρ) ≤ 1` whenever `0 ≤ γ₀` and `anisotropicThetaPow Ω f p u x₀ ρ ≤ 1`. -/
theorem anisotropicTheta_le_one {Ω : Opens E} {f : E → ℝ} {p : Fin N → ℝ}
    {u : W1p (volume : Measure E) Ω 1} {γ₀ : ℝ} (hγ₀ : 0 ≤ γ₀) (x₀ : E) {ρ : ℝ}
    (hle : anisotropicThetaPow Ω f p u x₀ ρ ≤ 1) :
    anisotropicTheta Ω f p u γ₀ x₀ ρ ≤ 1 := by
  have h1 : (anisotropicThetaPow Ω f p u x₀ ρ).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle
  rw [anisotropicTheta_def]
  exact Real.rpow_le_one ENNReal.toReal_nonneg h1 (inv_nonneg.2 hγ₀)

/-- Strict positivity `0 < θ(ρ)` whenever `0 < ρ` and `anisotropicThetaPow Ω f p u x₀ ρ ≠ ⊤`. -/
theorem anisotropicTheta_pos {Ω : Opens E} {f : E → ℝ} {p : Fin N → ℝ}
    {u : W1p (volume : Measure E) Ω 1} (γ₀ : ℝ) (x₀ : E) {ρ : ℝ} (hρ : 0 < ρ)
    (htop : anisotropicThetaPow Ω f p u x₀ ρ ≠ ⊤) : 0 < anisotropicTheta Ω f p u γ₀ x₀ ρ := by
  have hpow_pos : 0 < anisotropicThetaPow Ω f p u x₀ ρ := by
    rw [anisotropicThetaPow_def]; exact lt_of_lt_of_le (ENNReal.ofReal_pos.2 hρ) le_add_self
  rw [anisotropicTheta_def]; exact Real.rpow_pos_of_pos (ENNReal.toReal_pos hpow_pos.ne' htop) _

/-- Recovering `(θ(ρ))^{γ₀} = (anisotropicThetaPow Ω f p u x₀ ρ).toReal` for `γ₀ ≠ 0`. -/
theorem anisotropicTheta_rpow (Ω : Opens E) (f : E → ℝ) (p : Fin N → ℝ)
    (u : W1p (volume : Measure E) Ω 1) {γ₀ : ℝ} (hγ₀ : γ₀ ≠ 0) (x₀ : E) (ρ : ℝ) :
    anisotropicTheta Ω f p u γ₀ x₀ ρ ^ γ₀ = (anisotropicThetaPow Ω f p u x₀ ρ).toReal := by
  rw [anisotropicTheta_def, Real.rpow_inv_rpow ENNReal.toReal_nonneg hγ₀]

/-- Bounding each `L^{p_i}` seminorm of `∂_i u` on `B_ρ(x₀) ∩ Ω` by `θ(ρ)^{γ₀}`. -/
theorem eLpNorm_partialDeriv_le_anisotropicTheta_rpow {Ω : Opens E} {f : E → ℝ} {p : Fin N → ℝ}
    {u : W1p (volume : Measure E) Ω 1} {γ₀ : ℝ} (hγ₀ : γ₀ ≠ 0) (x₀ : E) {ρ : ℝ}
    (htop : anisotropicThetaPow Ω f p u x₀ ρ ≠ ⊤) (i : Fin N) :
    (eLpNorm (partialDeriv i u) (ENNReal.ofReal (p i))
      (((volume : Measure E).restrict (Ω : Set E)).restrict (openCube x₀.ofLp ρ : Set E))).toReal ≤
      anisotropicTheta Ω f p u γ₀ x₀ ρ ^ γ₀ := by
  rw [anisotropicTheta_rpow Ω f p u hγ₀ x₀ ρ]
  refine ENNReal.toReal_mono htop ?_
  rw [anisotropicThetaPow_def]
  refine le_trans ?_ (le_self_add.trans le_self_add)
  exact Finset.single_le_sum (f := fun j : Fin N ↦
    eLpNorm (partialDeriv j u) (ENNReal.ofReal (p j))
      (((volume : Measure E).restrict (Ω : Set E)).restrict (openCube x₀.ofLp ρ : Set E)))
    (fun _ _ ↦ zero_le) (Finset.mem_univ i)

/-- Bounding the uniform cube Wolff potential at radius `2 * ρ` by `θ(ρ)^{γ₀}`. -/
theorem toReal_supCubeWolffPotential_le_anisotropicTheta_rpow {Ω : Opens E} {f : E → ℝ}
    {p : Fin N → ℝ} {u : W1p (volume : Measure E) Ω 1} {γ₀ : ℝ} (hγ₀ : γ₀ ≠ 0) (x₀ : E)
    {ρ : ℝ} (htop : anisotropicThetaPow Ω f p u x₀ ρ ≠ ⊤) :
    (supCubeWolffPotential Ω f (2 * ρ)).toReal ≤ anisotropicTheta Ω f p u γ₀ x₀ ρ ^ γ₀ := by
  rw [anisotropicTheta_rpow Ω f p u hγ₀ x₀ ρ]
  refine ENNReal.toReal_mono htop ?_
  rw [anisotropicThetaPow_def]; exact le_add_self.trans le_self_add

/-- Bounding the uniform ball Wolff potential at radius `2 * ρ` by `θ(ρ)^{γ₀}` for `2 ≤ N`. -/
theorem toReal_supWolffPotential_le_anisotropicTheta_rpow (hN : 2 ≤ N) {Ω : Opens E}
    {f : E → ℝ} {p : Fin N → ℝ} {u : W1p (volume : Measure E) Ω 1} {γ₀ : ℝ} (hγ₀ : γ₀ ≠ 0)
    (x₀ : E) {ρ : ℝ} (htop : anisotropicThetaPow Ω f p u x₀ ρ ≠ ⊤) :
    (supWolffPotential Ω f (2 * ρ)).toReal ≤ anisotropicTheta Ω f p u γ₀ x₀ ρ ^ γ₀ := by
  have htop_cube : supCubeWolffPotential Ω f (2 * ρ) ≠ ⊤ := by
    refine ne_top_of_le_ne_top htop ?_
    rw [anisotropicThetaPow_def]; exact le_add_self.trans le_self_add
  exact (ENNReal.toReal_mono htop_cube
    (supWolffPotential_le_supCubeWolffPotential hN Ω f (2 * ρ))).trans
    (toReal_supCubeWolffPotential_le_anisotropicTheta_rpow hγ₀ x₀ htop)

/-- Bounding `(∫_{B_ρ(x₀)} |∂_i u|^{p_i})^{1/p_i}` by `θ(ρ)^{γ₀}` when `B_ρ(x₀) ⊆ Ω`. -/
theorem rpow_integral_partialDeriv_le_anisotropicTheta_rpow {Ω : Opens E} {f : E → ℝ}
    {p : Fin N → ℝ} {u : W1p (volume : Measure E) Ω 1} (hu : MemAnisotropicW1p Ω p u)
    {γ₀ : ℝ} (hγ₀ : γ₀ ≠ 0) (x₀ : E) {ρ : ℝ}
    (hsub : (openCube x₀.ofLp ρ : Set E) ⊆ (Ω : Set E))
    (htop : anisotropicThetaPow Ω f p u x₀ ρ ≠ ⊤) (i : Fin N) :
    (∫ x in (openCube x₀.ofLp ρ : Set E), |partialDeriv i u x| ^ p i ∂volume) ^ (1 / p i) ≤
      anisotropicTheta Ω f p u γ₀ x₀ ρ ^ γ₀ := by
  have hpi : 0 < p i := zero_lt_one.trans_le (hu.one_le i)
  have hpi0 : ENNReal.ofReal (p i) ≠ 0 := (ENNReal.ofReal_pos.2 hpi).ne'
  have hle := eLpNorm_partialDeriv_le_anisotropicTheta_rpow hγ₀ x₀ htop i
  rw [Measure.restrict_restrict_of_subset hsub] at hle
  have hmem : MemLp (partialDeriv i u) (ENNReal.ofReal (p i))
      ((volume : Measure E).restrict (openCube x₀.ofLp ρ : Set E)) :=
    (hu.memLp_partialDeriv i).mono_measure (Measure.restrict_mono hsub le_rfl)
  have heq : (eLpNorm (partialDeriv i u) (ENNReal.ofReal (p i))
      ((volume : Measure E).restrict (openCube x₀.ofLp ρ : Set E))).toReal =
      (∫ x in (openCube x₀.ofLp ρ : Set E),
        |partialDeriv i u x| ^ p i ∂volume) ^ (1 / p i) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpi0 ENNReal.ofReal_ne_top
        hmem.aestronglyMeasurable, ENNReal.toReal_ofReal hpi.le, one_div, ← ENNReal.toReal_rpow]
    congr 1
    have hint : Integrable (fun x ↦ |partialDeriv i u x| ^ p i)
        ((volume : Measure E).restrict (openCube x₀.ofLp ρ : Set E)) := by
      have h := (integrable_norm_rpow_iff hmem.aestronglyMeasurable hpi0
        ENNReal.ofReal_ne_top).2 hmem
      simpa only [ENNReal.toReal_ofReal hpi.le, Real.norm_eq_abs] using h
    have hof : (∫⁻ x in (openCube x₀.ofLp ρ : Set E), ‖partialDeriv i u x‖ₑ ^ p i) =
        ENNReal.ofReal (∫ x in (openCube x₀.ofLp ρ : Set E),
          |partialDeriv i u x| ^ p i ∂volume) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
      refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hpi.le]
    rw [hof, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
  rwa [← heq]

/-- Convergence `anisotropicThetaPow Ω f p u x₀ ρ → 0` as `ρ → 0⁺` for `u ∈ W^{1,p}(Ω)`
under `IsCubeWolffPotentialVanishing Ω f`. -/
theorem tendsto_anisotropicThetaPow_zero_of_cube {Ω : Opens E} {f : E → ℝ} {p : Fin N → ℝ}
    {u : W1p (volume : Measure E) Ω 1} (hu : MemAnisotropicW1p Ω p u)
    (hf : IsCubeWolffPotentialVanishing Ω f) (x₀ : E) :
    Tendsto (fun ρ ↦ anisotropicThetaPow Ω f p u x₀ ρ) (𝓝[>] 0) (𝓝 0) := by
  have hof : Tendsto (fun ρ : ℝ ↦ ENNReal.ofReal ρ) (𝓝[>] 0) (𝓝 0) := by
    simpa using (ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  have hterm : ∀ i : Fin N, Tendsto (fun ρ ↦ eLpNorm (partialDeriv i u) (ENNReal.ofReal (p i))
      (((volume : Measure E).restrict (Ω : Set E)).restrict (openCube x₀.ofLp ρ : Set E)))
      (𝓝[>] 0) (𝓝 0) := by
    intro i; rcases Nat.eq_zero_or_pos N with rfl | hN
    · exact i.elim0
    · have hpi : 0 < p i := zero_lt_one.trans_le (hu.one_le i)
      have hpi0 : ENNReal.ofReal (p i) ≠ 0 := (ENNReal.ofReal_pos.2 hpi).ne'
      let ν := (volume : Measure E).restrict (Ω : Set E)
      have hfin : ∫⁻ y, ‖partialDeriv i u y‖ₑ ^ p i ∂ν ≠ ⊤ := by
        have hlt := (hu.memLp_partialDeriv i).eLpNorm_lt_top
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpi0 ENNReal.ofReal_ne_top
          (hu.memLp_partialDeriv i).aestronglyMeasurable, ENNReal.toReal_ofReal hpi.le,
          one_div] at hlt
        exact (ENNReal.rpow_lt_top_iff_of_pos (inv_pos.2 hpi)).1 hlt |>.ne
      have hvol_cube : Tendsto (fun ρ : ℝ ↦ volume (openCube x₀.ofLp ρ : Set E))
          (𝓝[>] 0) (𝓝 0) := by
        have h0 : ENNReal.ofReal ((2 * (0 : ℝ)) ^ N) = 0 := by simp [hN.ne']
        have hc : Continuous fun ρ : ℝ ↦ ENNReal.ofReal ((2 * ρ) ^ N) :=
          ENNReal.continuous_ofReal.comp ((continuous_const.mul continuous_id).pow N)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (h0 ▸ (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
          (Eventually.of_forall fun _ ↦ zero_le) ?_
        filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ); rw [volume_openCube x₀.ofLp hρ]
      have hν_cube : Tendsto (fun ρ : ℝ ↦ ν (openCube x₀.ofLp ρ : Set E)) (𝓝[>] 0) (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hvol_cube
          (fun _ ↦ zero_le) (fun ρ ↦ Measure.restrict_apply_le _ _)
      have hset : Tendsto (fun ρ : ℝ ↦ ∫⁻ y in (openCube x₀.ofLp ρ : Set E),
          ‖partialDeriv i u y‖ₑ ^ p i ∂ν) (𝓝[>] 0) (𝓝 0) :=
        tendsto_setLIntegral_zero hfin hν_cube
      have hrpow : Tendsto (fun ρ : ℝ ↦ (∫⁻ y in (openCube x₀.ofLp ρ : Set E),
          ‖partialDeriv i u y‖ₑ ^ p i ∂ν) ^ (p i)⁻¹) (𝓝[>] 0) (𝓝 ((0 : ℝ≥0∞) ^ (p i)⁻¹)) :=
        (ENNReal.continuous_rpow_const.tendsto 0).comp hset
      rw [ENNReal.zero_rpow_of_pos (inv_pos.2 hpi)] at hrpow
      refine hrpow.congr fun ρ ↦ ?_
      have hmeas : AEStronglyMeasurable (partialDeriv i u)
          (ν.restrict (openCube x₀.ofLp ρ : Set E)) :=
        (hu.memLp_partialDeriv i).aestronglyMeasurable.mono_measure Measure.restrict_le_self
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpi0 ENNReal.ofReal_ne_top hmeas,
        ENNReal.toReal_ofReal hpi.le, one_div]
  have hsum : Tendsto (fun ρ ↦ ∑ i : Fin N, eLpNorm (partialDeriv i u) (ENNReal.ofReal (p i))
      (((volume : Measure E).restrict (Ω : Set E)).restrict (openCube x₀.ofLp ρ : Set E)))
      (𝓝[>] 0) (𝓝 0) := by simpa using tendsto_finsetSum Finset.univ fun i _ ↦ hterm i
  simpa [anisotropicThetaPow_def] using (hsum.add hf.tendsto_two_mul).add hof

/-- Convergence `anisotropicThetaPow Ω f p u x₀ ρ → 0` as `ρ → 0⁺` for `2 ≤ N`,
`u ∈ W^{1,p}(Ω)`, and `IsWolffPotentialVanishing Ω f`. -/
theorem tendsto_anisotropicThetaPow_zero (hN : 2 ≤ N) {Ω : Opens E} {f : E → ℝ} {p : Fin N → ℝ}
    {u : W1p (volume : Measure E) Ω 1} (hu : MemAnisotropicW1p Ω p u)
    (hf : IsWolffPotentialVanishing Ω f) (x₀ : E) :
    Tendsto (fun ρ ↦ anisotropicThetaPow Ω f p u x₀ ρ) (𝓝[>] 0) (𝓝 0) :=
  tendsto_anisotropicThetaPow_zero_of_cube hu
    ((isCubeWolffPotentialVanishing_iff_isWolffPotentialVanishing hN Ω f).2 hf) x₀

/-- Under `2 ≤ N`, `MemAnisotropicW1p Ω p u`, and `IsWolffPotentialVanishing Ω f`,
`anisotropicThetaPow` eventually stays at most `1` as `ρ → 0⁺`. -/
theorem eventually_anisotropicThetaPow_le_one (hN : 2 ≤ N) {Ω : Opens E} {f : E → ℝ}
    {p : Fin N → ℝ} {u : W1p (volume : Measure E) Ω 1} (hu : MemAnisotropicW1p Ω p u)
    (hf : IsWolffPotentialVanishing Ω f) (x₀ : E) :
    ∀ᶠ ρ in 𝓝[>] 0, anisotropicThetaPow Ω f p u x₀ ρ ≤ 1 :=
  (tendsto_anisotropicThetaPow_zero hN hu hf x₀).eventually (Iic_mem_nhds zero_lt_one)

/-- Convergence `anisotropicTheta Ω f p u γ₀ x₀ ρ → 0` as `ρ → 0⁺` for `2 ≤ N`, `0 < γ₀`,
`u ∈ W^{1,p}(Ω)`, and `IsWolffPotentialVanishing Ω f`. -/
theorem tendsto_anisotropicTheta_zero (hN : 2 ≤ N) {Ω : Opens E} {f : E → ℝ} {p : Fin N → ℝ}
    {u : W1p (volume : Measure E) Ω 1} (hu : MemAnisotropicW1p Ω p u)
    (hf : IsWolffPotentialVanishing Ω f) {γ₀ : ℝ} (hγ₀ : 0 < γ₀) (x₀ : E) :
    Tendsto (fun ρ ↦ anisotropicTheta Ω f p u γ₀ x₀ ρ) (𝓝[>] 0) (𝓝 0) := by
  have htoReal := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_anisotropicThetaPow_zero hN hu hf x₀)
  have hpow := (Real.continuous_rpow_const (inv_nonneg.2 hγ₀.le)).continuousAt.tendsto.comp htoReal
  simpa [anisotropicTheta_def, Function.comp_def, Real.zero_rpow (inv_pos.2 hγ₀).ne'] using hpow

end WolffAndTheta

end Papers.arxiv_2505_03381
