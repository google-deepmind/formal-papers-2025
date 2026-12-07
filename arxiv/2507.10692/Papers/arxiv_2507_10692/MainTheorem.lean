module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anwar Al Ghabra, Benjamin Piché, Vasilisa
   Shramchenko, "Triangular isomonodromic solutions to a Fuchsian system from superelliptic
   curves", arXiv:2507.10692 (v3), https://arxiv.org/abs/2507.10692. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.RiemannSurfaceIntegral
public import PaperLib.Analysis.Complex.SuperellipticCurve
public import PaperLib.Analysis.Complex.SuperellipticResidue
public import Papers.arxiv_2507_10692.PartitionMatrix
public import Papers.arxiv_2507_10692.Schlesinger

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Geometry.Manifold.Complex.Chart
import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Fundamental Upper-Triangular Fuchsian Solutions (`arXiv:2507.10692v3`)

Formalization of Section 3 (`\label{sect_main}`) of Anwar Al Ghabra, Benjamin Piché, and Vasilisa
Shramchenko, *Triangular isomonodromic solutions to a Fuchsian system from superelliptic curves*,
`arXiv:2507.10692v3`, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `omegaDiff_eq_superellipticForm`: identifies `omegaDiff hm hN ha j n i` with
  `superellipticForm hm hN ha ((j : ℤ) * n) (a i)`.
* `kappaIntegral`, `kappaIntegralDeriv`, `hasDerivAt_kappaIntegral`, `analyticAt_kappaIntegral`:
  contour-integral functions `κ_r(z)` and derivatives `κ'_r(z)` (Definition 2, `\label{dfnkappa}`).
* `neg_mul_kappaIntegral_add_deriv`: exact differential identity for `κ_j` and `κ'_j`
  (Lemma 3, `\label{propcalculsimp}`).
* `IsLogBranchOn`, `localLogBranch`, `isLogBranchOn_localLogBranch`, `exists_avoiding_ball`:
  holomorphic branches of `log (z - a_i)` and canonical avoiding neighborhoods around `z₀`.
* `fuchsianSolutionMatrix`, `matrix_MD_deriv_and_inv`: fundamental upper-triangular matrix
  `Φ = M D` and calculus identities (Lemma 7, `\label{prop1}`).
* `isFundamentalFuchsianSolution_fuchsianSolutionMatrix`,
  `exists_nhds_isFundamentalFuchsianSolution`: main existence and verification theorem for
  fundamental upper-triangular solutions (Theorem 4, `\label{cjtpiche}`), together with pole-order
  and residue regularity for cases (a)–(c).
* `schlesingerMatrix_five_eq`, `fuchsianSolutionMatrix_five_eq`: explicit `5 × 5` illustration
  (Example 5, `\label{bj5x5}`).
* `fuchsianSolutionMatrix_zero_cycles`, `example_residues_case2`,
  `example_residues_distinct_roots_counterexample`: Case 1 and repaired Case 2 of Example 6
  (`\label{example_residues}`), plus a counterexample on `SuperellipticSurface` to the distinct
  `j`-independent roots claim in Eq. `\label{kappa_example}`.

## Source correspondence

* Section 3, Definition 2 (`\label{dfnkappa}`, Eqs. `\label{kappa}`, `\label{derivativekappa}`):
  `kappaIntegral`, `kappaIntegralDeriv`, `hasDerivAt_kappaIntegral`.
* Section 3, Lemma 3 (`\label{propcalculsimp}`): `neg_mul_kappaIntegral_add_deriv`.
* Section 3, Theorem 4 (`\label{cjtpiche}`, Eqs. `\label{productMD}`, `\label{D}`, `\label{M}`):
  `fuchsianSolutionMatrix`, `isFundamentalFuchsianSolution_fuchsianSolutionMatrix`,
  `exists_nhds_isFundamentalFuchsianSolution`.
* Section 3, Example 5 (`\label{bj5x5}`): `schlesingerMatrix_five_eq`,
  `fuchsianSolutionMatrix_five_eq`, `isFundamentalFuchsianSolution_five`.
* Section 3, Example 6 (`\label{example_residues}`,
  Eqs. `\label{Bi_example}`–`\label{Phiresidues}`): `fuchsianSolutionMatrix_zero_cycles`,
  `upperTriangularM_scale_mul_diagonalD`, `example_residues_case2`,
  `example_residues_distinct_roots_counterexample`.
* Section 3, Lemma 7 (`\label{prop1}`, Eq. `\label{M-1}`): `matrix_MD_deriv_and_inv`,
  `hasDerivAt_upperTriangularM_kappaIntegral`, `upperTriangularMDeriv_kappaIntegral_eq_div_form`.
-/

public section

namespace Papers.arxiv_2507_10692

open Complex Filter Finset IsManifold MeasureTheory Metric RiemannSurface Topology
open TauCeti.RiemannSurface (OneForm)
open scoped BigOperators Interval Manifold

/-! ### 1. Contour-integral functions `κ_r` and `κ'_r` (Definition 2) -/

section KappaDef

variable {m N : ℕ} {a : Fin N → ℂ}

/-- `omegaDiff hm hN ha j n i` agrees definitionally with `superellipticForm` at `k = j * n` and
`c = a i`. -/
theorem omegaDiff_eq_superellipticForm (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a)
    (j : ℕ) (n : ℤ) (i : Fin N) :
    omegaDiff hm hN ha j n i = superellipticForm hm hN ha ((j : ℤ) * n) (a i) := by
  rw [omegaDiff_def, superellipticForm_def]

/-- The contour-integral function `κ_r(z) = -(m / (r * n)) * ∮_Γ w^{rn} / (ζ - z) dζ`
(Definition 2, `\label{dfnkappa}`, Eq. `\label{kappa}`). -/
noncomputable def kappaIntegral (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a) (n : ℤ)
    (Γ : ComplexCycle (SuperellipticSurface hm hN ha)) (r : ℕ) (z : ℂ) : ℂ :=
  -((m : ℂ) / ((r : ℂ) * (n : ℂ))) *
    ComplexCycle.integral (superellipticForm hm hN ha ((r : ℤ) * n) z) Γ

/-- Unfolding lemma for `kappaIntegral`. -/
theorem kappaIntegral_def (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a) (n : ℤ)
    (Γ : ComplexCycle (SuperellipticSurface hm hN ha)) (r : ℕ) (z : ℂ) :
    kappaIntegral hm hN ha n Γ r z =
      -((m : ℂ) / ((r : ℂ) * (n : ℂ))) *
        ComplexCycle.integral (superellipticForm hm hN ha ((r : ℤ) * n) z) Γ := by
  rfl

/-- The derivative contour integral `κ'_r(z) = -(m / (r * n)) * ∮_Γ w^{rn} / (ζ - z)^2 dζ`
(Eq. `\label{derivativekappa}`). -/
noncomputable def kappaIntegralDeriv (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a)
    (n : ℤ) (Γ : ComplexCycle (SuperellipticSurface hm hN ha)) (r : ℕ) (z : ℂ) : ℂ :=
  -((m : ℂ) / ((r : ℂ) * (n : ℂ))) *
    ComplexCycle.integral (superellipticFormSq hm hN ha ((r : ℤ) * n) z) Γ

/-- Unfolding lemma for `kappaIntegralDeriv`. -/
theorem kappaIntegralDeriv_def (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a) (n : ℤ)
    (Γ : ComplexCycle (SuperellipticSurface hm hN ha)) (r : ℕ) (z : ℂ) :
    kappaIntegralDeriv hm hN ha n Γ r z =
      -((m : ℂ) / ((r : ℂ) * (n : ℂ))) *
        ComplexCycle.integral (superellipticFormSq hm hN ha ((r : ℤ) * n) z) Γ := by
  rfl

@[simp]
theorem kappaIntegral_zero_cycle (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a) (n : ℤ)
    (r : ℕ) (z : ℂ) : kappaIntegral hm hN ha n 0 r z = 0 := by
  rw [kappaIntegral_def, map_zero, mul_zero]

@[simp]
theorem kappaIntegralDeriv_zero_cycle (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a)
    (n : ℤ) (r : ℕ) (z : ℂ) : kappaIntegralDeriv hm hN ha n 0 r z = 0 := by
  rw [kappaIntegralDeriv_def, map_zero, mul_zero]

theorem kappaIntegral_add_cycle (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a) (n : ℤ)
    (Γ₁ Γ₂ : ComplexCycle (SuperellipticSurface hm hN ha)) (r : ℕ) (z : ℂ) :
    kappaIntegral hm hN ha n (Γ₁ + Γ₂) r z =
      kappaIntegral hm hN ha n Γ₁ r z + kappaIntegral hm hN ha n Γ₂ r z := by
  rw [kappaIntegral_def, kappaIntegral_def, kappaIntegral_def, map_add, mul_add]

theorem kappaIntegral_smul_cycle (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a) (n : ℤ)
    (c : ℂ) (Γ : ComplexCycle (SuperellipticSurface hm hN ha)) (r : ℕ) (z : ℂ) :
    kappaIntegral hm hN ha n (c • Γ) r z = c * kappaIntegral hm hN ha n Γ r z := by
  rw [kappaIntegral_def, kappaIntegral_def, map_smul, smul_eq_mul]; ring

theorem kappaIntegral_sum_cycle {ι : Type*} (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a)
    (n : ℤ) (s : Finset ι) (Γ : ι → ComplexCycle (SuperellipticSurface hm hN ha)) (r : ℕ)
    (z : ℂ) :
    kappaIntegral hm hN ha n (∑ k ∈ s, Γ k) r z =
      ∑ k ∈ s, kappaIntegral hm hN ha n (Γ k) r z := by
  simp_rw [kappaIntegral_def, map_sum, Finset.mul_sum]

private lemma continuousOn_zeta_of_affineCycle {hm : 0 < m} {hN : 0 < N}
    {ha : Function.Injective a} {Γ : ComplexCycle (SuperellipticSurface hm hN ha)}
    (hΓ : IsAffineCycle Γ) : ContinuousOn (zeta : SuperellipticSurface hm hN ha → ℂ) Γ.trace := by
  intro P hP
  obtain ⟨q, rfl⟩ := (isAffineCycle_iff Γ).mp hΓ hP
  exact (mdifferentiableAt_zeta_affineIncl q).continuousAt.continuousWithinAt

private lemma continuousOn_wFun_zpow_of_affineCycle {hm : 0 < m} {hN : 0 < N}
    {ha : Function.Injective a} {Γ : ComplexCycle (SuperellipticSurface hm hN ha)}
    (hΓ : IsAffineCycle Γ) (k : ℤ) :
    ContinuousOn (fun P : SuperellipticSurface hm hN ha ↦ wFun P ^ k) Γ.trace := by
  intro P hP
  obtain ⟨q, rfl⟩ := (isAffineCycle_iff Γ).mp hΓ hP
  exact ((mdifferentiableAt_wFun_affineIncl q).continuousAt.zpow₀ k
    (Or.inl (wFun_ne_zero_affineIncl q))).continuousWithinAt

/-- The image `zeta '' Γ.trace` of an affine `1`-cycle is compact in `ℂ`. -/
theorem isCompact_image_zeta_trace {hm : 0 < m} {hN : 0 < N} {ha : Function.Injective a}
    {Γ : ComplexCycle (SuperellipticSurface hm hN ha)} (hΓ : IsAffineCycle Γ) :
    IsCompact (zeta '' Γ.trace) :=
  Γ.isCompact_trace.image_of_continuousOn (continuousOn_zeta_of_affineCycle hΓ)

/-- Differentiation of `κ_r(z)` with respect to `z` (Eq. `\label{derivativekappa}`): for any
affine `1`-cycle `Γ` and any `z₀ ∉ zeta '' Γ.trace`, `κ_r` has derivative `κ'_r(z₀)` at `z₀`. -/
theorem hasDerivAt_kappaIntegral (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a) (n : ℤ)
    (Γ : ComplexCycle (SuperellipticSurface hm hN ha)) (hΓ : IsAffineCycle Γ) (r : ℕ) {z₀ : ℂ}
    (hz₀ : z₀ ∉ zeta '' Γ.trace) :
    HasDerivAt (kappaIntegral hm hN ha n Γ r) (kappaIntegralDeriv hm hN ha n Γ r z₀) z₀ := by
  have hω₀ : ∀ P ∈ Γ.trace,
      OneForm.HolomorphicAt (mvfderiv 𝓘(ℂ) (zeta : SuperellipticSurface hm hN ha → ℂ)) P := by
    intro P hP
    obtain ⟨q, rfl⟩ := (isAffineCycle_iff Γ).mp hΓ hP
    exact holomorphicAt_mvfderiv_zeta_affineIncl q
  have hbase := Γ.hasDerivAt_integral_smul_inv_sub
    (continuousOn_wFun_zpow_of_affineCycle hΓ ((r : ℤ) * n)) hω₀
    (continuousOn_zeta_of_affineCycle hΓ) hz₀
  have hfun : kappaIntegral hm hN ha n Γ r = fun z ↦
      -((m : ℂ) / ((r : ℂ) * (n : ℂ))) * ComplexCycle.integral
        (fun P ↦ (wFun P ^ ((r : ℤ) * n) / (zeta P - z)) • mvfderiv 𝓘(ℂ) zeta P) Γ := by
    ext z; rw [kappaIntegral_def, superellipticForm_def]; rfl
  have hval : kappaIntegralDeriv hm hN ha n Γ r z₀ =
      -((m : ℂ) / ((r : ℂ) * (n : ℂ))) * ComplexCycle.integral
        (fun P ↦ (wFun P ^ ((r : ℤ) * n) / (zeta P - z₀) ^ 2) • mvfderiv 𝓘(ℂ) zeta P) Γ := by
    rw [kappaIntegralDeriv_def, superellipticFormSq_def]; rfl
  rw [hfun, hval]
  exact hbase.const_mul _

/-- `kappaIntegral` is complex-differentiable on any set avoiding `zeta '' Γ.trace`. -/
theorem differentiableOn_kappaIntegral (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a)
    (n : ℤ) (Γ : ComplexCycle (SuperellipticSurface hm hN ha)) (hΓ : IsAffineCycle Γ) (r : ℕ)
    {U : Set ℂ} (hU : ∀ z ∈ U, z ∉ zeta '' Γ.trace) :
    DifferentiableOn ℂ (kappaIntegral hm hN ha n Γ r) U :=
  fun z hz ↦ (hasDerivAt_kappaIntegral hm hN ha n Γ hΓ r (hU z hz)).differentiableAt
    |>.differentiableWithinAt

/-- `kappaIntegral` is analytic at every point `z₀ ∉ zeta '' Γ.trace`. -/
theorem analyticAt_kappaIntegral (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a) (n : ℤ)
    (Γ : ComplexCycle (SuperellipticSurface hm hN ha)) (hΓ : IsAffineCycle Γ) (r : ℕ) {z₀ : ℂ}
    (hz₀ : z₀ ∉ zeta '' Γ.trace) :
    AnalyticAt ℂ (kappaIntegral hm hN ha n Γ r) z₀ :=
  (differentiableOn_kappaIntegral hm hN ha n Γ hΓ r (U := (zeta '' Γ.trace)ᶜ)
    (fun _ hz ↦ hz)).analyticAt ((isCompact_image_zeta_trace hΓ).isClosed.isOpen_compl.mem_nhds hz₀)

end KappaDef

/-! ### 2. Exact differential identity for `κ_j` and `κ'_j` (Lemma 3) -/

section Lemma3

variable {m N : ℕ} {a : Fin N → ℂ}

/-- **Lemma 3 (`\label{propcalculsimp}`)**: for `0 < j`, `n ≠ 0`, an affine cycle `Γ`, and
`z ∉ zeta '' Γ.trace ∪ Set.range a`,
`(-(j * n) / m) * κ_j(z) * ∑_i (z - a_i)⁻¹ + κ'_j(z) = ∑_i (z - a_i)⁻¹ * ∫_Γ Ω_i^{(j)}`. -/
theorem neg_mul_kappaIntegral_add_deriv (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a)
    {j : ℕ} (hj : 0 < j) {n : ℤ} (hn : n ≠ 0)
    (Γ : ComplexCycle (SuperellipticSurface hm hN ha)) (hΓ : IsAffineCycle Γ) {z : ℂ}
    (hz_tr : z ∉ zeta '' Γ.trace) (hz_a : z ∉ Set.range a) :
    -(((j : ℂ) * (n : ℂ)) / (m : ℂ)) * kappaIntegral hm hN ha n Γ j z *
        (∑ i : Fin N, (z - a i)⁻¹) +
      kappaIntegralDeriv hm hN ha n Γ j z =
    ∑ i : Fin N, (z - a i)⁻¹ * ComplexCycle.integral (omegaDiff hm hN ha j n i) Γ := by
  have hid := integral_superellipticForm_exact_identity Γ ((isAffineCycle_iff Γ).mp hΓ)
    hz_tr hz_a ((j : ℤ) * n)
  simp only [Int.cast_mul, Int.cast_natCast] at hid
  simp_rw [omegaDiff_eq_superellipticForm]
  rw [kappaIntegral_def, kappaIntegralDeriv_def]
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hj_ne : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
  have hn_ne : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hjn_ne : (j : ℂ) * (n : ℂ) ≠ 0 := mul_ne_zero hj_ne hn_ne
  calc
    -(((j : ℂ) * (n : ℂ)) / (m : ℂ)) *
          (-((m : ℂ) / ((j : ℂ) * (n : ℂ))) *
            ComplexCycle.integral (superellipticForm hm hN ha ((j : ℤ) * n) z) Γ) *
          (∑ i : Fin N, (z - a i)⁻¹) +
        -((m : ℂ) / ((j : ℂ) * (n : ℂ))) *
          ComplexCycle.integral (superellipticFormSq hm hN ha ((j : ℤ) * n) z) Γ
      = ((m : ℂ) / ((j : ℂ) * (n : ℂ))) *
          ((((j : ℂ) * (n : ℂ)) / (m : ℂ)) * (∑ i : Fin N, (z - a i)⁻¹) *
            ComplexCycle.integral (superellipticForm hm hN ha ((j : ℤ) * n) z) Γ -
            ComplexCycle.integral (superellipticFormSq hm hN ha ((j : ℤ) * n) z) Γ) := by
          field_simp [hm_ne, hjn_ne]; ring
    _ = ((m : ℂ) / ((j : ℂ) * (n : ℂ))) *
          ((((j : ℂ) * (n : ℂ)) / (m : ℂ)) *
            ∑ i : Fin N, (z - a i)⁻¹ *
              ComplexCycle.integral (superellipticForm hm hN ha ((j : ℤ) * n) (a i)) Γ) := by
          rw [hid]
    _ = ∑ i : Fin N, (z - a i)⁻¹ *
          ComplexCycle.integral (superellipticForm hm hN ha ((j : ℤ) * n) (a i)) Γ := by
          field_simp [hm_ne, hjn_ne]

end Lemma3

/-! ### 3. Holomorphic logarithm branches and canonical avoiding neighborhoods -/

section LogBranches

variable {N : ℕ}

/-- `L : Fin N → ℂ → ℂ` is a family of holomorphic branches of `log (z - a_i)` on `U`:
every `z ∈ U` avoids `Set.range a`, `HasDerivAt (L i) (z - a i)⁻¹ z`, and
`Complex.exp (L i z) = z - a i`. -/
def IsLogBranchOn (a : Fin N → ℂ) (U : Set ℂ) (L : Fin N → ℂ → ℂ) : Prop :=
  (∀ z ∈ U, ∀ i : Fin N, z ≠ a i) ∧
  (∀ i : Fin N, ∀ z ∈ U, HasDerivAt (L i) (z - a i)⁻¹ z) ∧
  (∀ i : Fin N, ∀ z ∈ U, Complex.exp (L i z) = z - a i)

/-- Unfolding lemma for `IsLogBranchOn`. -/
theorem isLogBranchOn_def (a : Fin N → ℂ) (U : Set ℂ) (L : Fin N → ℂ → ℂ) :
    IsLogBranchOn a U L =
      ((∀ z ∈ U, ∀ i : Fin N, z ≠ a i) ∧
        (∀ i : Fin N, ∀ z ∈ U, HasDerivAt (L i) (z - a i)⁻¹ z) ∧
        (∀ i : Fin N, ∀ z ∈ U, Complex.exp (L i z) = z - a i)) := by
  rfl

@[simp]
theorem isLogBranchOn_iff (a : Fin N → ℂ) (U : Set ℂ) (L : Fin N → ℂ → ℂ) :
    IsLogBranchOn a U L ↔
      (∀ z ∈ U, ∀ i : Fin N, z ≠ a i) ∧
      (∀ i : Fin N, ∀ z ∈ U, HasDerivAt (L i) (z - a i)⁻¹ z) ∧
      (∀ i : Fin N, ∀ z ∈ U, Complex.exp (L i z) = z - a i) := by
  rfl

/-- Restriction of a holomorphic logarithm branch to a subset. -/
theorem IsLogBranchOn.mono {a : Fin N → ℂ} {U V : Set ℂ} {L : Fin N → ℂ → ℂ}
    (hL : IsLogBranchOn a U L) (hVU : V ⊆ U) : IsLogBranchOn a V L :=
  ⟨fun z hz ↦ hL.1 z (hVU hz), fun i z hz ↦ hL.2.1 i z (hVU hz),
    fun i z hz ↦ hL.2.2 i z (hVU hz)⟩

/-- Canonical local holomorphic branch of `log (z - a i)` centered at `z₀`:
`log (z₀ - a i) + log (1 + (z - z₀) / (z₀ - a i))`. -/
noncomputable def localLogBranch (a : Fin N → ℂ) (z₀ : ℂ) (i : Fin N) (z : ℂ) : ℂ :=
  Complex.log (z₀ - a i) + Complex.log (1 + (z - z₀) / (z₀ - a i))

/-- Unfolding lemma for `localLogBranch`. -/
theorem localLogBranch_def (a : Fin N → ℂ) (z₀ : ℂ) (i : Fin N) (z : ℂ) :
    localLogBranch a z₀ i z =
      Complex.log (z₀ - a i) + Complex.log (1 + (z - z₀) / (z₀ - a i)) := by
  rfl

/-- On any ball `Metric.ball z₀ δ` with `0 < δ` and `δ ≤ ‖z₀ - a i‖` for all `i`,
`localLogBranch a z₀` is a holomorphic branch of `log (z - a i)`. -/
theorem isLogBranchOn_localLogBranch {a : Fin N → ℂ} {z₀ : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hdist : ∀ i : Fin N, δ ≤ ‖z₀ - a i‖) :
    IsLogBranchOn a (Metric.ball z₀ δ) (localLogBranch a z₀) := by
  have hne0 : ∀ i : Fin N, z₀ - a i ≠ 0 := fun i h0 ↦ by
    have := hdist i; rw [h0, norm_zero] at this; linarith
  have hslit : ∀ i : Fin N, ∀ z ∈ Metric.ball z₀ δ, 1 + (z - z₀) / (z₀ - a i) ∈ slitPlane :=
    fun i z hz ↦ TauCeti.one_add_div_mem_slitPlane
      ((mem_ball_iff_norm.mp hz).trans_le (hdist i))
  have halg : ∀ i : Fin N, ∀ z : ℂ,
      (z₀ - a i) * (1 + (z - z₀) / (z₀ - a i)) = z - a i := fun i z ↦ by
    field_simp [hne0 i]; ring
  refine ⟨fun z hz i hza ↦ ?_, fun i z hz ↦ ?_, fun i z hz ↦ ?_⟩
  · have hs0 : 1 + (z - z₀) / (z₀ - a i) ≠ 0 := Complex.slitPlane_ne_zero (hslit i z hz)
    have hmul := halg i z
    rw [hza, sub_self] at hmul
    rw [hza] at hs0
    exact (mul_ne_zero (hne0 i) hs0) hmul
  · have hlin : HasDerivAt (fun w : ℂ ↦ 1 + (w - z₀) / (z₀ - a i)) (z₀ - a i)⁻¹ z := by
      have h1 : HasDerivAt (fun w : ℂ ↦ (w - z₀) / (z₀ - a i)) (1 / (z₀ - a i)) z :=
        ((hasDerivAt_id z).sub_const z₀).div_const (z₀ - a i)
      simpa only [one_div] using h1.const_add (1 : ℂ)
    have hclog := (hlin.clog (hslit i z hz)).const_add (Complex.log (z₀ - a i))
    have hfun : (fun w ↦ Complex.log (z₀ - a i) + Complex.log (1 + (w - z₀) / (z₀ - a i))) =
        localLogBranch a z₀ i := funext fun w ↦ (localLogBranch_def a z₀ i w).symm
    rw [hfun] at hclog
    convert hclog using 1
    have hs0 : 1 + (z - z₀) / (z₀ - a i) ≠ 0 := Complex.slitPlane_ne_zero (hslit i z hz)
    have hza : z - a i ≠ 0 := by
      rw [← halg i z]; exact mul_ne_zero (hne0 i) hs0
    field_simp [hne0 i, hs0, hza]; ring
  · rw [localLogBranch_def, Complex.exp_add, Complex.exp_log (hne0 i),
      Complex.exp_log (Complex.slitPlane_ne_zero (hslit i z hz)), halg i z]

/-- Existence of a positive radius `δ > 0` around `z₀ ∉ Set.range a` such that `Metric.ball z₀ δ`
avoids both `Set.range a` and `zeta '' (γ r).trace` for all `r ∈ Icc 1 (p - 1)`. -/
theorem exists_avoiding_ball {m : ℕ} {a : Fin N → ℂ} (hm : 0 < m) (hN : 0 < N)
    (ha : Function.Injective a) (p : ℕ)
    (γ : ℕ → ComplexCycle (SuperellipticSurface hm hN ha))
    (hγ : ∀ r ∈ Icc 1 (p - 1), IsAffineCycle (γ r)) {z₀ : ℂ} (hz₀_a : z₀ ∉ Set.range a)
    (hz₀_tr : ∀ r ∈ Icc 1 (p - 1), z₀ ∉ zeta '' (γ r).trace) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ i : Fin N, δ ≤ ‖z₀ - a i‖) ∧
      (∀ r ∈ Icc 1 (p - 1), ∀ z ∈ Metric.ball z₀ δ, z ∉ zeta '' (γ r).trace) := by
  have hclosed : IsClosed (⋃ r ∈ Icc 1 (p - 1), zeta '' (γ r).trace) :=
    (Finset.finite_toSet (Icc 1 (p - 1))).isClosed_biUnion fun r hr ↦
      (isCompact_image_zeta_trace (hγ r hr)).isClosed
  have hmem_compl : z₀ ∈ (⋃ r ∈ Icc 1 (p - 1), zeta '' (γ r).trace)ᶜ := by
    simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists]
    exact fun r hr ↦ hz₀_tr r hr
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl z₀ hmem_compl
  have hopen_base : IsOpen (Set.range a)ᶜ := (Set.finite_range a).isClosed.isOpen_compl
  obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ := Metric.isOpen_iff.mp hopen_base z₀ hz₀_a
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun i ↦ ?_, fun r hr z hz hmem ↦ ?_⟩
  · by_contra hlt
    have hmem_ball : a i ∈ Metric.ball z₀ δ₂ := by
      rw [mem_ball_iff_norm, norm_sub_rev]
      exact (not_le.mp hlt).trans_le (min_le_right _ _)
    exact hδ₂_sub hmem_ball (Set.mem_range_self i)
  · have hz1 : z ∈ Metric.ball z₀ δ₁ :=
      Metric.ball_subset_ball (min_le_left _ _) hz
    exact hδ₁_sub hz1 (Set.mem_biUnion hr hmem)

end LogBranches

/-! ### 4. Fundamental matrix `Φ = M D` and Lemma 7 (`\label{prop1}`) -/

section FundamentalMatrix

variable {m N : ℕ} {a : Fin N → ℂ}

/-- The fundamental upper-triangular matrix `Φ(z) = M(z) D(z)`
(Theorem 4, Eq. `\label{productMD}`). -/
noncomputable def fuchsianSolutionMatrix (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a)
    (p : ℕ) (L : Fin N → ℂ → ℂ) (θ : Fin N → ℂ) (n : ℤ)
    (γ : ℕ → ComplexCycle (SuperellipticSurface hm hN ha)) (z : ℂ) :
    Matrix (Fin p) (Fin p) ℂ :=
  upperTriangularM p (fun r ↦ kappaIntegral hm hN ha n (γ r) r z) * diagonalD L θ n m p z

/-- Unfolding lemma for `fuchsianSolutionMatrix`. -/
theorem fuchsianSolutionMatrix_def (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a)
    (p : ℕ) (L : Fin N → ℂ → ℂ) (θ : Fin N → ℂ) (n : ℤ)
    (γ : ℕ → ComplexCycle (SuperellipticSurface hm hN ha)) (z : ℂ) :
    fuchsianSolutionMatrix hm hN ha p L θ n γ z =
      upperTriangularM p (fun r ↦ kappaIntegral hm hN ha n (γ r) r z) *
        diagonalD L θ n m p z := by
  rfl

/-- `fuchsianSolutionMatrix` is everywhere invertible (`IsUnit`). -/
theorem isUnit_fuchsianSolutionMatrix (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a)
    (p : ℕ) (L : Fin N → ℂ → ℂ) (θ : Fin N → ℂ) (n : ℤ)
    (γ : ℕ → ComplexCycle (SuperellipticSurface hm hN ha)) (z : ℂ) :
    IsUnit (fuchsianSolutionMatrix hm hN ha p L θ n γ z) :=
  (isUnit_upperTriangularM p _).mul (isUnit_diagonalD L θ n m p z)

/-- Explicit inverse `Φ(z)⁻¹ = D(z)⁻¹ M(z)⁻¹` of `fuchsianSolutionMatrix`. -/
theorem fuchsianSolutionMatrix_inv (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a)
    (p : ℕ) (L : Fin N → ℂ → ℂ) (θ : Fin N → ℂ) (n : ℤ)
    (γ : ℕ → ComplexCycle (SuperellipticSurface hm hN ha)) (z : ℂ) :
    (fuchsianSolutionMatrix hm hN ha p L θ n γ z)⁻¹ =
      diagonalDInv L θ n m p z *
        upperTriangularM p (fun r ↦ -kappaIntegral hm hN ha n (γ r) r z) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [fuchsianSolutionMatrix_def, Matrix.mul_assoc,
    ← Matrix.mul_assoc (diagonalD L θ n m p z), diagonalD_mul_inv, Matrix.one_mul]
  exact upperTriangularM_mul_neg p (fun r ↦ kappaIntegral hm hN ha n (γ r) r z)

/-- Entrywise derivative of the upper-triangular matrix `M(z)` built from `kappaIntegral`
(Lemma 7(2), `\label{prop1}`). -/
theorem hasDerivAt_upperTriangularM_kappaIntegral (hm : 0 < m) (hN : 0 < N)
    (ha : Function.Injective a) (p : ℕ) (n : ℤ)
    (γ : ℕ → ComplexCycle (SuperellipticSurface hm hN ha))
    (hγ : ∀ r ∈ Icc 1 (p - 1), IsAffineCycle (γ r)) {z : ℂ}
    (hz : ∀ r ∈ Icc 1 (p - 1), z ∉ zeta '' (γ r).trace) (k l : Fin p) :
    HasDerivAt (fun w ↦ upperTriangularM p (fun r ↦ kappaIntegral hm hN ha n (γ r) r w) k l)
      (upperTriangularMDeriv p (fun r ↦ kappaIntegral hm hN ha n (γ r) r z)
        (fun r ↦ kappaIntegralDeriv hm hN ha n (γ r) r z) k l) z :=
  hasDerivAt_upperTriangularM_apply p (fun r w ↦ kappaIntegral hm hN ha n (γ r) r w)
    (fun r ↦ kappaIntegralDeriv hm hN ha n (γ r) r z) z
    (fun r hr ↦ hasDerivAt_kappaIntegral hm hN ha n (γ r) (hγ r hr) r (hz r hr)) k l

/-- Logarithmic-derivative expression for `(M_z)_{k, l}` when `κ_r(z) ≠ 0` for `1 ≤ r ≤ l - k`
(Lemma 7(2), `\label{prop1}`). -/
theorem upperTriangularMDeriv_kappaIntegral_eq_div_form (hm : 0 < m) (hN : 0 < N)
    (ha : Function.Injective a) (p : ℕ) (n : ℤ)
    (γ : ℕ → ComplexCycle (SuperellipticSurface hm hN ha)) (z : ℂ) {k l : Fin p} (hkl : k < l)
    (hκ : ∀ r ∈ Icc 1 ((l : ℕ) - (k : ℕ)), kappaIntegral hm hN ha n (γ r) r z ≠ 0) :
    upperTriangularMDeriv p (fun r ↦ kappaIntegral hm hN ha n (γ r) r z)
        (fun r ↦ kappaIntegralDeriv hm hN ha n (γ r) r z) k l =
      ∑ q : Nat.Partition ((l : ℕ) - (k : ℕ)), ∑ r ∈ Icc 1 ((l : ℕ) - (k : ℕ)),
        (kappaIntegralDeriv hm hN ha n (γ r) r z / kappaIntegral hm hN ha n (γ r) r z) *
          (q.parts.count r : ℂ) *
          ∏ j ∈ Icc 1 ((l : ℕ) - (k : ℕ)),
            kappaIntegral hm hN ha n (γ j) j z ^ (q.parts.count j) /
              ((q.parts.count j).factorial : ℂ) := by
  rw [upperTriangularMDeriv_apply_of_lt _ _ _ hkl]
  exact partitionWeightDeriv_eq_div_form _ _ _ hκ

/-- **Lemma 7 (`\label{prop1}`)**: derivatives and inverses of `D` and `M` instantiated on
holomorphic logarithm branches `L` and contour integrals `kappaIntegral`. -/
theorem matrix_MD_deriv_and_inv (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a) (p : ℕ)
    (U : Set ℂ) (L : Fin N → ℂ → ℂ) (θ : Fin N → ℂ) (n : ℤ)
    (γ : ℕ → ComplexCycle (SuperellipticSurface hm hN ha))
    (hL : IsLogBranchOn a U L) (hγ : ∀ r ∈ Icc 1 (p - 1), IsAffineCycle (γ r)) {z : ℂ}
    (hzU : z ∈ U) (hz_tr : ∀ r ∈ Icc 1 (p - 1), z ∉ zeta '' (γ r).trace) :
    (∀ k l : Fin p,
      HasDerivAt (fun w ↦ diagonalD L θ n m p w k l) (diagonalDDeriv a L θ n m p z k l) z) ∧
    (∀ k l : Fin p,
      HasDerivAt (fun w ↦ upperTriangularM p (fun r ↦ kappaIntegral hm hN ha n (γ r) r w) k l)
        (upperTriangularMDeriv p (fun r ↦ kappaIntegral hm hN ha n (γ r) r z)
          (fun r ↦ kappaIntegralDeriv hm hN ha n (γ r) r z) k l) z) ∧
    ((diagonalD L θ n m p z)⁻¹ = diagonalDInv L θ n m p z) ∧
    ((upperTriangularM p (fun r ↦ kappaIntegral hm hN ha n (γ r) r z))⁻¹ =
      upperTriangularM p (fun r ↦ -kappaIntegral hm hN ha n (γ r) r z)) := by
  refine ⟨fun k l ↦ ?_, fun k l ↦ hasDerivAt_upperTriangularM_kappaIntegral hm hN ha p n γ hγ
    hz_tr k l, diagonalD_inv_eq L θ n m p z, upperTriangularM_inv p _⟩
  rw [diagonalDDeriv_apply]
  exact hasDerivAt_diagonalD_apply a L θ n m p z (fun i ↦ hL.2.1 i z hzU) k l

/-- Entrywise product-rule derivative `Φ_z = M_z D + M D_z` of `fuchsianSolutionMatrix`. -/
theorem hasDerivAt_fuchsianSolutionMatrix (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a)
    (p : ℕ) (U : Set ℂ) (L : Fin N → ℂ → ℂ) (θ : Fin N → ℂ) (n : ℤ)
    (γ : ℕ → ComplexCycle (SuperellipticSurface hm hN ha))
    (hL : IsLogBranchOn a U L) (hγ : ∀ r ∈ Icc 1 (p - 1), IsAffineCycle (γ r)) {z : ℂ}
    (hzU : z ∈ U) (hz_tr : ∀ r ∈ Icc 1 (p - 1), z ∉ zeta '' (γ r).trace) (k l : Fin p) :
    HasDerivAt (fun w ↦ fuchsianSolutionMatrix hm hN ha p L θ n γ w k l)
      ((upperTriangularMDeriv p (fun r ↦ kappaIntegral hm hN ha n (γ r) r z)
          (fun r ↦ kappaIntegralDeriv hm hN ha n (γ r) r z) * diagonalD L θ n m p z +
        upperTriangularM p (fun r ↦ kappaIntegral hm hN ha n (γ r) r z) *
          diagonalDDeriv a L θ n m p z) k l) z := by
  have hMD := matrix_MD_deriv_and_inv hm hN ha p U L θ n γ hL hγ hzU hz_tr
  have hfun : (fun w ↦ fuchsianSolutionMatrix hm hN ha p L θ n γ w k l) =
      fun w ↦ ∑ h : Fin p,
        upperTriangularM p (fun r ↦ kappaIntegral hm hN ha n (γ r) r w) k h *
          diagonalD L θ n m p w h l := by
    ext w; rw [fuchsianSolutionMatrix_def, Matrix.mul_apply]
  rw [hfun, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum fun h _ ↦ ?_
  exact (hMD.2.1 k h).mul (hMD.1 h l)

end FundamentalMatrix

/-! ### 5. Theorem 4 (`\label{cjtpiche}`): fundamental upper-triangular Fuchsian solutions -/

section Theorem4

variable {m N : ℕ} {a : Fin N → ℂ}

/-- Logarithmic-derivative identity `Φ_z Φ⁻¹ = ∑_i (z - a_i)⁻¹ B^{(i)}` in the proof of
Theorem 4 (`\label{cjtpiche}`, Eq. `\label{derivative}`). -/
theorem logDeriv_fuchsianSolutionMatrix_eq (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a)
    (p : ℕ) (L : Fin N → ℂ → ℂ) (θ : Fin N → ℂ) {n : ℤ} (hn : n ≠ 0)
    (γ : ℕ → ComplexCycle (SuperellipticSurface hm hN ha))
    (hγ : ∀ r ∈ Icc 1 (p - 1), IsAffineCycle (γ r)) {z : ℂ} (hz_a : z ∉ Set.range a)
    (hz_tr : ∀ r ∈ Icc 1 (p - 1), z ∉ zeta '' (γ r).trace) :
    (upperTriangularMDeriv p (fun r ↦ kappaIntegral hm hN ha n (γ r) r z)
        (fun r ↦ kappaIntegralDeriv hm hN ha n (γ r) r z) * diagonalD L θ n m p z +
      upperTriangularM p (fun r ↦ kappaIntegral hm hN ha n (γ r) r z) *
        diagonalDDeriv a L θ n m p z) *
      (fuchsianSolutionMatrix hm hN ha p L θ n γ z)⁻¹ =
    ∑ i : Fin N, (z - a i)⁻¹ • schlesingerMatrix hm hN ha p θ n γ i := by
  let κ : ℕ → ℂ := fun r ↦ kappaIntegral hm hN ha n (γ r) r z
  let κ' : ℕ → ℂ := fun r ↦ kappaIntegralDeriv hm hN ha n (γ r) r z
  have hsplit :
      (upperTriangularMDeriv p κ κ' * diagonalD L θ n m p z +
        upperTriangularM p κ * diagonalDDeriv a L θ n m p z) *
        (fuchsianSolutionMatrix hm hN ha p L θ n γ z)⁻¹ =
      upperTriangularMDeriv p κ κ' * upperTriangularM p (-κ) +
        upperTriangularM p κ * diagonalDDeriv a L θ n m p z *
          (diagonalD L θ n m p z)⁻¹ * (upperTriangularM p κ)⁻¹ := by
    rw [fuchsianSolutionMatrix_inv, Matrix.add_mul, diagonalD_inv_eq, upperTriangularM_inv]
    congr 1
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (diagonalD L θ n m p z), diagonalD_mul_inv,
        Matrix.one_mul]; rfl
    · simp only [Matrix.mul_assoc]; rfl
  rw [hsplit]
  ext k l
  rw [Matrix.add_apply, upperTriangularMDeriv_mul_inv p κ κ' k l,
    upperTriangularM_conj_diagonalDDeriv_mul_inv a L θ n m p z κ k l, Matrix.sum_apply]
  simp_rw [Matrix.smul_apply, smul_eq_mul]
  rcases lt_trichotomy k l with hkl | rfl | hlk
  · have hklt : (k : ℕ) < (l : ℕ) := Fin.lt_def.mp hkl
    have hnotlt : ¬ (l : ℕ) < (k : ℕ) := not_lt.mpr hklt.le
    have hne : k ≠ l := ne_of_lt hkl
    have hmem : (l : ℕ) - (k : ℕ) ∈ Icc 1 (p - 1) := by
      rw [mem_Icc]; have := l.isLt; omega
    have hpos : 0 < (l : ℕ) - (k : ℕ) := (mem_Icc.mp hmem).1
    simp only [hklt, hnotlt, hne, ↓reduceIte, schlesingerMatrix_apply_of_gt _ _ _ _ _ _ _ _ hkl]
    rw [← Nat.cast_sub hklt.le, add_comm]
    exact neg_mul_kappaIntegral_add_deriv hm hN ha hpos hn (γ ((l : ℕ) - (k : ℕ)))
      (hγ _ hmem) (hz_tr _ hmem) hz_a
  · simp only [lt_irrefl, ↓reduceIte, zero_add, schlesingerMatrix_apply_diag _ _ _ _ _ _ _ _ rfl]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [div_eq_mul_inv, mul_comm]
  · have hlt : (l : ℕ) < (k : ℕ) := Fin.lt_def.mp hlk
    simp [not_lt.mpr hlt.le, hlt, schlesingerMatrix_apply_of_lt _ _ _ _ _ _ _ _ hlk]

/-- **Theorem 4 (`\label{cjtpiche}`)**: on any set `U ⊆ ℂ` carrying holomorphic branches `L` of
`log (z - a_i)` and avoiding `zeta '' (γ r).trace` for `1 ≤ r ≤ p - 1`, `Φ = M D` is a fundamental
solution to the Fuchsian system with Schlesinger residue matrices `B^{(i)}`. -/
theorem isFundamentalFuchsianSolution_fuchsianSolutionMatrix (hm : 0 < m) (hN : 0 < N)
    (ha : Function.Injective a) (p : ℕ) (θ : Fin N → ℂ) {n : ℤ} (hn : n ≠ 0)
    (γ : ℕ → ComplexCycle (SuperellipticSurface hm hN ha))
    (hγ : ∀ r ∈ Icc 1 (p - 1), IsAffineCycle (γ r)) (U : Set ℂ) (L : Fin N → ℂ → ℂ)
    (hL : IsLogBranchOn a U L)
    (havoid : ∀ z ∈ U, ∀ r ∈ Icc 1 (p - 1), z ∉ zeta '' (γ r).trace) :
    IsFundamentalFuchsianSolution a (schlesingerMatrix hm hN ha p θ n γ) U
      (fuchsianSolutionMatrix hm hN ha p L θ n γ) := by
  rw [isFundamentalFuchsianSolution_iff, isFuchsianSolution_iff]
  refine ⟨fun z hzU k l ↦ ?_, fun z _ ↦ isUnit_fuchsianSolutionMatrix hm hN ha p L θ n γ z⟩
  have hza : z ∉ Set.range a := fun ⟨i, hi⟩ ↦ hL.1 z hzU i hi.symm
  have hderiv := hasDerivAt_fuchsianSolutionMatrix hm hN ha p U L θ n γ hL hγ hzU
    (havoid z hzU) k l
  have hlog := logDeriv_fuchsianSolutionMatrix_eq hm hN ha p L θ hn γ hγ hza (havoid z hzU)
  have hmul :
      upperTriangularMDeriv p (fun r ↦ kappaIntegral hm hN ha n (γ r) r z)
          (fun r ↦ kappaIntegralDeriv hm hN ha n (γ r) r z) * diagonalD L θ n m p z +
        upperTriangularM p (fun r ↦ kappaIntegral hm hN ha n (γ r) r z) *
          diagonalDDeriv a L θ n m p z =
      (∑ i : Fin N, (z - a i)⁻¹ • schlesingerMatrix hm hN ha p θ n γ i) *
        fuchsianSolutionMatrix hm hN ha p L θ n γ z := by
    rw [← hlog, Matrix.mul_assoc]
    have hinv : (fuchsianSolutionMatrix hm hN ha p L θ n γ z)⁻¹ *
        fuchsianSolutionMatrix hm hN ha p L θ n γ z = 1 :=
      Matrix.nonsing_inv_mul _
        (Matrix.isUnit_iff_isUnit_det _ |>.mp (isUnit_fuchsianSolutionMatrix hm hN ha p L θ n γ z))
    rw [hinv, Matrix.mul_one]
  simpa only [hmul] using hderiv

/-- **Local neighborhood form of Theorem 4 (`\label{cjtpiche}`)**: around any
`z₀ ∉ Set.range a` avoiding `zeta '' (γ r).trace` (`1 ≤ r ≤ p - 1`), there is an open ball
`Z = Metric.ball z₀ δ` with canonical holomorphic log branches `localLogBranch a z₀` on which
`fuchsianSolutionMatrix` is a fundamental solution to the Fuchsian system. -/
theorem exists_nhds_isFundamentalFuchsianSolution (hm : 0 < m) (hN : 0 < N)
    (ha : Function.Injective a) (p : ℕ) (θ : Fin N → ℂ) {n : ℤ} (hn : n ≠ 0)
    (γ : ℕ → ComplexCycle (SuperellipticSurface hm hN ha))
    (hγ : ∀ r ∈ Icc 1 (p - 1), IsAffineCycle (γ r)) {z₀ : ℂ} (hz₀_a : z₀ ∉ Set.range a)
    (hz₀_tr : ∀ r ∈ Icc 1 (p - 1), z₀ ∉ zeta '' (γ r).trace) :
    ∃ δ : ℝ, 0 < δ ∧
      Metric.ball z₀ δ ⊆ (Set.range a)ᶜ ∧
      (∀ r ∈ Icc 1 (p - 1), Disjoint (Metric.ball z₀ δ) (zeta '' (γ r).trace)) ∧
      IsLogBranchOn a (Metric.ball z₀ δ) (localLogBranch a z₀) ∧
      IsFundamentalFuchsianSolution a (schlesingerMatrix hm hN ha p θ n γ) (Metric.ball z₀ δ)
        (fuchsianSolutionMatrix hm hN ha p (localLogBranch a z₀) θ n γ) := by
  obtain ⟨δ, hδ_pos, hdist, havoid⟩ := exists_avoiding_ball hm hN ha p γ hγ hz₀_a hz₀_tr
  have hL := isLogBranchOn_localLogBranch hδ_pos hdist
  refine ⟨δ, hδ_pos, fun z hz ⟨i, hi⟩ ↦ hL.1 z hz i hi.symm,
    fun r hr ↦ Set.disjoint_left.mpr fun z hz htr ↦ havoid r hr z hz htr, hL,
    isFundamentalFuchsianSolution_fuchsianSolutionMatrix hm hN ha p θ hn γ hγ
      (Metric.ball z₀ δ) (localLogBranch a z₀) hL (fun z hz r hr ↦ havoid r hr z hz)⟩

/-! #### Pole-order and residue regularity for contour regimes (a), (b), (c) -/

/-- The affine unbranched locus is precisely the complement of the finite branch points and
points at infinity in `SuperellipticSurface hm hN ha`. -/
theorem range_affineIncl_eq_compl (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a) :
    Set.range (affineIncl hm hN ha) =
      (Set.range (finiteBranchPt hm hN ha) ∪ Set.range (inftyPt hm hN ha))ᶜ := by
  ext P
  induction P using RiemannSurface.induction with
  | affineIncl q =>
    simp only [Set.mem_range, Set.mem_compl_iff, Set.mem_union, not_or, not_exists]
    exact ⟨fun _ ↦ ⟨fun k hk ↦ affineIncl_ne_finiteBranchPt hm hN ha q k hk.symm,
      fun α hα ↦ affineIncl_ne_inftyPt hm hN ha q α hα.symm⟩, fun _ ↦ ⟨q, rfl⟩⟩
  | finiteBranchPt k =>
    simp only [Set.mem_range, Set.mem_compl_iff, Set.mem_union, not_or, not_exists]
    exact ⟨fun ⟨q, hq⟩ ↦ absurd hq (affineIncl_ne_finiteBranchPt hm hN ha q k),
      fun h ↦ absurd rfl (h.1 k)⟩
  | inftyPt α =>
    simp only [Set.mem_range, Set.mem_compl_iff, Set.mem_union, not_or, not_exists]
    exact ⟨fun ⟨q, hq⟩ ↦ absurd hq (affineIncl_ne_inftyPt hm hN ha q α),
      fun h ↦ absurd rfl (h.2 α)⟩

/-- Regimes (a) and (b) (`n > 0`): for `0 < j`, `omegaDiff hm hN ha j n i` has nonnegative order
and zero residue at every finite branch point `P_{a_ν}`. -/
theorem omegaDiff_finiteBranchPt_regular_of_pos (hm : 0 < m) (hN : 0 < N)
    (ha : Function.Injective a) {j : ℕ} (hj : 0 < j) {n : ℤ} (hn : 0 < n) (i ν : Fin N) :
    0 ≤ (omegaDiff hm hN ha j n i).order (finiteBranchPt hm hN ha ν) ∧
      (omegaDiff hm hN ha j n i).residue (finiteBranchPt hm hN ha ν) = 0 := by
  have hk : 0 < (j : ℤ) * n := mul_pos (Int.natCast_pos.mpr hj) hn
  rw [omegaDiff_eq_superellipticForm]
  exact ⟨order_nonneg_superellipticForm_finiteBranchPt_of_pos hk ν (a i),
    residue_superellipticForm_finiteBranchPt_of_pos hk ν (a i)⟩

/-- Regime (c) (`n < 0`): for `0 < j`, `omegaDiff hm hN ha j n i` has nonnegative order and zero
residue at every point at infinity `∞_α`. -/
theorem omegaDiff_inftyPt_regular_of_neg (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a)
    {j : ℕ} (hj : 0 < j) {n : ℤ} (hn : n < 0) (i : Fin N) (α : Fin (Nat.gcd m N)) :
    0 ≤ (omegaDiff hm hN ha j n i).order (inftyPt hm hN ha α) ∧
      (omegaDiff hm hN ha j n i).residue (inftyPt hm hN ha α) = 0 := by
  have hk : (j : ℤ) * n < 0 := mul_neg_of_pos_of_neg (Int.natCast_pos.mpr hj) hn
  rw [omegaDiff_eq_superellipticForm]
  exact ⟨order_nonneg_superellipticForm_inftyPt_of_neg hk α (a i),
    residue_superellipticForm_inftyPt_of_neg hk α (a i)⟩

end Theorem4

/-! ### 6. Example 5 (`\label{bj5x5}`): explicit `5 × 5` specialization -/

section Example5

variable {m N : ℕ} {a : Fin N → ℂ}

/-- Explicit `5 × 5` Schlesinger matrix `B^{(i)}` (Example 5, Eq. `\label{bj5x5}`). -/
theorem schlesingerMatrix_five_eq (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a)
    (θ : Fin N → ℂ) (n : ℤ) (γ : ℕ → ComplexCycle (SuperellipticSurface hm hN ha)) (i : Fin N) :
    schlesingerMatrix hm hN ha 5 θ n γ i = Matrix.of fun k l : Fin 5 ↦
      if (l : ℕ) < (k : ℕ) then 0
      else match (l : ℕ) - (k : ℕ) with
      | 0 => θ i - ((k : ℕ) : ℂ) * n / m
      | 1 => ComplexCycle.integral (omegaDiff hm hN ha 1 n i) (γ 1)
      | 2 => ComplexCycle.integral (omegaDiff hm hN ha 2 n i) (γ 2)
      | 3 => ComplexCycle.integral (omegaDiff hm hN ha 3 n i) (γ 3)
      | _ => ComplexCycle.integral (omegaDiff hm hN ha 4 n i) (γ 4) := by
  ext k l
  rw [schlesingerMatrix_apply, Matrix.of_apply]
  rcases lt_trichotomy k l with hkl | rfl | hlk
  · have hlt : (k : ℕ) < (l : ℕ) := Fin.lt_def.mp hkl
    simp only [hlt, not_lt.mpr hlt.le, ↓reduceIte]
    have hcases : (l : ℕ) - (k : ℕ) = 1 ∨ (l : ℕ) - (k : ℕ) = 2 ∨
        (l : ℕ) - (k : ℕ) = 3 ∨ (l : ℕ) - (k : ℕ) = 4 := by omega
    rcases hcases with h | h | h | h <;> rw [h] <;> rfl
  · simp [exponent_def]
  · have hlt : (l : ℕ) < (k : ℕ) := Fin.lt_def.mp hlk
    simp [hlt, not_lt.mpr hlt.le, ne_of_gt hlk]

/-- Explicit `5 × 5` fundamental matrix `Φ(z) = M(z) D(z)` with `ψ₁`–`ψ₄` (Example 5). -/
theorem fuchsianSolutionMatrix_five_eq (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a)
    (L : Fin N → ℂ → ℂ) (θ : Fin N → ℂ) (n : ℤ)
    (γ : ℕ → ComplexCycle (SuperellipticSurface hm hN ha)) (z : ℂ) :
    fuchsianSolutionMatrix hm hN ha 5 L θ n γ z =
      (Matrix.of fun k l : Fin 5 ↦
        if (l : ℕ) < (k : ℕ) then 0
        else match (l : ℕ) - (k : ℕ) with
        | 0 => 1
        | 1 => kappaIntegral hm hN ha n (γ 1) 1 z
        | 2 => kappaIntegral hm hN ha n (γ 2) 2 z +
            1 / 2 * kappaIntegral hm hN ha n (γ 1) 1 z ^ 2
        | 3 => kappaIntegral hm hN ha n (γ 3) 3 z +
            kappaIntegral hm hN ha n (γ 1) 1 z * kappaIntegral hm hN ha n (γ 2) 2 z +
            1 / 6 * kappaIntegral hm hN ha n (γ 1) 1 z ^ 3
        | _ => kappaIntegral hm hN ha n (γ 4) 4 z +
            kappaIntegral hm hN ha n (γ 1) 1 z * kappaIntegral hm hN ha n (γ 3) 3 z +
            1 / 2 * kappaIntegral hm hN ha n (γ 2) 2 z ^ 2 +
            1 / 2 * kappaIntegral hm hN ha n (γ 1) 1 z ^ 2 * kappaIntegral hm hN ha n (γ 2) 2 z +
            1 / 24 * kappaIntegral hm hN ha n (γ 1) 1 z ^ 4) *
      diagonalD L θ n m 5 z := by
  rw [fuchsianSolutionMatrix_def, upperTriangularM_five_eq]; rfl

/-- Fundamental-solution property for the `5 × 5` specialization (Example 5). -/
theorem isFundamentalFuchsianSolution_five (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a)
    (θ : Fin N → ℂ) {n : ℤ} (hn : n ≠ 0)
    (γ : ℕ → ComplexCycle (SuperellipticSurface hm hN ha))
    (hγ : ∀ r ∈ Icc 1 4, IsAffineCycle (γ r)) (U : Set ℂ) (L : Fin N → ℂ → ℂ)
    (hL : IsLogBranchOn a U L) (havoid : ∀ z ∈ U, ∀ r ∈ Icc 1 4, z ∉ zeta '' (γ r).trace) :
    IsFundamentalFuchsianSolution a (schlesingerMatrix hm hN ha 5 θ n γ) U
      (fuchsianSolutionMatrix hm hN ha 5 L θ n γ) :=
  isFundamentalFuchsianSolution_fuchsianSolutionMatrix hm hN ha 5 θ hn γ hγ U L hL havoid

end Example5

/-! ### 7. Example 6 (`\label{example_residues}`): trivial cycles, residues, and erratum -/

section Example6

variable {m N : ℕ} {a : Fin N → ℂ}

/-- If all `Ω_i^{(j)}` cycle integrals vanish for `1 ≤ j ≤ p - 1`, then `schlesingerMatrix` is
diagonal (Eq. `\label{Bi_example}`). -/
theorem schlesingerMatrix_eq_diagonal_of_integral_zero (hm : 0 < m) (hN : 0 < N)
    (ha : Function.Injective a) (p : ℕ) (θ : Fin N → ℂ) (n : ℤ)
    (γ : ℕ → ComplexCycle (SuperellipticSurface hm hN ha))
    (hzero : ∀ j ∈ Icc 1 (p - 1), ∀ i : Fin N,
      ComplexCycle.integral (omegaDiff hm hN ha j n i) (γ j) = 0) (i : Fin N) :
    schlesingerMatrix hm hN ha p θ n γ i = Matrix.diagonal fun k : Fin p ↦ exponent θ n m k i := by
  ext k l
  rw [schlesingerMatrix_apply, Matrix.diagonal_apply]
  rcases lt_trichotomy k l with hkl | rfl | hlk
  · have hlt : (k : ℕ) < (l : ℕ) := Fin.lt_def.mp hkl
    have hmem : (l : ℕ) - (k : ℕ) ∈ Icc 1 (p - 1) := by
      rw [mem_Icc]; have := l.isLt; omega
    simp [hlt, ne_of_lt hkl, hzero _ hmem i]
  · simp
  · have hlt : (l : ℕ) < (k : ℕ) := Fin.lt_def.mp hlk
    simp [not_lt.mpr hlt.le, ne_of_gt hlk]

private lemma upperTriangularM_eq_one_of_zero_on_Icc (p : ℕ) {κ : ℕ → ℂ}
    (hκ : ∀ r ∈ Icc 1 (p - 1), κ r = 0) : upperTriangularM p κ = 1 := by
  rw [← upperTriangularM_zero p]
  ext k l
  rw [upperTriangularM_apply, upperTriangularM_apply]
  split_ifs with hkl
  · simp only [partitionWeight_def]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.prod_congr rfl fun j hj ↦ ?_
    have hmem : j ∈ Icc 1 (p - 1) := by
      rw [mem_Icc] at hj ⊢; have := l.isLt; omega
    simp [hκ j hmem]
  · rfl

/-- If all `κ_j(z)` vanish for `1 ≤ j ≤ p - 1`, then `Φ(z) = D(z)` (Example 6, Case 1,
Eq. `\label{Phidiag}`). -/
theorem fuchsianSolutionMatrix_eq_diagonalD_of_kappa_zero (hm : 0 < m) (hN : 0 < N)
    (ha : Function.Injective a) (p : ℕ) (L : Fin N → ℂ → ℂ) (θ : Fin N → ℂ) (n : ℤ)
    (γ : ℕ → ComplexCycle (SuperellipticSurface hm hN ha)) {z : ℂ}
    (hzero : ∀ j ∈ Icc 1 (p - 1), kappaIntegral hm hN ha n (γ j) j z = 0) :
    fuchsianSolutionMatrix hm hN ha p L θ n γ z = diagonalD L θ n m p z := by
  rw [fuchsianSolutionMatrix_def, upperTriangularM_eq_one_of_zero_on_Icc p hzero, Matrix.one_mul]

/-- **Example 6, Case 1 (`\label{example_residues}`, Eq. `\label{Phidiag}`)**: for the zero cycle
`γ_j = 0`, `B^{(i)}` is diagonal, `Φ(z) = D(z)`, and `D` is a fundamental solution to the diagonal
Fuchsian system on `U`. -/
theorem fuchsianSolutionMatrix_zero_cycles (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a)
    (p : ℕ) (θ : Fin N → ℂ) {n : ℤ} (hn : n ≠ 0) (U : Set ℂ) (L : Fin N → ℂ → ℂ)
    (hL : IsLogBranchOn a U L) :
    (∀ i : Fin N, schlesingerMatrix hm hN ha p θ n (fun _ ↦ 0) i =
      Matrix.diagonal fun k : Fin p ↦ exponent θ n m k i) ∧
    (∀ z : ℂ, fuchsianSolutionMatrix hm hN ha p L θ n (fun _ ↦ 0) z = diagonalD L θ n m p z) ∧
    IsFundamentalFuchsianSolution a
      (fun i ↦ Matrix.diagonal fun k : Fin p ↦ exponent θ n m k i) U (diagonalD L θ n m p) := by
  have hB : schlesingerMatrix hm hN ha p θ n (fun _ ↦ 0) =
      fun i ↦ Matrix.diagonal fun k : Fin p ↦ exponent θ n m k i :=
    funext fun i ↦ schlesingerMatrix_eq_diagonal_of_integral_zero hm hN ha p θ n (fun _ ↦ 0)
      (fun _ _ _ ↦ map_zero _) i
  have hΦ : fuchsianSolutionMatrix hm hN ha p L θ n (fun _ ↦ 0) = diagonalD L θ n m p :=
    funext fun z ↦ fuchsianSolutionMatrix_eq_diagonalD_of_kappa_zero hm hN ha p L θ n (fun _ ↦ 0)
      (fun j _ ↦ kappaIntegral_zero_cycle hm hN ha n j z)
  have hsol := isFundamentalFuchsianSolution_fuchsianSolutionMatrix hm hN ha p θ hn (fun _ ↦ 0)
    (fun _ _ ↦ by simp [isAffineCycle_iff, ComplexCycle.trace_zero]) U L hL
    (fun _ _ _ _ ↦ by simp [ComplexCycle.trace_zero])
  rw [hB, hΦ] at hsol
  exact ⟨fun i ↦ congrFun hB i, fun z ↦ congrFun hΦ z, hsol⟩

/-- **Scaling commutation identity (Example 6, Case 2, Eq. `\label{Phiresidues}`)**: if
`κ_j = c_j * Π^{j n / m}` with `Π^{n / m} = exp ((n / m) * ∑_i L_i(z))`, then
`M(κ) * D(z) = D(z) * M(c)`, relating the solution to `D` by right multiplication with the
constant upper-triangular unipotent matrix `C = upperTriangularM p c`. -/
theorem upperTriangularM_scale_mul_diagonalD (L : Fin N → ℂ → ℂ) (θ : Fin N → ℂ) (n : ℤ)
    (m p : ℕ) (c : ℕ → ℂ) (z : ℂ) :
    upperTriangularM p
        (fun j ↦ c j * Complex.exp (((n : ℂ) / (m : ℂ)) * ∑ i : Fin N, L i z) ^ j) *
      diagonalD L θ n m p z =
    diagonalD L θ n m p z * upperTriangularM p c := by
  ext k l
  rw [diagonalD_def, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rcases lt_or_ge (l : ℕ) (k : ℕ) with hlk | hkl
  · have hlt : l < k := Fin.lt_def.mpr hlk
    simp [upperTriangularM_apply_of_lt _ _ hlt]
  · simp only [upperTriangularM_apply, hkl, ↓reduceIte, partitionWeight_scale]
    have hpow : Complex.exp (((n : ℂ) / (m : ℂ)) * ∑ i : Fin N, L i z) ^ ((l : ℕ) - (k : ℕ)) *
        (∏ i : Fin N, Complex.exp (exponent θ n m l i * L i z)) =
      ∏ i : Fin N, Complex.exp (exponent θ n m k i * L i z) := by
      rw [← Complex.exp_nat_mul,
        show (((l : ℕ) - (k : ℕ) : ℕ) : ℂ) * (((n : ℂ) / (m : ℂ)) * ∑ i : Fin N, L i z) =
            ∑ i : Fin N, ((((l : ℕ) - (k : ℕ) : ℕ) : ℂ) * (n : ℂ) / (m : ℂ)) * L i z by
          rw [← Finset.mul_sum]; ring,
        Complex.exp_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Complex.exp_add]
      congr 1
      have hsub := exponent_sub_succ θ n m k l i
      rw [← Nat.cast_sub hkl] at hsub
      linear_combination -(L i z) * hsub
    rw [mul_assoc, hpow, mul_comm]

/-! #### Chart-circle Cauchy evaluation helpers for Example 6, Case 2 -/

private lemma chartAt_affineIncl_target_mem {hm : 0 < m} {hN : 0 < N} {ha : Function.Injective a}
    (q : affineSuperelliptic m a) :
    (q.1.1 : ℂ) ∈ (chartAt ℂ (affineIncl hm hN ha q)).target := by
  simpa [chartAt_affineIncl_eq, zeta_affineIncl] using
    (chartAt ℂ (affineIncl hm hN ha q)).map_source (mem_chart_source ℂ _)

private lemma chartAt_affineIncl_symm_self {hm : 0 < m} {hN : 0 < N} {ha : Function.Injective a}
    (q : affineSuperelliptic m a) :
    (chartAt ℂ (affineIncl hm hN ha q)).symm (q.1.1 : ℂ) = affineIncl hm hN ha q := by
  simpa [chartAt_affineIncl_eq, zeta_affineIncl] using
    (chartAt ℂ (affineIncl hm hN ha q)).left_inv (mem_chart_source ℂ _)

private lemma chartAt_affineIncl_symm_mem_range {hm : 0 < m} {hN : 0 < N}
    {ha : Function.Injective a} (q : affineSuperelliptic m a) {z : ℂ}
    (hz : z ∈ (chartAt ℂ (affineIncl hm hN ha q)).target) :
    (chartAt ℂ (affineIncl hm hN ha q)).symm z ∈ Set.range (affineIncl hm hN ha) := by
  have hsrc := (chartAt ℂ (affineIncl hm hN ha q)).map_target hz
  rw [chartAt_affineIncl_source] at hsrc
  rcases hsrc with ⟨q', -, hq'⟩
  exact ⟨q', hq'⟩

private lemma chartAt_affineIncl_symm_zeta {hm : 0 < m} {hN : 0 < N} {ha : Function.Injective a}
    (q : affineSuperelliptic m a) {z : ℂ} (hz : z ∈ (chartAt ℂ (affineIncl hm hN ha q)).target) :
    zeta ((chartAt ℂ (affineIncl hm hN ha q)).symm z) = z := by
  obtain ⟨q', hq'⟩ := chartAt_affineIncl_symm_mem_range (hm := hm) (hN := hN) (ha := ha) q hz
  have hright := (chartAt ℂ (affineIncl hm hN ha q)).right_inv hz
  rw [← hq', chartAt_affineIncl_eq] at hright
  rw [← hq', hright]

private lemma coeff_superellipticForm_chartAt_affineIncl {hm : 0 < m} {hN : 0 < N}
    {ha : Function.Injective a} (q : affineSuperelliptic m a) (k : ℤ) (c : ℂ) {z : ℂ}
    (hz : z ∈ (chartAt ℂ (affineIncl hm hN ha q)).target) :
    (superellipticForm hm hN ha k c).coeff (chartAt ℂ (affineIncl hm hN ha q)) z =
      wFun ((chartAt ℂ (affineIncl hm hN ha q)).symm z) ^ k / (z - c) := by
  let e := chartAt ℂ (affineIncl hm hN ha q)
  have hζ_ev : (zeta ∘ e.symm) =ᶠ[𝓝 z] id := by
    filter_upwards [e.open_target.mem_nhds hz] with w hw
    exact chartAt_affineIncl_symm_zeta (hm := hm) (hN := hN) (ha := ha) q hw
  have hcoeff_dz :
      OneForm.coeff (mvfderiv 𝓘(ℂ) (zeta : SuperellipticSurface hm hN ha → ℂ)) e z = 1 := by
    rw [OneForm.coeff_mvfderiv (chart_mem_maximalAtlas _) hz, hζ_ev.deriv_eq, deriv_id']
  rw [superellipticForm_def, OneForm.coeff_smul, Pi.mul_apply, Function.comp_apply, hcoeff_dz,
    mul_one, chartAt_affineIncl_symm_zeta (hm := hm) (hN := hN) (ha := ha) q hz]

private lemma differentiableOn_wFun_zpow_comp_chartAt_affineIncl {hm : 0 < m} {hN : 0 < N}
    {ha : Function.Injective a} (q : affineSuperelliptic m a) (k : ℤ) :
    DifferentiableOn ℂ (fun z ↦ wFun ((chartAt ℂ (affineIncl hm hN ha q)).symm z) ^ k)
      (chartAt ℂ (affineIncl hm hN ha q)).target := by
  let e := chartAt ℂ (affineIncl hm hN ha q)
  intro z hz
  obtain ⟨q', hq'⟩ := chartAt_affineIncl_symm_mem_range (hm := hm) (hN := hN) (ha := ha) q hz
  have hmd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (wFun ∘ e.symm) z :=
    (hq' ▸ mdifferentiableAt_wFun_affineIncl q').comp z
      (mdifferentiableAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas _) hz)
  have hdiff : DifferentiableAt ℂ (wFun ∘ e.symm) z := mdifferentiableAt_iff_differentiableAt.mp hmd
  have hne : wFun (e.symm z) ≠ 0 := hq' ▸ wFun_ne_zero_affineIncl q'
  exact ((differentiableAt_zpow.mpr (Or.inl hne)).comp z hdiff).differentiableWithinAt

private lemma ofChartCircle_integral_eq_circleIntegral {hm : 0 < m} {hN : 0 < N}
    {ha : Function.Injective a} (q : affineSuperelliptic m a) {ρ : ℝ} (hρ : 0 < ρ)
    (hball : closedBall (chartAt ℂ (affineIncl hm hN ha q) (affineIncl hm hN ha q)) ρ ⊆
      (chartAt ℂ (affineIncl hm hN ha q)).target)
    (ω : OneForm (SuperellipticSurface hm hN ha)) :
    (ClosedCurve.ofChartCircle (chartAt ℂ (affineIncl hm hN ha q)) (chart_mem_maximalAtlas _)
        hρ hball).integral ω =
      ∮ ζ in C((q.1.1 : ℂ), ρ), ω.coeff (chartAt ℂ (affineIncl hm hN ha q)) ζ := by
  let e := chartAt ℂ (affineIncl hm hN ha q)
  let he : e ∈ maximalAtlas 𝓘(ℂ) 1 (SuperellipticSurface hm hN ha) := chart_mem_maximalAtlas _
  let γ := ClosedCurve.ofChartCircle e he hρ hball
  have heR : e ∈ maximalAtlas 𝓘(ℝ, ℂ) 1 (SuperellipticSurface hm hN ha) :=
    IsManifold.maximalAtlas_subset_restrictScalars ℝ he
  have hcenter : e (affineIncl hm hN ha q) = (q.1.1 : ℂ) := by
    rw [chartAt_affineIncl_eq, zeta_affineIncl]
  have hcomp : e ∘ γ = circleMap (e (affineIncl hm hN ha q)) ρ := by
    ext t
    change e (γ t) = circleMap (e (affineIncl hm hN ha q)) ρ t
    rw [ClosedCurve.ofChartCircle_apply_eq_circleMap]
    exact e.right_inv (hball (circleMap_mem_closedBall _ hρ.le t))
  rw [ClosedCurve.integral_def, ClosedCurve.ofChartCircle_a, ClosedCurve.ofChartCircle_b,
    circleIntegral, ← hcenter]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have htgt : circleMap (e (affineIncl hm hN ha q)) ρ t ∈ e.target :=
    hball (circleMap_mem_closedBall _ hρ.le t)
  have hsrc : γ t ∈ e.source := by
    rw [ClosedCurve.ofChartCircle_apply_eq_circleMap]; exact e.map_target htgt
  have hγt : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ t := by
    have heq_fun : ⇑γ = e.symm ∘ circleMap (e (affineIncl hm hN ha q)) ρ :=
      funext fun s ↦ ClosedCurve.ofChartCircle_apply_eq_circleMap e he hρ hball s
    rw [heq_fun]
    exact (mdifferentiableAt_symm_of_mem_maximalAtlas heR htgt).comp t
      ((contDiff_circleMap _ ρ).contMDiff.mdifferentiable one_ne_zero t)
  have hzt : e (γ t) = circleMap (e (affineIncl hm hN ha q)) ρ t := congrFun hcomp t
  rw [γ.pullbackForm_eq_coeff_mul_deriv ω he hγt hsrc, hcomp, hzt, smul_eq_mul, mul_comm]

private lemma wFun_comp_chartAt_symm_eq_root_mul_exp {hm : 0 < m} {hN : 0 < N}
    {ha : Function.Injective a} (q : affineSuperelliptic m a) {z₀ : ℂ} (hq : (q.1.1 : ℂ) = z₀)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hball : closedBall z₀ ρ ⊆ (chartAt ℂ (affineIncl hm hN ha q)).target)
    {L : Fin N → ℂ → ℂ} (hL : IsLogBranchOn a (Metric.ball z₀ ρ) L) {z : ℂ}
    (hz : z ∈ Metric.ball z₀ ρ) :
    wFun ((chartAt ℂ (affineIncl hm hN ha q)).symm z) =
      (wFun (affineIncl hm hN ha q) * Complex.exp (-(1 / (m : ℂ)) * ∑ i : Fin N, L i z₀)) *
        Complex.exp ((1 / (m : ℂ)) * ∑ i : Fin N, L i z) := by
  let e := chartAt ℂ (affineIncl hm hN ha q)
  let h : ℂ → ℂ := fun w ↦ wFun (e.symm w) * Complex.exp (-(1 / (m : ℂ)) * ∑ i : Fin N, L i w)
  have hsub : Metric.ball z₀ ρ ⊆ e.target := Metric.ball_subset_closedBall.trans hball
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hpow : ∀ w ∈ Metric.ball z₀ ρ, h w ^ m = 1 := fun w hw ↦ by
    obtain ⟨q', hq'⟩ := chartAt_affineIncl_symm_mem_range (hm := hm) (hN := hN) (ha := ha) q
      (hsub hw)
    have hwm : wFun (e.symm w) ^ m = Complex.exp (∑ i : Fin N, L i w) := by
      rw [← hq', wFun_pow_m_affineIncl, hq',
        chartAt_affineIncl_symm_zeta (hm := hm) (hN := hN) (ha := ha) q (hsub hw),
        Complex.exp_sum]
      exact Finset.prod_congr rfl fun i _ ↦ (hL.2.2 i w hw).symm
    dsimp only [h]
    rw [mul_pow, hwm, ← Complex.exp_nat_mul, ← Complex.exp_add]
    have hzero : (∑ i : Fin N, L i w) + (m : ℂ) * (-(1 / (m : ℂ)) * ∑ i : Fin N, L i w) = 0 := by
      field_simp [hm_ne]; ring
    rw [hzero, Complex.exp_zero]
  have hdiff : ∀ w ∈ Metric.ball z₀ ρ, DifferentiableAt ℂ h w := fun w hw ↦ by
    have hw1 : DifferentiableAt ℂ (fun u ↦ wFun (e.symm u)) w := by
      have h1 := (differentiableOn_wFun_zpow_comp_chartAt_affineIncl (hm := hm) (hN := hN)
        (ha := ha) q 1).differentiableAt (e.open_target.mem_nhds (hsub hw))
      simpa only [zpow_one] using h1
    have hLsum : DifferentiableAt ℂ (fun u ↦ ∑ i : Fin N, L i u) w :=
      DifferentiableAt.fun_sum fun i _ ↦ (hL.2.1 i w hw).differentiableAt
    exact hw1.mul ((hLsum.const_mul _).cexp)
  have hderiv0 : ∀ w ∈ Metric.ball z₀ ρ, deriv h w = 0 := fun w hw ↦ by
    have hd_pow : HasDerivAt (fun u ↦ h u ^ m) ((m : ℂ) * h w ^ (m - 1) * deriv h w) w := by
      simpa [mul_assoc] using (hdiff w hw).hasDerivAt.fun_pow m
    have hd_const : HasDerivAt (fun u ↦ h u ^ m) 0 w :=
      (hasDerivAt_const w (1 : ℂ)).congr_of_eventuallyEq
        (by filter_upwards [Metric.isOpen_ball.mem_nhds hw] with u hu; exact hpow u hu)
    have hprod0 : (m : ℂ) * h w ^ (m - 1) * deriv h w = 0 := hd_pow.unique hd_const
    have hne : h w ≠ 0 := fun h0 ↦ by
      have := hpow w hw; rw [h0, zero_pow hm.ne'] at this; exact zero_ne_one this
    exact (mul_eq_zero.mp hprod0).resolve_left (mul_ne_zero hm_ne (pow_ne_zero _ hne))
  have hconst := IsOpen.is_const_of_deriv_eq_zero Metric.isOpen_ball
    (convex_ball z₀ ρ).isPreconnected (fun w hw ↦ (hdiff w hw).differentiableWithinAt)
    hderiv0 hz (Metric.mem_ball_self hρ)
  have hz₀_val : h z₀ = wFun (affineIncl hm hN ha q) *
      Complex.exp (-(1 / (m : ℂ)) * ∑ i : Fin N, L i z₀) := by
    dsimp only [h, e]; rw [← hq, chartAt_affineIncl_symm_self]
  rw [hz₀_val] at hconst
  calc
    wFun (e.symm z) = h z * Complex.exp ((1 / (m : ℂ)) * ∑ i : Fin N, L i z) := by
      dsimp only [h]; rw [mul_assoc, ← Complex.exp_add]
      have h0 : -(1 / (m : ℂ)) * (∑ i : Fin N, L i z) +
          (1 / (m : ℂ)) * ∑ i : Fin N, L i z = 0 := by ring
      rw [h0, Complex.exp_zero, mul_one]
    _ = (wFun (affineIncl hm hN ha q) * Complex.exp (-(1 / (m : ℂ)) * ∑ i : Fin N, L i z₀)) *
          Complex.exp ((1 / (m : ℂ)) * ∑ i : Fin N, L i z) := by
      rw [hconst]

/-- **Example 6, Case 2 (`\label{example_residues}`, repaired exact form)**: given `t` distinct
fiber points `q : Fin t → affineSuperelliptic m a` over `z₀ ∈ U` and a holomorphic branch `L` of
`log (z - a_i)` on open `U ⊆ ℂ`, there exist a radius `ρ > 0`, an affine cycle `Γ` encircling
`q 0, ..., q (t - 1)`, and `t` distinct `m`-th roots of unity `ζ_root : Fin t → ℂ` such that on
the open ball `B = Metric.ball z₀ ρ ⊆ U`:
1. `B^{(i)} = diag(θ_i - k n / m)` is diagonal;
2. `κ_j(z) = -(m / (j * n)) * 2πi * (∑_r ζ_root(r)^{j n}) * Π^{j n / m}` for every `z ∈ B`;
3. `Φ(z) = D(z) * C` on `B` for the constant unipotent upper-triangular matrix
   `C = upperTriangularM p α`, where `α_j = -(m / (j * n)) * 2πi * ∑_r ζ_root(r)^{j n}`;
4. `Φ` is a fundamental solution on `B` to the diagonal Fuchsian system. -/
theorem example_residues_case2 (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a) (p : ℕ)
    (θ : Fin N → ℂ) {n : ℤ} (hn : n ≠ 0) {U : Set ℂ} (hU : IsOpen U) {z₀ : ℂ} (hz₀U : z₀ ∈ U)
    (L : Fin N → ℂ → ℂ) (hL : IsLogBranchOn a U L) {t : ℕ}
    (q : Fin t → affineSuperelliptic m a) (hq_inj : Function.Injective q)
    (hq_zeta : ∀ r : Fin t, ((q r).1.1 : ℂ) = z₀) :
    ∃ (ρ : ℝ) (_ : 0 < ρ) (_ : Metric.ball z₀ ρ ⊆ U)
      (Γ : ComplexCycle (SuperellipticSurface hm hN ha)) (ζ_root : Fin t → ℂ),
      IsAffineCycle Γ ∧
      (∀ z ∈ Metric.ball z₀ ρ, z ∉ zeta '' Γ.trace) ∧
      (∀ r : Fin t, ζ_root r ^ m = 1) ∧
      Function.Injective ζ_root ∧
      (∀ i : Fin N, schlesingerMatrix hm hN ha p θ n (fun _ ↦ Γ) i =
        Matrix.diagonal fun k : Fin p ↦ exponent θ n m k i) ∧
      (∀ z ∈ Metric.ball z₀ ρ, ∀ j : ℕ,
        kappaIntegral hm hN ha n Γ j z =
          (-((m : ℂ) / ((j : ℂ) * (n : ℂ))) * (2 * Real.pi * Complex.I) *
            ∑ r : Fin t, ζ_root r ^ ((j : ℤ) * n)) *
          Complex.exp (((n : ℂ) / (m : ℂ)) * ∑ i : Fin N, L i z) ^ j) ∧
      (∀ z ∈ Metric.ball z₀ ρ,
        fuchsianSolutionMatrix hm hN ha p L θ n (fun _ ↦ Γ) z =
          diagonalD L θ n m p z *
            upperTriangularM p (fun j ↦
              -((m : ℂ) / ((j : ℂ) * (n : ℂ))) * (2 * Real.pi * Complex.I) *
                ∑ r : Fin t, ζ_root r ^ ((j : ℤ) * n))) ∧
      IsFundamentalFuchsianSolution a
        (fun i ↦ Matrix.diagonal fun k : Fin p ↦ exponent θ n m k i) (Metric.ball z₀ ρ)
        (fuchsianSolutionMatrix hm hN ha p L θ n (fun _ ↦ Γ)) := by
  have hopen : IsOpen (U ∩ (Set.range a)ᶜ ∩
      ⋂ r : Fin t, (chartAt ℂ (affineIncl hm hN ha (q r))).target) :=
    (hU.inter (Set.finite_range a).isClosed.isOpen_compl).inter
      (isOpen_iInter_of_finite fun r ↦ (chartAt ℂ (affineIncl hm hN ha (q r))).open_target)
  have hz₀_mem : z₀ ∈ U ∩ (Set.range a)ᶜ ∩
      ⋂ r : Fin t, (chartAt ℂ (affineIncl hm hN ha (q r))).target := by
    refine ⟨⟨hz₀U, fun ⟨i, hi⟩ ↦ hL.1 z₀ hz₀U i hi.symm⟩, Set.mem_iInter.mpr fun r ↦ ?_⟩
    rw [← hq_zeta r]; exact chartAt_affineIncl_target_mem (q r)
  obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp hopen z₀ hz₀_mem
  let ρ : ℝ := R / 2
  have hρ_pos : 0 < ρ := half_pos hR_pos
  have hcb_sub : closedBall z₀ ρ ⊆ U ∩ (Set.range a)ᶜ ∩
      ⋂ r : Fin t, (chartAt ℂ (affineIncl hm hN ha (q r))).target :=
    (Metric.closedBall_subset_ball (half_lt_self hR_pos)).trans hR_sub
  have hball_U : Metric.ball z₀ ρ ⊆ U :=
    fun z hz ↦ (hcb_sub (Metric.ball_subset_closedBall hz)).1.1
  have hball_e : ∀ r : Fin t,
      closedBall (chartAt ℂ (affineIncl hm hN ha (q r)) (affineIncl hm hN ha (q r))) ρ ⊆
        (chartAt ℂ (affineIncl hm hN ha (q r))).target := fun r ↦ by
    rw [chartAt_affineIncl_eq, zeta_affineIncl, hq_zeta r]
    exact fun z hz ↦ Set.mem_iInter.mp (hcb_sub hz).2 r
  let γc : Fin t → ClosedCurve (SuperellipticSurface hm hN ha) := fun r ↦
    ClosedCurve.ofChartCircle (chartAt ℂ (affineIncl hm hN ha (q r)))
      (chart_mem_maximalAtlas _) hρ_pos (hball_e r)
  let Γ : ComplexCycle (SuperellipticSurface hm hN ha) := ∑ r : Fin t, Finsupp.single (γc r) 1
  let ζ_root : Fin t → ℂ := fun r ↦
    wFun (affineIncl hm hN ha (q r)) * Complex.exp (-(1 / (m : ℂ)) * ∑ i : Fin N, L i z₀)
  have hγc_aff : ∀ r : Fin t, (γc r).trace ⊆ Set.range (affineIncl hm hN ha) := fun r P hP ↦ by
    rw [ClosedCurve.ofChartCircle_trace] at hP
    rcases hP with ⟨ζ, hζ, rfl⟩
    exact chartAt_affineIncl_symm_mem_range (q r)
      (hball_e r (Metric.sphere_subset_closedBall hζ))
  have hγc_dist : ∀ r : Fin t, ∀ P ∈ (γc r).trace, ‖zeta P - z₀‖ = ρ := fun r P hP ↦ by
    rw [ClosedCurve.ofChartCircle_trace] at hP
    rcases hP with ⟨ζ, hζ, rfl⟩
    rw [chartAt_affineIncl_symm_zeta (q r) (hball_e r (Metric.sphere_subset_closedBall hζ))]
    rw [chartAt_affineIncl_eq, zeta_affineIncl, hq_zeta r, mem_sphere_iff_norm] at hζ
    exact hζ
  have hΓ_aff : IsAffineCycle Γ := by
    rw [isAffineCycle_iff]
    refine (ComplexCycle.trace_sum_subset _ _).trans ?_
    rintro P hP
    simp only [Set.mem_iUnion, Finset.mem_univ] at hP
    rcases hP with ⟨r, -, hr⟩
    exact hγc_aff r (ComplexCycle.trace_single_subset _ _ hr)
  have hΓ_avoid : ∀ z ∈ Metric.ball z₀ ρ, z ∉ zeta '' Γ.trace := by
    rintro z hz ⟨P, hP, rfl⟩
    have hP' := ComplexCycle.trace_sum_subset _ _ hP
    simp only [Set.mem_iUnion, Finset.mem_univ] at hP'
    rcases hP' with ⟨r, -, hr⟩
    have hnorm := hγc_dist r P (ComplexCycle.trace_single_subset _ _ hr)
    have hlt := mem_ball_iff_norm.mp hz
    linarith
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hζ_pow : ∀ r : Fin t, ζ_root r ^ m = 1 := fun r ↦ by
    dsimp only [ζ_root]
    rw [mul_pow, wFun_pow_m_affineIncl, zeta_affineIncl, hq_zeta r, ← Complex.exp_nat_mul]
    have hprod : ∏ i : Fin N, (z₀ - a i) = Complex.exp (∑ i : Fin N, L i z₀) := by
      rw [Complex.exp_sum]; exact Finset.prod_congr rfl fun i _ ↦ (hL.2.2 i z₀ hz₀U).symm
    rw [hprod, ← Complex.exp_add]
    have h0 : (∑ i : Fin N, L i z₀) + (m : ℂ) * (-(1 / (m : ℂ)) * ∑ i : Fin N, L i z₀) = 0 := by
      field_simp [hm_ne]; ring
    rw [h0, Complex.exp_zero]
  have hζ_inj : Function.Injective ζ_root := fun r₁ r₂ heq ↦ by
    have hw_eq : wFun (affineIncl hm hN ha (q r₁)) = wFun (affineIncl hm hN ha (q r₂)) :=
      mul_right_cancel₀ (Complex.exp_ne_zero _) heq
    rw [wFun_affineIncl, wFun_affineIncl] at hw_eq
    apply hq_inj
    exact Subtype.ext (Prod.ext (Subtype.ext ((hq_zeta r₁).trans (hq_zeta r₂).symm)) hw_eq)
  have hint_omega : ∀ j : ℕ, ∀ i : Fin N,
      ComplexCycle.integral (omegaDiff hm hN ha j n i) Γ = 0 := fun j i ↦ by
    rw [map_sum]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [ComplexCycle.integral_single, one_mul, omegaDiff_eq_superellipticForm,
      ofChartCircle_integral_eq_circleIntegral (q r) hρ_pos (hball_e r), hq_zeta r]
    let e := chartAt ℂ (affineIncl hm hN ha (q r))
    have hball_sub : closedBall z₀ ρ ⊆ e.target := fun z hz ↦ Set.mem_iInter.mp (hcb_sub hz).2 r
    have hcongr : (∮ ζ in C(z₀, ρ),
        (superellipticForm hm hN ha ((j : ℤ) * n) (a i)).coeff e ζ) =
        ∮ ζ in C(z₀, ρ), wFun (e.symm ζ) ^ ((j : ℤ) * n) / (ζ - a i) := by
      refine circleIntegral.integral_congr hρ_pos.le fun ζ hζ ↦ ?_
      exact coeff_superellipticForm_chartAt_affineIncl (q r) ((j : ℤ) * n) (a i)
        (hball_sub (Metric.sphere_subset_closedBall hζ))
    rw [hcongr]
    have hdiff_on : DifferentiableOn ℂ
        (fun ζ ↦ wFun (e.symm ζ) ^ ((j : ℤ) * n) / (ζ - a i)) (closedBall z₀ ρ) := by
      refine ((differentiableOn_wFun_zpow_comp_chartAt_affineIncl (q r) ((j : ℤ) * n)).mono
        hball_sub).div (differentiableOn_id.sub (differentiableOn_const (a i))) fun ζ hζ h0 ↦ ?_
      exact (hcb_sub hζ).1.2 ⟨i, (sub_eq_zero.mp h0).symm⟩
    exact (hdiff_on.diffContOnCl_ball subset_rfl).circleIntegral_eq_zero hρ_pos.le
  have hB : schlesingerMatrix hm hN ha p θ n (fun _ ↦ Γ) =
      fun i ↦ Matrix.diagonal fun k : Fin p ↦ exponent θ n m k i :=
    funext fun i ↦ schlesingerMatrix_eq_diagonal_of_integral_zero hm hN ha p θ n (fun _ ↦ Γ)
      (fun j _ i' ↦ hint_omega j i') i
  have hκ : ∀ z ∈ Metric.ball z₀ ρ, ∀ j : ℕ,
      kappaIntegral hm hN ha n Γ j z =
        (-((m : ℂ) / ((j : ℂ) * (n : ℂ))) * (2 * Real.pi * Complex.I) *
          ∑ r : Fin t, ζ_root r ^ ((j : ℤ) * n)) *
        Complex.exp (((n : ℂ) / (m : ℂ)) * ∑ i : Fin N, L i z) ^ j := by
    intro z hz j
    rw [kappaIntegral_def, map_sum]
    have hterm : ∀ r : Fin t,
        ComplexCycle.integral (superellipticForm hm hN ha ((j : ℤ) * n) z)
          (Finsupp.single (γc r) 1) =
        (2 * Real.pi * Complex.I) * (ζ_root r ^ ((j : ℤ) * n) *
          Complex.exp (((n : ℂ) / (m : ℂ)) * ∑ i : Fin N, L i z) ^ j) := fun r ↦ by
      rw [ComplexCycle.integral_single, one_mul,
        ofChartCircle_integral_eq_circleIntegral (q r) hρ_pos (hball_e r), hq_zeta r]
      let e := chartAt ℂ (affineIncl hm hN ha (q r))
      have hball_sub : closedBall z₀ ρ ⊆ e.target := fun w hw ↦ Set.mem_iInter.mp (hcb_sub hw).2 r
      have hcongr : (∮ ζ in C(z₀, ρ),
          (superellipticForm hm hN ha ((j : ℤ) * n) z).coeff e ζ) =
          ∮ ζ in C(z₀, ρ), (ζ - z)⁻¹ • (wFun (e.symm ζ) ^ ((j : ℤ) * n)) := by
        refine circleIntegral.integral_congr hρ_pos.le fun ζ hζ ↦ ?_
        rw [coeff_superellipticForm_chartAt_affineIncl (q r) ((j : ℤ) * n) z
          (hball_sub (Metric.sphere_subset_closedBall hζ)), div_eq_inv_mul, smul_eq_mul]
      rw [hcongr]
      have hcauchy := ((differentiableOn_wFun_zpow_comp_chartAt_affineIncl (q r)
        ((j : ℤ) * n)).mono hball_sub).circleIntegral_sub_inv_smul hz
      rw [hcauchy, smul_eq_mul]
      congr 1
      rw [wFun_comp_chartAt_symm_eq_root_mul_exp (q r) (hq_zeta r) hρ_pos hball_sub
        (hL.mono hball_U) hz, mul_zpow, ← Complex.exp_int_mul, ← Complex.exp_nat_mul]
      congr 1; congr 1; push_cast; ring
    simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hΦ : ∀ z ∈ Metric.ball z₀ ρ,
      fuchsianSolutionMatrix hm hN ha p L θ n (fun _ ↦ Γ) z =
        diagonalD L θ n m p z *
          upperTriangularM p (fun j ↦
            -((m : ℂ) / ((j : ℂ) * (n : ℂ))) * (2 * Real.pi * Complex.I) *
              ∑ r : Fin t, ζ_root r ^ ((j : ℤ) * n)) := fun z hz ↦ by
    rw [fuchsianSolutionMatrix_def]
    have hfun : (fun r ↦ kappaIntegral hm hN ha n Γ r z) =
        fun (j : ℕ) ↦ (-((m : ℂ) / ((j : ℂ) * (n : ℂ))) * (2 * Real.pi * Complex.I) *
            ∑ r : Fin t, ζ_root r ^ ((j : ℤ) * n)) *
          Complex.exp (((n : ℂ) / (m : ℂ)) * ∑ i : Fin N, L i z) ^ j :=
      funext (hκ z hz)
    rw [hfun]
    exact upperTriangularM_scale_mul_diagonalD L θ n m p _ z
  have hsol := isFundamentalFuchsianSolution_fuchsianSolutionMatrix hm hN ha p θ hn (fun _ ↦ Γ)
    (fun _ _ ↦ hΓ_aff) (Metric.ball z₀ ρ) L (hL.mono hball_U) (fun z hz _ _ ↦ hΓ_avoid z hz)
  rw [hB] at hsol
  exact ⟨ρ, hρ_pos, hball_U, Γ, ζ_root, hΓ_aff, hΓ_avoid, hζ_pow, hζ_inj,
    fun i ↦ congrFun hB i, hκ, hΦ, hsol⟩

/-- **Errata counterexample to Example 6, Eq. `\label{kappa_example}` (`arXiv:2507.10692v3`)**:
on the genuine superelliptic surface `w^3 = ζ` (`m = 3`, `N = 1`, `a = ![0]`, `n = 1`), the two
distinct fiber points `q₁ = (1, 1)` and `q₂ = (1, exp(2πi/3))` over `z₀ = 1` both have residue `1`
at `j = 3` (not distinct cube roots of unity); moreover, for NO branch `b` of `∏_i (1 - a_i)^{1/3}`
and NO pair of distinct cube roots of unity `ε₁ ≠ ε₂` does the claimed residue sum
`(ε₁ + ε₂) * b^{3}` match `res_{q₁} + res_{q₂}` at `j = 3`. -/
theorem example_residues_distinct_roots_counterexample :
    let a : Fin 1 → ℂ := ![0]
    let hm : 0 < 3 := by decide
    let hN : 0 < 1 := by decide
    let ha : Function.Injective a := Function.injective_of_subsingleton a
    ∃ q₁ q₂ : affineSuperelliptic 3 a,
      q₁ ≠ q₂ ∧ (q₁.1.1 : ℂ) = 1 ∧ (q₂.1.1 : ℂ) = 1 ∧
      (superellipticForm hm hN ha ((3 : ℕ) * (1 : ℤ)) 1).residue (affineIncl hm hN ha q₁) = 1 ∧
      (superellipticForm hm hN ha ((3 : ℕ) * (1 : ℤ)) 1).residue (affineIncl hm hN ha q₂) = 1 ∧
      ∀ b : ℂ, b ^ 3 = ∏ i : Fin 1, ((1 : ℂ) - a i) →
        ¬ ∃ ε₁ ε₂ : ℂ, ε₁ ^ 3 = 1 ∧ ε₂ ^ 3 = 1 ∧ ε₁ ≠ ε₂ ∧
          ∀ j ∈ Icc (1 : ℕ) 3,
            (superellipticForm hm hN ha ((j : ℤ) * 1) 1).residue (affineIncl hm hN ha q₁) +
              (superellipticForm hm hN ha ((j : ℤ) * 1) 1).residue (affineIncl hm hN ha q₂) =
            (ε₁ + ε₂) * b ^ j := by
  intro a hm hN ha
  have h1_base : (1 : ℂ) ∈ superellipticBase a := by
    rw [mem_superellipticBase]
    rintro ⟨i, hi⟩
    have hi0 : i = 0 := Subsingleton.elim i 0
    subst hi0
    simp [a] at hi
  let ω₃ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hω₃_pow : ω₃ ^ 3 = 1 := by
    dsimp only [ω₃]
    rw [← Complex.exp_nat_mul]
    have hmul : (3 : ℕ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I := by
      push_cast; ring
    rw [hmul, Complex.exp_two_pi_mul_I]
  have hω₃_ne : ω₃ ≠ 1 := by
    intro h1
    have him : ω₃.im = (1 : ℂ).im := congrArg Complex.im h1
    have hω_im : ω₃.im = Real.sin (2 * Real.pi / 3) := by
      dsimp only [ω₃]
      rw [show 2 * Real.pi * Complex.I / 3 = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_ofReal_mul_I_im]
    rw [hω_im, Complex.one_im] at him
    have hpos : 0 < Real.sin (2 * Real.pi / 3) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    linarith
  have hprod : ∏ i : Fin 1, ((1 : ℂ) - a i) = 1 := by simp [a]
  let q₁ : affineSuperelliptic 3 a := ⟨(⟨1, h1_base⟩, 1), by
    rw [mem_affineSuperelliptic, show (⟨1, h1_base⟩ : superellipticBase a).1 = 1 from rfl, hprod]
    norm_num⟩
  let q₂ : affineSuperelliptic 3 a := ⟨(⟨1, h1_base⟩, ω₃), by
    rw [mem_affineSuperelliptic, show (⟨1, h1_base⟩ : superellipticBase a).1 = 1 from rfl, hprod]
    exact hω₃_pow⟩
  have hq_ne : q₁ ≠ q₂ := fun h ↦
    hω₃_ne (congrArg (fun q : affineSuperelliptic 3 a ↦ q.1.2) h).symm
  have hres1 : ∀ j : ℕ,
      (superellipticForm hm hN ha ((j : ℤ) * 1) 1).residue (affineIncl hm hN ha q₁) = 1 :=
    fun j ↦ by
      have h := residue_superellipticForm_affineIncl (hm := hm) (hN := hN) (ha := ha) q₁
        ((j : ℤ) * 1)
      simpa [q₁, wFun_affineIncl] using h
  have hres2 : ∀ j : ℕ,
      (superellipticForm hm hN ha ((j : ℤ) * 1) 1).residue (affineIncl hm hN ha q₂) = ω₃ ^ j :=
    fun j ↦ by
      have h := residue_superellipticForm_affineIncl (hm := hm) (hN := hN) (ha := ha) q₂
        ((j : ℤ) * 1)
      simpa [q₂, wFun_affineIncl, zpow_natCast] using h
  refine ⟨q₁, q₂, hq_ne, rfl, rfl, by simpa using hres1 3,
    by simpa [hω₃_pow] using hres2 3, fun b hb ↦ ?_⟩
  rintro ⟨ε₁, ε₂, hε₁, hε₂, hε_ne, hfor⟩
  have h3 := hfor 3 (by decide)
  rw [hres1 3, hres2 3, hω₃_pow, hb, hprod, mul_one] at h3
  have hsum : ε₁ + ε₂ = 2 := by linear_combination -h3
  have hsq : 6 * (ε₁ - 1) ^ 2 = 0 := by
    have hε₂_eq : ε₂ = 2 - ε₁ := by linear_combination hsum
    rw [hε₂_eq] at hε₂
    linear_combination hε₂ + hε₁
  have hε₁_eq : ε₁ = 1 :=
    sub_eq_zero.mp (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hsq).resolve_left (by norm_num)))
  have hε₂_eq : ε₂ = 1 := by linear_combination hsum - hε₁_eq
  exact hε_ne (hε₁_eq.trans hε₂_eq.symm)

end Example6

end Papers.arxiv_2507_10692

end
