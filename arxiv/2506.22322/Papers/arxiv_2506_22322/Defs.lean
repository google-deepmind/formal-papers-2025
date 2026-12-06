module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lung-Hui Chen, "Recovering the Topology in
   One Point Interaction Problem on Extended Non-Local Star Graphs", arXiv:2506.22322 (v1),
   https://arxiv.org/abs/2506.22322. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.IntervalSineSeries
public import PaperLib.Analysis.MetricGraph.ExtendedStarGraph
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Definitions and Geometric Setup for Extended Non-Local Star Graphs

Core definitions for Lung-Hui Chen, *"Recovering the Topology in One Point Interaction Problem on
Extended Non-Local Star Graphs"* (`arXiv:2506.22322v1`, `Top_Star.tex`, Sections 1–2):
* `StarGraphConfig`, `starMetricGraph`, `starSegmentGraph`: planar star graph `T` centered at
  `0 ∈ ℝ²` with `m ≥ 2` radial edges of lengths `l_j > 0`, outer vertices `v_j`, angles
  `θ_j ∈ (0, π]`, and outer cyclic edge lengths `l̄_j = T.extEdgeLen j = ‖v_{j+1} - v_j‖`.
* `EdgePotentials`: non-local potentials `q_j ∈ L²(0, l_j)`.
* `fourierSineTransform`, `fourierSineCoeff`: Fourier-sine transform and coefficients (Eq. (2.1)).
* `starEdgeSol`, `starEdgeSolPaper`, `starEdgeSolDeriv`, `starEdgeSolDerivZero`, `extEdgeSol`:
  special edge solutions and derivatives (Eqs. (2.3)–(2.9)).
* `charFunc`, `charFuncAligned`, `charFuncKirchhoff`: characteristic functions (Eq. (2.13)).
* `EdgeProfile`, `IsExtendedStarSystemSol`: extended Sturm–Liouville system (Eq. (1.5)).
-/

namespace Papers.arxiv_2506_22322

public section

open scoped ComplexConjugate

/-- Cyclic successor index `(j + 1) mod m` on `Fin m` when `2 ≤ m`. -/
@[nolint defsWithUnderscore]
abbrev nextIdx {m : ℕ} (hm : 2 ≤ m) (j : Fin m) : Fin m :=
  MetricGraph.extendedStarNextIdx hm j

/-- Cyclic predecessor index `(j + m - 1) mod m` on `Fin m` when `2 ≤ m`. -/
@[nolint defsWithUnderscore]
abbrev prevIdx {m : ℕ} (hm : 2 ≤ m) (j : Fin m) : Fin m :=
  MetricGraph.extendedStarPrevIdx hm j

/-- Geometric configuration of a planar star graph `T` centered at `0 ∈ ℝ²` with `m ≥ 2` radial
edges `e_j` of lengths `l_j > 0`, outer endpoints `v_j ∈ ℝ²`, and consecutive angles
`θ_j ∈ (0, π]`. -/
@[nolint defsWithUnderscore]
abbrev StarGraphConfig (m : ℕ) :=
  EuclideanGeometry.StarGraphConfig m (EuclideanSpace ℝ (Fin 2))

/-- Canonical metric graph realization of a planar `StarGraphConfig`. -/
@[nolint defsWithUnderscore]
noncomputable abbrev starMetricGraph {m : ℕ} (T : StarGraphConfig m) :=
  T.toMetricGraph

/-- Canonical embedded Euclidean segment graph realization of a planar `StarGraphConfig`. -/
@[nolint defsWithUnderscore]
noncomputable abbrev starSegmentGraph {m : ℕ} (T : StarGraphConfig m) :=
  T.toSegmentGraph

/-- Family of complex-valued square-integrable non-local potentials `q_j ∈ L²(0, l_j)` on the
radial edges of a star graph `T`. -/
@[ext]
structure EdgePotentials {m : ℕ} (T : StarGraphConfig m) where
  /-- Non-local potential `q_j` on edge `e_j`. -/
  pot : Fin m → ℝ → ℂ
  /-- Square-integrability `q_j ∈ L²(0, l_j)` for every `j`. -/
  memLp_pot : ∀ j, MeasureTheory.MemLp (pot j) 2
    (MeasureTheory.volume.restrict (Set.Ioc 0 (T.edgeLen j)))

attribute [nolint defsWithUnderscore] EdgePotentials.pot

/-- Fourier-sine transform `\mathcal{F}(f)(z) = (2/L) ∫_0^L f(x) sin((zπ/L)(L - x)) dx` on
`(0, L)`. -/
@[nolint defsWithUnderscore]
noncomputable abbrev fourierSineTransform (L : ℝ) (f : ℝ → ℂ) (z : ℂ) : ℂ :=
  MeasureTheory.fourierSineTransform L f z

/-- `n`-th Fourier-sine coefficient `q_{j,n} = (2/L) ∫_0^L f(x) sin((nπ/L)(L - x)) dx` on
`(0, L)`. -/
@[nolint defsWithUnderscore]
noncomputable abbrev fourierSineCoeff (L : ℝ) (f : ℝ → ℂ) (n : ℕ) : ℂ :=
  MeasureTheory.fourierSineCoeff L f n

/-- Product `∏_{k ≠ j} sin(z l_k)` over all radial edges other than `j`. -/
@[expose, nolint defsWithUnderscore] noncomputable def otherSinProd {m : ℕ} (T : StarGraphConfig m)
    (j : Fin m) (z : ℂ) : ℂ :=
  ∏ k ∈ Finset.univ.erase j, Complex.sin (z * T.edgeLen k)

/-- Special solution `φ_j(x; z)` on the radial edge `e_j` using the spectral-parameter denominator
`(zπ / l_j)^2 - (nπ / l_j)^2` so that `-φ_j''(x; z) + q_j(x) φ_j(0; z) = (zπ / l_j)^2 φ_j(x; z)`
holds when the prefactor vanishes. -/
@[expose, nolint defsWithUnderscore] noncomputable def starEdgeSol {m : ℕ} (T : StarGraphConfig m)
    (Q : EdgePotentials T) (j : Fin m) (x : ℝ) (z : ℂ) : ℂ :=
  let lj : ℂ := T.edgeLen j
  let lamZ : ℂ := (z * Real.pi / lj) ^ 2
  (Complex.sin (z * Real.pi * (1 - (x : ℂ) / lj)) +
    Complex.sin (z * lj) *
      ∑' n : ℕ,
        let n1 : ℂ := ((n + 1 : ℕ) : ℂ)
        let lamN : ℂ := (n1 * Real.pi / lj) ^ 2
        (fourierSineCoeff (T.edgeLen j) (Q.pot j) (n + 1) *
          Complex.sin ((n1 * Real.pi / lj) * (lj - x))) / (lamZ - lamN)) *
    otherSinProd T j z

/-- Verbatim formula for `φ_j(x; z)` written in Eq. (2.3) with unscaled denominator
`z^2 - (nπ / l_j)^2`. -/
@[expose, nolint defsWithUnderscore] noncomputable def starEdgeSolPaper {m : ℕ}
    (T : StarGraphConfig m) (Q : EdgePotentials T) (j : Fin m) (x : ℝ) (z : ℂ) : ℂ :=
  let lj : ℂ := T.edgeLen j
  (Complex.sin (z * Real.pi * (1 - (x : ℂ) / lj)) +
    Complex.sin (z * lj) *
      ∑' n : ℕ,
        let n1 : ℂ := ((n + 1 : ℕ) : ℂ)
        let lamN : ℂ := (n1 * Real.pi / lj) ^ 2
        (fourierSineCoeff (T.edgeLen j) (Q.pot j) (n + 1) *
          Complex.sin ((n1 * Real.pi / lj) * (lj - x))) / (z ^ 2 - lamN)) *
    otherSinProd T j z

/-- Spatial derivative `φ_j'(x; z)` of `starEdgeSol` along the radial edge `e_j`. -/
@[expose, nolint defsWithUnderscore] noncomputable def starEdgeSolDeriv {m : ℕ}
    (T : StarGraphConfig m) (Q : EdgePotentials T) (j : Fin m) (x : ℝ) (z : ℂ) : ℂ :=
  let lj : ℂ := T.edgeLen j
  let lamZ : ℂ := (z * Real.pi / lj) ^ 2
  (-(z * Real.pi / lj) * Complex.cos (z * Real.pi * (1 - (x : ℂ) / lj)) -
    Complex.sin (z * lj) *
      ∑' n : ℕ,
        let n1 : ℂ := ((n + 1 : ℕ) : ℂ)
        let lamN : ℂ := (n1 * Real.pi / lj) ^ 2
        (n1 * Real.pi / lj) *
          (fourierSineCoeff (T.edgeLen j) (Q.pot j) (n + 1) *
            Complex.cos ((n1 * Real.pi / lj) * (lj - x))) / (lamZ - lamN)) *
    otherSinProd T j z

/-- Central-vertex derivative `φ_j'(0; z)` of `starEdgeSol` at `x = 0`. -/
@[expose, nolint defsWithUnderscore] noncomputable def starEdgeSolDerivZero {m : ℕ}
    (T : StarGraphConfig m) (Q : EdgePotentials T) (j : Fin m) (z : ℂ) : ℂ :=
  let lj : ℂ := T.edgeLen j
  let lamZ : ℂ := (z * Real.pi / lj) ^ 2
  (-(z * Real.pi / lj) * Complex.cos (z * Real.pi) -
    Complex.sin (z * lj) *
      ∑' n : ℕ,
        let n1 : ℂ := ((n + 1 : ℕ) : ℂ)
        let lamN : ℂ := (n1 * Real.pi / lj) ^ 2
        ((-1 : ℂ) ^ (n + 1) * n1 * Real.pi / lj) *
          fourierSineCoeff (T.edgeLen j) (Q.pot j) (n + 1) / (lamZ - lamN)) *
    otherSinProd T j z

/-- Special solution `φ_j^{ext}(x; z) = sin(zπ(1 - x / l̄_j)) ∏_{k ≠ j} sin(z l_k)` on the
extended outer edge `ē_j` of length `l̄_j`. -/
@[expose, nolint defsWithUnderscore] noncomputable def extEdgeSol {m : ℕ} (T : StarGraphConfig m)
    (j : Fin m) (x : ℝ) (z : ℂ) : ℂ :=
  Complex.sin (z * Real.pi * (1 - (x : ℂ) / T.extEdgeLen j)) * otherSinProd T j z

/-- Characteristic function `Φ(z)` of Eq. (2.13) on the extended non-local star graph `T̄`. -/
@[expose, nolint defsWithUnderscore] noncomputable def charFunc {m : ℕ} (T : StarGraphConfig m)
    (Q : EdgePotentials T) (z : ℂ) : ℂ :=
  (∑ j : Fin m,
    let lj : ℂ := T.edgeLen j
    ((∫ x in (0 : ℝ)..T.edgeLen j,
        Complex.sin (z * Real.pi * (1 - (x : ℂ) / lj)) * conj (Q.pot j x)) +
      Complex.sin (z * lj) *
        ∑' n : ℕ,
          let n1 : ℂ := ((n + 1 : ℕ) : ℂ)
          let qjn := fourierSineCoeff (T.edgeLen j) (Q.pot j) (n + 1)
          (qjn * conj qjn) / (z ^ 2 - (n1 * Real.pi / lj) ^ 2)) *
      otherSinProd T j z) +
  (∑ j : Fin m,
    let lj : ℂ := T.edgeLen j
    ((z * Real.pi / lj) * Complex.cos (z * Real.pi) +
      Complex.sin (z * lj) *
        ∑' n : ℕ,
          let n1 : ℂ := ((n + 1 : ℕ) : ℂ)
          let qjn := fourierSineCoeff (T.edgeLen j) (Q.pot j) (n + 1)
          ((-1 : ℂ) ^ (n + 1) * n1 * Real.pi / lj) * qjn /
            (z ^ 2 - (n1 * Real.pi / lj) ^ 2)) *
      otherSinProd T j z) +
  (∑ j : Fin m,
    let lj : ℂ := T.edgeLen j
    let lbj : ℂ := T.extEdgeLen j
    let lbprev : ℂ := T.extEdgeLen (prevIdx T.two_le_edges j)
    ((z * Real.pi / lj) + (z * Real.pi / lbprev) + (z * Real.pi / lbj) * Complex.cos (z * Real.pi) +
      Complex.sin (z * lj) *
        ∑' n : ℕ,
          let n1 : ℂ := ((n + 1 : ℕ) : ℂ)
          let qjn := fourierSineCoeff (T.edgeLen j) (Q.pot j) (n + 1)
          (n1 * Real.pi / lj) * qjn / (z ^ 2 - (n1 * Real.pi / lj) ^ 2)) *
      otherSinProd T j z)

/-- Characteristic function `Φ_{aligned}(z)` using edge-frequency sine kernel `sin(z (l_j - x))`
in the first Fourier pairing so its residue at `z = nπ / l_j` matches Eq. (3.14). -/
@[expose, nolint defsWithUnderscore] noncomputable def charFuncAligned {m : ℕ}
    (T : StarGraphConfig m) (Q : EdgePotentials T) (z : ℂ) : ℂ :=
  (∑ j : Fin m,
    let lj : ℂ := T.edgeLen j
    ((∫ x in (0 : ℝ)..T.edgeLen j,
        Complex.sin (z * (lj - (x : ℂ))) * conj (Q.pot j x)) +
      Complex.sin (z * lj) *
        ∑' n : ℕ,
          let n1 : ℂ := ((n + 1 : ℕ) : ℂ)
          let qjn := fourierSineCoeff (T.edgeLen j) (Q.pot j) (n + 1)
          (qjn * conj qjn) / (z ^ 2 - (n1 * Real.pi / lj) ^ 2)) *
      otherSinProd T j z) +
  (∑ j : Fin m,
    let lj : ℂ := T.edgeLen j
    ((z * Real.pi / lj) * Complex.cos (z * Real.pi) +
      Complex.sin (z * lj) *
        ∑' n : ℕ,
          let n1 : ℂ := ((n + 1 : ℕ) : ℂ)
          let qjn := fourierSineCoeff (T.edgeLen j) (Q.pot j) (n + 1)
          ((-1 : ℂ) ^ (n + 1) * n1 * Real.pi / lj) * qjn /
            (z ^ 2 - (n1 * Real.pi / lj) ^ 2)) *
      otherSinProd T j z) +
  (∑ j : Fin m,
    let lj : ℂ := T.edgeLen j
    let lbj : ℂ := T.extEdgeLen j
    let lbprev : ℂ := T.extEdgeLen (prevIdx T.two_le_edges j)
    ((z * Real.pi / lj) + (z * Real.pi / lbprev) + (z * Real.pi / lbj) * Complex.cos (z * Real.pi) +
      Complex.sin (z * lj) *
        ∑' n : ℕ,
          let n1 : ℂ := ((n + 1 : ℕ) : ℂ)
          let qjn := fourierSineCoeff (T.edgeLen j) (Q.pot j) (n + 1)
          (n1 * Real.pi / lj) * qjn / (z ^ 2 - (n1 * Real.pi / lj) ^ 2)) *
      otherSinProd T j z)

/-- Exact non-local Kirchhoff boundary functional `-𝒦(z)` obtained by substituting `starEdgeSol`
and `extEdgeSol` into the boundary condition of Eq. (1.5) (with spectral denominators, exact
`l_j / 2` inner-product factors, and cyclic outer-edge reindexing). -/
@[expose, nolint defsWithUnderscore] noncomputable def charFuncKirchhoff {m : ℕ}
    (T : StarGraphConfig m) (Q : EdgePotentials T) (z : ℂ) : ℂ :=
  (∑ j : Fin m,
    let lj : ℂ := T.edgeLen j
    let lamZ : ℂ := (z * Real.pi / lj) ^ 2
    ((∫ x in (0 : ℝ)..T.edgeLen j,
        Complex.sin (z * Real.pi * (1 - (x : ℂ) / lj)) * conj (Q.pot j x)) +
      Complex.sin (z * lj) *
        ∑' n : ℕ,
          let n1 : ℂ := ((n + 1 : ℕ) : ℂ)
          let qjn := fourierSineCoeff (T.edgeLen j) (Q.pot j) (n + 1)
          ((lj / 2) * qjn * conj qjn) / (lamZ - (n1 * Real.pi / lj) ^ 2)) *
      otherSinProd T j z) +
  (∑ j : Fin m,
    let lj : ℂ := T.edgeLen j
    let lamZ : ℂ := (z * Real.pi / lj) ^ 2
    ((z * Real.pi / lj) * Complex.cos (z * Real.pi) +
      Complex.sin (z * lj) *
        ∑' n : ℕ,
          let n1 : ℂ := ((n + 1 : ℕ) : ℂ)
          let qjn := fourierSineCoeff (T.edgeLen j) (Q.pot j) (n + 1)
          ((-1 : ℂ) ^ (n + 1) * n1 * Real.pi / lj) * qjn /
            (lamZ - (n1 * Real.pi / lj) ^ 2)) *
      otherSinProd T j z) +
  (∑ j : Fin m,
    let lj : ℂ := T.edgeLen j
    let lbj : ℂ := T.extEdgeLen j
    let lamZ : ℂ := (z * Real.pi / lj) ^ 2
    ((z * Real.pi / lj) + (z * Real.pi / lbj) + (z * Real.pi / lbj) * Complex.cos (z * Real.pi) +
      Complex.sin (z * lj) *
        ∑' n : ℕ,
          let n1 : ℂ := ((n + 1 : ℕ) : ℂ)
          let qjn := fourierSineCoeff (T.edgeLen j) (Q.pot j) (n + 1)
          (n1 * Real.pi / lj) * qjn / (lamZ - (n1 * Real.pi / lj) ^ 2)) *
      otherSinProd T j z)

/-- Smooth edge-profile triple `(ψ_j, ψ_j', ψ_j'')` along a family of `m` metric graph edges. -/
@[ext]
structure EdgeProfile (m : ℕ) where
  /-- Function values `ψ_j(x)` along edge `j`. -/
  val : Fin m → ℝ → ℂ
  /-- First spatial derivatives `ψ_j'(x)` along edge `j`. -/
  deriv : Fin m → ℝ → ℂ
  /-- Second spatial derivatives `ψ_j''(x)` along edge `j`. -/
  secondDeriv : Fin m → ℝ → ℂ

attribute [nolint defsWithUnderscore] EdgeProfile.val EdgeProfile.deriv EdgeProfile.secondDeriv

/-- Classical solution predicate for the extended non-local Sturm–Liouville system Eq. (1.5)
at spectral parameter `z ∈ ℂ` on `T̄`, given radial edge profiles `radial` on `(0, l_j)` and
extended outer edge profiles `outer` on `(0, l̄_j)`. -/
@[expose, nolint defsWithUnderscore] def IsExtendedStarSystemSol {m : ℕ} (T : StarGraphConfig m)
    (Q : EdgePotentials T) (z : ℂ) (radial outer : EdgeProfile m) : Prop :=
  (∀ j, ∀ x ∈ Set.Ioo 0 (T.edgeLen j),
    HasDerivAt (radial.val j) (radial.deriv j x) x ∧
    HasDerivAt (radial.deriv j) (radial.secondDeriv j x) x ∧
    -radial.secondDeriv j x + Q.pot j x * radial.val j 0 =
      (z * Real.pi / T.edgeLen j) ^ 2 * radial.val j x) ∧
  (∀ j, ∀ x ∈ Set.Ioo 0 (T.extEdgeLen j),
    HasDerivAt (outer.val j) (outer.deriv j x) x ∧
    HasDerivAt (outer.deriv j) (outer.secondDeriv j x) x ∧
    -outer.secondDeriv j x = (z * Real.pi / T.extEdgeLen j) ^ 2 * outer.val j x) ∧
  (∀ j, ContinuousOn (radial.val j) (Set.Icc 0 (T.edgeLen j)) ∧
    ContinuousOn (radial.deriv j) (Set.Icc 0 (T.edgeLen j))) ∧
  (∀ j, ContinuousOn (outer.val j) (Set.Icc 0 (T.extEdgeLen j)) ∧
    ContinuousOn (outer.deriv j) (Set.Icc 0 (T.extEdgeLen j))) ∧
  (∀ j, radial.val j (T.edgeLen j) = 0) ∧
  (∀ j k, radial.val j 0 = radial.val k 0) ∧
  (∀ j, radial.val j (T.edgeLen j) = 0 ∧
    outer.val (prevIdx T.two_le_edges j) (T.extEdgeLen (prevIdx T.two_le_edges j)) = 0 ∧
    outer.val j 0 = 0) ∧
  (∑ j : Fin m,
      (radial.deriv j 0 - ∫ x in (0 : ℝ)..T.edgeLen j, radial.val j x * conj (Q.pot j x)) +
    ∑ j : Fin m,
      (radial.deriv j (T.edgeLen j) +
        outer.deriv (prevIdx T.two_le_edges j) (T.extEdgeLen (prevIdx T.two_le_edges j)) +
        outer.deriv j 0) = 0)

/-! ### Definitional Unfolding Lemmas -/

/-- Definitional unfolding of `nextIdx`. -/
theorem nextIdx_def {m : ℕ} (hm : 2 ≤ m) (j : Fin m) :
    nextIdx hm j = ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩ :=
  MetricGraph.extendedStarNextIdx_apply hm j

/-- Definitional unfolding of `prevIdx`. -/
theorem prevIdx_def {m : ℕ} (hm : 2 ≤ m) (j : Fin m) :
    prevIdx hm j = ⟨(j.val + (m - 1)) % m, Nat.mod_lt _ (by omega)⟩ :=
  MetricGraph.extendedStarPrevIdx_apply hm j

/-- Definitional unfolding of `fourierSineTransform`. -/
theorem fourierSineTransform_def (L : ℝ) (f : ℝ → ℂ) (z : ℂ) :
    fourierSineTransform L f z =
      (2 / (L : ℂ)) * ∫ x in (0 : ℝ)..L, f x * Complex.sin ((z * Real.pi / L) * (L - x)) :=
  MeasureTheory.fourierSineTransform_apply L f z

/-- Definitional unfolding of `fourierSineCoeff`. -/
theorem fourierSineCoeff_def (L : ℝ) (f : ℝ → ℂ) (n : ℕ) :
    fourierSineCoeff L f n =
      (2 / (L : ℂ)) *
        ∫ x in (0 : ℝ)..L, f x * Complex.sin (((n : ℂ) * Real.pi / L) * (L - x)) :=
  MeasureTheory.fourierSineCoeff_eq_integral L f n

/-- Definitional unfolding of `starEdgeSol`. -/
theorem starEdgeSol_def {m : ℕ} (T : StarGraphConfig m) (Q : EdgePotentials T)
    (j : Fin m) (x : ℝ) (z : ℂ) :
    starEdgeSol T Q j x z =
      let lj : ℂ := T.edgeLen j
      let lamZ : ℂ := (z * Real.pi / lj) ^ 2
      (Complex.sin (z * Real.pi * (1 - (x : ℂ) / lj)) +
        Complex.sin (z * lj) *
          ∑' n : ℕ,
            let n1 : ℂ := ((n + 1 : ℕ) : ℂ)
            let lamN : ℂ := (n1 * Real.pi / lj) ^ 2
            (fourierSineCoeff (T.edgeLen j) (Q.pot j) (n + 1) *
              Complex.sin ((n1 * Real.pi / lj) * (lj - x))) / (lamZ - lamN)) *
        otherSinProd T j z :=
  rfl

/-- Definitional unfolding of `starEdgeSolPaper`. -/
theorem starEdgeSolPaper_def {m : ℕ} (T : StarGraphConfig m) (Q : EdgePotentials T)
    (j : Fin m) (x : ℝ) (z : ℂ) :
    starEdgeSolPaper T Q j x z =
      let lj : ℂ := T.edgeLen j
      (Complex.sin (z * Real.pi * (1 - (x : ℂ) / lj)) +
        Complex.sin (z * lj) *
          ∑' n : ℕ,
            let n1 : ℂ := ((n + 1 : ℕ) : ℂ)
            let lamN : ℂ := (n1 * Real.pi / lj) ^ 2
            (fourierSineCoeff (T.edgeLen j) (Q.pot j) (n + 1) *
              Complex.sin ((n1 * Real.pi / lj) * (lj - x))) / (z ^ 2 - lamN)) *
        otherSinProd T j z :=
  rfl

/-- Definitional unfolding of `starEdgeSolDeriv`. -/
theorem starEdgeSolDeriv_def {m : ℕ} (T : StarGraphConfig m) (Q : EdgePotentials T)
    (j : Fin m) (x : ℝ) (z : ℂ) :
    starEdgeSolDeriv T Q j x z =
      let lj : ℂ := T.edgeLen j
      let lamZ : ℂ := (z * Real.pi / lj) ^ 2
      (-(z * Real.pi / lj) * Complex.cos (z * Real.pi * (1 - (x : ℂ) / lj)) -
        Complex.sin (z * lj) *
          ∑' n : ℕ,
            let n1 : ℂ := ((n + 1 : ℕ) : ℂ)
            let lamN : ℂ := (n1 * Real.pi / lj) ^ 2
            (n1 * Real.pi / lj) *
              (fourierSineCoeff (T.edgeLen j) (Q.pot j) (n + 1) *
                Complex.cos ((n1 * Real.pi / lj) * (lj - x))) / (lamZ - lamN)) *
        otherSinProd T j z :=
  rfl

/-- Definitional unfolding of `starEdgeSolDerivZero`. -/
theorem starEdgeSolDerivZero_def {m : ℕ} (T : StarGraphConfig m) (Q : EdgePotentials T)
    (j : Fin m) (z : ℂ) :
    starEdgeSolDerivZero T Q j z =
      let lj : ℂ := T.edgeLen j
      let lamZ : ℂ := (z * Real.pi / lj) ^ 2
      (-(z * Real.pi / lj) * Complex.cos (z * Real.pi) -
        Complex.sin (z * lj) *
          ∑' n : ℕ,
            let n1 : ℂ := ((n + 1 : ℕ) : ℂ)
            let lamN : ℂ := (n1 * Real.pi / lj) ^ 2
            ((-1 : ℂ) ^ (n + 1) * n1 * Real.pi / lj) *
              fourierSineCoeff (T.edgeLen j) (Q.pot j) (n + 1) / (lamZ - lamN)) *
        otherSinProd T j z :=
  rfl

/-- Definitional unfolding of `charFunc`. -/
theorem charFunc_def {m : ℕ} (T : StarGraphConfig m) (Q : EdgePotentials T) (z : ℂ) :
    charFunc T Q z =
      (∑ j : Fin m,
        let lj : ℂ := T.edgeLen j
        ((∫ x in (0 : ℝ)..T.edgeLen j,
            Complex.sin (z * Real.pi * (1 - (x : ℂ) / lj)) * conj (Q.pot j x)) +
          Complex.sin (z * lj) *
            ∑' n : ℕ,
              let n1 : ℂ := ((n + 1 : ℕ) : ℂ)
              let qjn := fourierSineCoeff (T.edgeLen j) (Q.pot j) (n + 1)
              (qjn * conj qjn) / (z ^ 2 - (n1 * Real.pi / lj) ^ 2)) *
          otherSinProd T j z) +
      (∑ j : Fin m,
        let lj : ℂ := T.edgeLen j
        ((z * Real.pi / lj) * Complex.cos (z * Real.pi) +
          Complex.sin (z * lj) *
            ∑' n : ℕ,
              let n1 : ℂ := ((n + 1 : ℕ) : ℂ)
              let qjn := fourierSineCoeff (T.edgeLen j) (Q.pot j) (n + 1)
              ((-1 : ℂ) ^ (n + 1) * n1 * Real.pi / lj) * qjn /
                (z ^ 2 - (n1 * Real.pi / lj) ^ 2)) *
          otherSinProd T j z) +
      (∑ j : Fin m,
        let lj : ℂ := T.edgeLen j
        let lbj : ℂ := T.extEdgeLen j
        let lbprev : ℂ := T.extEdgeLen (prevIdx T.two_le_edges j)
        ((z * Real.pi / lj) + (z * Real.pi / lbprev) +
          (z * Real.pi / lbj) * Complex.cos (z * Real.pi) +
          Complex.sin (z * lj) *
            ∑' n : ℕ,
              let n1 : ℂ := ((n + 1 : ℕ) : ℂ)
              let qjn := fourierSineCoeff (T.edgeLen j) (Q.pot j) (n + 1)
              (n1 * Real.pi / lj) * qjn / (z ^ 2 - (n1 * Real.pi / lj) ^ 2)) *
          otherSinProd T j z) :=
  rfl

/-- Definitional unfolding of `charFuncAligned`. -/
theorem charFuncAligned_def {m : ℕ} (T : StarGraphConfig m) (Q : EdgePotentials T) (z : ℂ) :
    charFuncAligned T Q z =
      (∑ j : Fin m,
        let lj : ℂ := T.edgeLen j
        ((∫ x in (0 : ℝ)..T.edgeLen j,
            Complex.sin (z * (lj - (x : ℂ))) * conj (Q.pot j x)) +
          Complex.sin (z * lj) *
            ∑' n : ℕ,
              let n1 : ℂ := ((n + 1 : ℕ) : ℂ)
              let qjn := fourierSineCoeff (T.edgeLen j) (Q.pot j) (n + 1)
              (qjn * conj qjn) / (z ^ 2 - (n1 * Real.pi / lj) ^ 2)) *
          otherSinProd T j z) +
      (∑ j : Fin m,
        let lj : ℂ := T.edgeLen j
        ((z * Real.pi / lj) * Complex.cos (z * Real.pi) +
          Complex.sin (z * lj) *
            ∑' n : ℕ,
              let n1 : ℂ := ((n + 1 : ℕ) : ℂ)
              let qjn := fourierSineCoeff (T.edgeLen j) (Q.pot j) (n + 1)
              ((-1 : ℂ) ^ (n + 1) * n1 * Real.pi / lj) * qjn /
                (z ^ 2 - (n1 * Real.pi / lj) ^ 2)) *
          otherSinProd T j z) +
      (∑ j : Fin m,
        let lj : ℂ := T.edgeLen j
        let lbj : ℂ := T.extEdgeLen j
        let lbprev : ℂ := T.extEdgeLen (prevIdx T.two_le_edges j)
        ((z * Real.pi / lj) + (z * Real.pi / lbprev) +
          (z * Real.pi / lbj) * Complex.cos (z * Real.pi) +
          Complex.sin (z * lj) *
            ∑' n : ℕ,
              let n1 : ℂ := ((n + 1 : ℕ) : ℂ)
              let qjn := fourierSineCoeff (T.edgeLen j) (Q.pot j) (n + 1)
              (n1 * Real.pi / lj) * qjn / (z ^ 2 - (n1 * Real.pi / lj) ^ 2)) *
          otherSinProd T j z) :=
  rfl

/-- Definitional unfolding of `charFuncKirchhoff`. -/
theorem charFuncKirchhoff_def {m : ℕ} (T : StarGraphConfig m) (Q : EdgePotentials T) (z : ℂ) :
    charFuncKirchhoff T Q z =
      (∑ j : Fin m,
        let lj : ℂ := T.edgeLen j
        let lamZ : ℂ := (z * Real.pi / lj) ^ 2
        ((∫ x in (0 : ℝ)..T.edgeLen j,
            Complex.sin (z * Real.pi * (1 - (x : ℂ) / lj)) * conj (Q.pot j x)) +
          Complex.sin (z * lj) *
            ∑' n : ℕ,
              let n1 : ℂ := ((n + 1 : ℕ) : ℂ)
              let qjn := fourierSineCoeff (T.edgeLen j) (Q.pot j) (n + 1)
              ((lj / 2) * qjn * conj qjn) / (lamZ - (n1 * Real.pi / lj) ^ 2)) *
          otherSinProd T j z) +
      (∑ j : Fin m,
        let lj : ℂ := T.edgeLen j
        let lamZ : ℂ := (z * Real.pi / lj) ^ 2
        ((z * Real.pi / lj) * Complex.cos (z * Real.pi) +
          Complex.sin (z * lj) *
            ∑' n : ℕ,
              let n1 : ℂ := ((n + 1 : ℕ) : ℂ)
              let qjn := fourierSineCoeff (T.edgeLen j) (Q.pot j) (n + 1)
              ((-1 : ℂ) ^ (n + 1) * n1 * Real.pi / lj) * qjn /
                (lamZ - (n1 * Real.pi / lj) ^ 2)) *
          otherSinProd T j z) +
      (∑ j : Fin m,
        let lj : ℂ := T.edgeLen j
        let lbj : ℂ := T.extEdgeLen j
        let lamZ : ℂ := (z * Real.pi / lj) ^ 2
        ((z * Real.pi / lj) + (z * Real.pi / lbj) +
          (z * Real.pi / lbj) * Complex.cos (z * Real.pi) +
          Complex.sin (z * lj) *
            ∑' n : ℕ,
              let n1 : ℂ := ((n + 1 : ℕ) : ℂ)
              let qjn := fourierSineCoeff (T.edgeLen j) (Q.pot j) (n + 1)
              (n1 * Real.pi / lj) * qjn / (lamZ - (n1 * Real.pi / lj) ^ 2)) *
          otherSinProd T j z) :=
  rfl

end

end Papers.arxiv_2506_22322
