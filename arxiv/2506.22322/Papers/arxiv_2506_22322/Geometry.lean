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

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Papers.arxiv_2506_22322.Defs

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Cyclic Indexing, Star-Graph Geometry, and Fourier-Sine Lemmas

Foundational geometric and algebraic lemmas for the extended non-local star graph `T̄` in
`arXiv:2506.22322v1` (proved under standard Lean axioms):
* Cyclic index inversion identities `prevIdx_nextIdx` and `nextIdx_prevIdx` on `Fin m` (`2 ≤ m`),
  recalled from `PaperLib.Analysis.MetricGraph.ExtendedStarGraph`.
* Euclidean Law of Cosines, positivity, angle uniqueness, and identification with Mathlib's
  `InnerProductGeometry.angle` (`angle_eq_euclideanAngle`) for `StarGraphConfig`.
* Zero evaluation and `a.e.` congruence for `fourierSineCoeff`, plus `a.e.` potential invariance
  for `charFunc`, `charFuncAligned`, and `charFuncKirchhoff`.
* Definitional unfolding for `otherSinProd` and `extEdgeSol`, plus the double-sum Kirchhoff
  equivalence `double_sum_kirchhoff_eq_zero_iff` and
  `isExtendedStarSystemSol_kirchhoff_double_sum_iff`.
-/

namespace Papers.arxiv_2506_22322

public section

open scoped ComplexConjugate

/-! ### Cyclic Indexing on `Fin m` -/

/-- Applying `prevIdx` after `nextIdx` recovers the original index on `Fin m`. -/
theorem prevIdx_nextIdx {m : ℕ} (hm : 2 ≤ m) (j : Fin m) :
    prevIdx hm (nextIdx hm j) = j :=
  MetricGraph.extendedStarPrevIdx_nextIdx hm j

/-- Applying `nextIdx` after `prevIdx` recovers the original index on `Fin m`. -/
theorem nextIdx_prevIdx {m : ℕ} (hm : 2 ≤ m) (j : Fin m) :
    nextIdx hm (prevIdx hm j) = j :=
  MetricGraph.extendedStarNextIdx_prevIdx hm j

/-! ### Planar Star Graph Geometry -/

/-- Definitional unfolding of the extended outer edge length `T.extEdgeLen j`. -/
theorem extEdgeLen_def {m : ℕ} (T : StarGraphConfig m) (j : Fin m) :
    T.extEdgeLen j = ‖T.vertex (nextIdx T.two_le_edges j) - T.vertex j‖ :=
  EuclideanGeometry.StarGraphConfig.extEdgeLen_apply T j

/-- Law of Cosines relating the extended outer edge length, adjacent radial edge lengths,
and inter-edge angle. -/
theorem extEdgeLen_sq_eq_law_of_cosines {m : ℕ} (T : StarGraphConfig m) (j : Fin m) :
    T.extEdgeLen j ^ 2 =
      T.edgeLen j ^ 2 + T.edgeLen (nextIdx T.two_le_edges j) ^ 2 -
        2 * T.edgeLen j * T.edgeLen (nextIdx T.two_le_edges j) * Real.cos (T.angle j) :=
  EuclideanGeometry.StarGraphConfig.extEdgeLen_sq_eq_law_of_cosines T j

/-- Every extended outer edge has strictly positive length. -/
theorem extEdgeLen_pos {m : ℕ} (T : StarGraphConfig m) (j : Fin m) :
    0 < T.extEdgeLen j :=
  EuclideanGeometry.StarGraphConfig.extEdgeLen_pos T j

/-- If two star graph configurations have equal radial edge lengths and equal extended outer
edge lengths, then their inter-edge angles coincide. -/
theorem angle_eq_of_extEdgeLen_eq {m : ℕ} (T₁ T₂ : StarGraphConfig m)
    (hlen : T₁.edgeLen = T₂.edgeLen) (j : Fin m)
    (hext : T₁.extEdgeLen j = T₂.extEdgeLen j) :
    T₁.angle j = T₂.angle j :=
  EuclideanGeometry.StarGraphConfig.angle_eq_of_extEdgeLen_eq T₁ T₂ hlen j hext

/-- Each inter-edge angle `T.angle j` coincides with Mathlib's unoriented inner-product angle
between `T.vertex j` and `T.vertex (nextIdx T.two_le_edges j)`. -/
theorem angle_eq_euclideanAngle {m : ℕ} (T : StarGraphConfig m) (j : Fin m) :
    T.angle j = InnerProductGeometry.angle (T.vertex j) (T.vertex (nextIdx T.two_le_edges j)) := by
  let k := nextIdx T.two_le_edges j
  have hθ := T.angle_mem_Ioc j
  have hl1 : T.edgeLen j ≠ 0 := (T.edgeLen_pos j).ne'
  have hl2 : T.edgeLen k ≠ 0 := (T.edgeLen_pos k).ne'
  rw [InnerProductGeometry.angle, T.norm_vertex j, T.norm_vertex k, T.inner_vertex_next j,
    mul_div_cancel_left₀ _ (mul_ne_zero hl1 hl2), Real.arccos_cos hθ.1.le hθ.2]

/-! ### Special Solutions and Fourier-Sine Lemmas -/

/-- Definitional unfolding of `otherSinProd`. -/
theorem otherSinProd_def {m : ℕ} (T : StarGraphConfig m) (j : Fin m) (z : ℂ) :
    otherSinProd T j z = ∏ k ∈ Finset.univ.erase j, Complex.sin (z * T.edgeLen k) :=
  rfl

/-- Definitional unfolding of `extEdgeSol`. -/
theorem extEdgeSol_def {m : ℕ} (T : StarGraphConfig m) (j : Fin m) (x : ℝ) (z : ℂ) :
    extEdgeSol T j x z =
      Complex.sin (z * Real.pi * (1 - (x : ℂ) / T.extEdgeLen j)) * otherSinProd T j z :=
  rfl

/-- The zeroth Fourier-sine coefficient vanishes identically. -/
theorem fourierSineCoeff_zero (L : ℝ) (f : ℝ → ℂ) :
    fourierSineCoeff L f 0 = 0 :=
  MeasureTheory.fourierSineCoeff_zero L f

/-- Almost-everywhere equal potentials on `(0, L]` have identical Fourier-sine coefficients. -/
theorem fourierSineCoeff_congr_ae {L : ℝ} (hL : 0 < L) {f₁ f₂ : ℝ → ℂ}
    (h : f₁ =ᵐ[MeasureTheory.volume.restrict (Set.Ioc 0 L)] f₂) (n : ℕ) :
    fourierSineCoeff L f₁ n = fourierSineCoeff L f₂ n :=
  MeasureTheory.fourierSineCoeff_congr_ae hL h n

private lemma otherSinProd_congr_edgeLen {m : ℕ} {T₁ T₂ : StarGraphConfig m}
    (hlen : T₁.edgeLen = T₂.edgeLen) (j : Fin m) (z : ℂ) :
    otherSinProd T₁ j z = otherSinProd T₂ j z := by
  simp only [otherSinProd_def, hlen]

private lemma fourierSineCoeff_congr_edgeLen_ae {m : ℕ} {T₁ T₂ : StarGraphConfig m}
    (hlen : T₁.edgeLen = T₂.edgeLen) {Q₁ : EdgePotentials T₁} {Q₂ : EdgePotentials T₂}
    (hpot : ∀ j : Fin m,
      Q₁.pot j =ᵐ[MeasureTheory.volume.restrict (Set.Ioc 0 (T₁.edgeLen j))] Q₂.pot j)
    (j : Fin m) (n : ℕ) :
    fourierSineCoeff (T₂.edgeLen j) (Q₁.pot j) n =
      fourierSineCoeff (T₂.edgeLen j) (Q₂.pot j) n := by
  refine fourierSineCoeff_congr_ae (T₂.edgeLen_pos j) ?_ n
  simpa only [← hlen] using hpot j

private lemma integral_sin_conj_congr_edgeLen_ae {m : ℕ} {T₁ T₂ : StarGraphConfig m}
    (hlen : T₁.edgeLen = T₂.edgeLen) {Q₁ : EdgePotentials T₁} {Q₂ : EdgePotentials T₂}
    (hpot : ∀ j : Fin m,
      Q₁.pot j =ᵐ[MeasureTheory.volume.restrict (Set.Ioc 0 (T₁.edgeLen j))] Q₂.pot j)
    (j : Fin m) (k : ℝ → ℂ) :
    (∫ x in (0 : ℝ)..T₂.edgeLen j, k x * conj (Q₁.pot j x)) =
      ∫ x in (0 : ℝ)..T₂.edgeLen j, k x * conj (Q₂.pot j x) := by
  refine intervalIntegral.integral_congr_ae ?_
  have h12 : Q₁.pot j =ᵐ[MeasureTheory.volume.restrict (Set.Ioc 0 (T₂.edgeLen j))] Q₂.pot j := by
    simpa only [← hlen] using hpot j
  have hu : Q₁.pot j =ᵐ[MeasureTheory.volume.restrict (Set.uIoc 0 (T₂.edgeLen j))] Q₂.pot j :=
    MeasureTheory.ae_restrict_of_ae_restrict_of_subset
      (Set.uIoc_of_le (T₂.edgeLen_pos j).le).subset h12
  filter_upwards [MeasureTheory.ae_imp_of_ae_restrict hu] with x hx hxmem
  rw [hx hxmem]

private lemma extEdgeLen_prevIdx_congr {m : ℕ} {T₁ T₂ : StarGraphConfig m}
    (hext : ∀ j : Fin m, T₁.extEdgeLen j = T₂.extEdgeLen j) (j : Fin m) :
    T₁.extEdgeLen (prevIdx T₁.two_le_edges j) = T₂.extEdgeLen (prevIdx T₂.two_le_edges j) := by
  have hidx : prevIdx T₁.two_le_edges j = prevIdx T₂.two_le_edges j := by ext; rfl
  rw [hidx, hext]

/-- Characteristic function `charFunc` depends only on the `L²(0, l_j)` equivalence classes of
the radial potentials `Q.pot j` and on the radial and extended edge lengths. -/
theorem charFunc_congr_ae {m : ℕ} {T₁ T₂ : StarGraphConfig m}
    (hlen : T₁.edgeLen = T₂.edgeLen)
    (hext : ∀ j : Fin m, T₁.extEdgeLen j = T₂.extEdgeLen j)
    {Q₁ : EdgePotentials T₁} {Q₂ : EdgePotentials T₂}
    (hpot : ∀ j : Fin m,
      Q₁.pot j =ᵐ[MeasureTheory.volume.restrict (Set.Ioc 0 (T₁.edgeLen j))] Q₂.pot j)
    (z : ℂ) :
    charFunc T₁ Q₁ z = charFunc T₂ Q₂ z := by
  simp only [charFunc_def, otherSinProd_congr_edgeLen hlen, extEdgeLen_prevIdx_congr hext,
    hext _, hlen, fourierSineCoeff_congr_edgeLen_ae hlen hpot,
    integral_sin_conj_congr_edgeLen_ae hlen hpot]

/-- Aligned characteristic function `charFuncAligned` depends only on the `L²(0, l_j)`
equivalence classes of `Q.pot j` and on the radial and extended edge lengths. -/
theorem charFuncAligned_congr_ae {m : ℕ} {T₁ T₂ : StarGraphConfig m}
    (hlen : T₁.edgeLen = T₂.edgeLen)
    (hext : ∀ j : Fin m, T₁.extEdgeLen j = T₂.extEdgeLen j)
    {Q₁ : EdgePotentials T₁} {Q₂ : EdgePotentials T₂}
    (hpot : ∀ j : Fin m,
      Q₁.pot j =ᵐ[MeasureTheory.volume.restrict (Set.Ioc 0 (T₁.edgeLen j))] Q₂.pot j)
    (z : ℂ) :
    charFuncAligned T₁ Q₁ z = charFuncAligned T₂ Q₂ z := by
  simp only [charFuncAligned_def, otherSinProd_congr_edgeLen hlen, extEdgeLen_prevIdx_congr hext,
    hext _, hlen, fourierSineCoeff_congr_edgeLen_ae hlen hpot,
    integral_sin_conj_congr_edgeLen_ae hlen hpot]

/-- Non-local Kirchhoff characteristic function `charFuncKirchhoff` depends only on the
`L²(0, l_j)` equivalence classes of `Q.pot j` and on the radial and extended edge lengths. -/
theorem charFuncKirchhoff_congr_ae {m : ℕ} {T₁ T₂ : StarGraphConfig m}
    (hlen : T₁.edgeLen = T₂.edgeLen)
    (hext : ∀ j : Fin m, T₁.extEdgeLen j = T₂.extEdgeLen j)
    {Q₁ : EdgePotentials T₁} {Q₂ : EdgePotentials T₂}
    (hpot : ∀ j : Fin m,
      Q₁.pot j =ᵐ[MeasureTheory.volume.restrict (Set.Ioc 0 (T₁.edgeLen j))] Q₂.pot j)
    (z : ℂ) :
    charFuncKirchhoff T₁ Q₁ z = charFuncKirchhoff T₂ Q₂ z := by
  simp only [charFuncKirchhoff_def, otherSinProd_congr_edgeLen hlen, hext _, hlen,
    fourierSineCoeff_congr_edgeLen_ae hlen hpot, integral_sin_conj_congr_edgeLen_ae hlen hpot]

/-! ### Kirchhoff Double-Sum Equivalence -/

/-- Vanishing of the symmetric double Kirchhoff sum over `Fin m × Fin m` (`2 ≤ m`) is
equivalent to vanishing of the sum of the two single sums. -/
theorem double_sum_kirchhoff_eq_zero_iff {m : ℕ} (hm : 2 ≤ m) (A B : Fin m → ℂ) :
    (∑ j : Fin m, ∑ j' : Fin m, (A j + B j') = 0) ↔
      (∑ j : Fin m, A j + ∑ j' : Fin m, B j' = 0) :=
  MetricGraph.double_sum_kirchhoff_eq_zero_iff hm A B

/-- Exact equivalence between the double-sum non-local Kirchhoff condition written in
Eq. (1.5) and the separated single-sum condition used in `IsExtendedStarSystemSol`. -/
theorem isExtendedStarSystemSol_kirchhoff_double_sum_iff {m : ℕ} (T : StarGraphConfig m)
    (Q : EdgePotentials T) (_z : ℂ) (radial outer : EdgeProfile m) :
    (∑ j : Fin m, ∑ j' : Fin m,
      ((radial.deriv j 0 - ∫ x in (0 : ℝ)..T.edgeLen j, radial.val j x * conj (Q.pot j x)) +
        (radial.deriv j' (T.edgeLen j') +
          outer.deriv (prevIdx T.two_le_edges j') (T.extEdgeLen (prevIdx T.two_le_edges j')) +
          outer.deriv j' 0)) = 0) ↔
      (∑ j : Fin m,
        (radial.deriv j 0 - ∫ x in (0 : ℝ)..T.edgeLen j, radial.val j x * conj (Q.pot j x)) +
      ∑ j' : Fin m,
        (radial.deriv j' (T.edgeLen j') +
          outer.deriv (prevIdx T.two_le_edges j') (T.extEdgeLen (prevIdx T.two_le_edges j')) +
          outer.deriv j' 0) = 0) :=
  double_sum_kirchhoff_eq_zero_iff T.two_le_edges
    (fun j ↦ radial.deriv j 0 - ∫ x in (0 : ℝ)..T.edgeLen j, radial.val j x * conj (Q.pot j x))
    _

end

end Papers.arxiv_2506_22322
