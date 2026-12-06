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

public import Papers.arxiv_2506_22322.InverseUniqueness
public import Papers.arxiv_2506_22322.Witnesses

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Pi.Irrational

/-!
# Source Discrepancy Counterexamples (`arXiv:2506.22322v1`)

This module formalizes compiling counterexamples on genuine planar star graphs in
`EuclideanSpace ℝ (Fin 2)` backing every source discrepancy documented in
`Papers/arxiv_2506_22322/README.md` (`## Formalization Notes`):
1. **Spectral lattice & pairwise rational independence (Proposition 3.2, Theorem 3.4)**:
   * `commensurateStarA`, `commensurateStarB`, `counterexample_prop_3_2_integer_lattice`, and
     `counterexample_thm_3_3_integer_lattice`: equal commensurate lengths `l_j = π` with identical
     characteristic functions on `ℤ` (away from the active `n = 0` poles `±1` for Theorem 3.4)
     but distinct angles (`2π/3 ≠ π/2`) or potentials.
   * `unitStarA`, `unitStarB`, `counterexample_prop_3_2_commensurate_scaled_lattice`, and
     `counterexample_thm_3_3_commensurate_scaled_lattice`: equal unit lengths `l_j = 1`
     (`l_j / π ∉ ℚ` for every `j`, yet `l_i / l_j = 1 ∈ ℚ`) with identical characteristic
     functions on the edge-scaled lattice `(ℤ \ {0}) π / l_j` (away from the active `n = 0` poles
     `±π` for Theorem 3.4) and distinct angles or potentials.
2. **Non-uniqueness of real parts without non-resonance / `L²`-smallness (Theorem 3.4)**:
   * `resonantRealPotential`, `counterexample_thm_3_3_large_real_potential`,
     `counterexample_thm_3_3_charFuncAligned_off_poles`, and
     `counterexample_thm_3_3_sampleStarGraph_off_poles`: distinct real potentials satisfying both
     the quadratic Fourier-sine residue system Eq. (3.14) for all `n` and
     `\Phi_{aligned}(T, Q_1, z) = \Phi_{aligned}(T, Q_2, z)` everywhere off the Dirichlet poles.
3. **Spectral denominator scaling, vertex factors, `charFunc` kernel, and Lemma 3.3**:
   * `twoModePotentials` (`q_0(x) = \sin(2\pi(1 - x))`) and
     `counterexample_lemma_3_1_nonzero_residual`: genuine `C²` differentiability and nonzero
     differential-operator residual (`-\sin(1)^3 ≠ 0`) of `starEdgeSol` at
     `(j, x, z) = (0, 1/4, 1)` on `sampleStarGraph` off all active poles.
   * `oneModePotentials` and `counterexample_starEdgeSolPaper_mismatch`: mismatch between the
     unscaled denominator `z^2 - (nπ / l_j)^2` in Eq. (2.3) and `(zπ / l_j)^2 - (nπ / l_j)^2`.
   * `counterexample_eq_119_non_integer`: failure of `\phi_0(0; z) = \sin(z\pi)` at `z = 1 / 2`.
   * `counterexample_eq_288_single_vertex_factor`: mismatch between `otherSinProd T (prevIdx _ j) z`
     and `otherSinProd T j z` in `Top_Star.tex:152` at vertex `1`, `z = 1`.
   * `counterexample_charFunc_vs_charFuncAligned_residue`: mismatch between the `charFunc` integral
     kernel `\sin(z\pi(1 - x / l_j))` and `(l_j / 2) \overline{q_{j,n}}` at `z = \pi / l_0`.
   * `counterexample_lemma_3_3_unscaled_rhs`: mismatch between `\int_0^L f(x)\sin(z(L - x)) dx`
     and the unscaled integral `\int_0^\pi f(x)\sin(z x) dx` in Lemma 3.3.
-/

namespace Papers.arxiv_2506_22322

public section

open scoped ComplexConjugate
open MeasureTheory Set intervalIntegral

private lemma nextIdx_fin3_0 :
    MetricGraph.extendedStarNextIdx (by norm_num : 2 ≤ 3) ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
  rw [MetricGraph.extendedStarNextIdx_apply]; decide
private lemma nextIdx_fin3_1 :
    MetricGraph.extendedStarNextIdx (by norm_num : 2 ≤ 3) ⟨1, by omega⟩ = ⟨2, by omega⟩ := by
  rw [MetricGraph.extendedStarNextIdx_apply]; decide
private lemma nextIdx_fin3_2 :
    MetricGraph.extendedStarNextIdx (by norm_num : 2 ≤ 3) ⟨2, by omega⟩ = ⟨0, by omega⟩ := by
  rw [MetricGraph.extendedStarNextIdx_apply]; decide

/-! ### 1. Counterexamples for Proposition 3.2 & Theorem 3.4 (Formalization Note 1) -/

/-- Equilateral `3`-edge planar star graph with equal radial edge lengths `r > 0` and angles
`(2π/3, 2π/3, 2π/3)`. -/
@[expose, nolint defsWithUnderscore] noncomputable def scaledEquilateralStar (r : ℝ) (hr : 0 < r) :
    StarGraphConfig 3 where
  two_le_edges := by norm_num
  edgeLen := ![r, r, r]
  edgeLen_pos j := by fin_cases j <;> exact hr
  vertex := ![vec2 r 0, vec2 (-(r / 2)) (r * Real.sqrt 3 / 2),
    vec2 (-(r / 2)) (-(r * Real.sqrt 3 / 2))]
  norm_vertex j := by
    have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      refine vec2_norm_of_nonneg hr.le ?_ <;> nlinarith
  angle := ![2 * Real.pi / 3, 2 * Real.pi / 3, 2 * Real.pi / 3]
  angle_mem_Ioc j := by
    fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mem_Ioc] <;>
      exact ⟨by positivity, by linarith [Real.pi_pos]⟩
  inner_vertex_next j := by
    have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub]; norm_num
    have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    fin_cases j
    · rw [nextIdx_fin3_0]; simp [vec2_inner, hcos]; nlinarith
    · rw [nextIdx_fin3_1]; simp [vec2_inner, hcos]; nlinarith
    · rw [nextIdx_fin3_2]; simp [vec2_inner, hcos]; nlinarith

/-- Right-angled `3`-edge planar star graph with equal radial edge lengths `r > 0` and angles
`(π/2, π/2, π)`. -/
@[expose, nolint defsWithUnderscore] noncomputable def scaledRightStar (r : ℝ) (hr : 0 < r) :
    StarGraphConfig 3 where
  two_le_edges := by norm_num
  edgeLen := ![r, r, r]
  edgeLen_pos j := by fin_cases j <;> exact hr
  vertex := ![vec2 r 0, vec2 0 r, vec2 (-r) 0]
  norm_vertex j := by
    fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      exact vec2_norm_of_nonneg hr.le (by ring)
  angle := ![Real.pi / 2, Real.pi / 2, Real.pi]
  angle_mem_Ioc j := by
    fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mem_Ioc] <;>
      exact ⟨by positivity, by linarith [Real.pi_pos]⟩
  inner_vertex_next j := by
    fin_cases j
    · rw [nextIdx_fin3_0]; simp [vec2_inner, Real.cos_pi_div_two]
    · rw [nextIdx_fin3_1]; simp [vec2_inner, Real.cos_pi_div_two]
    · rw [nextIdx_fin3_2]; simp [vec2_inner, Real.cos_pi]

/-- Equilateral `3`-edge planar star graph with `l_0 = l_1 = l_2 = π` and angles
`(2π/3, 2π/3, 2π/3)`. -/
@[expose, nolint defsWithUnderscore] noncomputable def commensurateStarA : StarGraphConfig 3 :=
  scaledEquilateralStar Real.pi Real.pi_pos

/-- Right-angled `3`-edge planar star graph with the same radial edge lengths `l_0 = l_1 = l_2 = π`
and angles `(π/2, π/2, π)`. -/
@[expose, nolint defsWithUnderscore] noncomputable def commensurateStarB : StarGraphConfig 3 :=
  scaledRightStar Real.pi Real.pi_pos

/-- Accessor lemma for `commensurateStarA.edgeLen`. -/
lemma commensurateStarA_edgeLen : commensurateStarA.edgeLen = ![Real.pi, Real.pi, Real.pi] := rfl
/-- Accessor lemma for `commensurateStarB.edgeLen`. -/
lemma commensurateStarB_edgeLen : commensurateStarB.edgeLen = ![Real.pi, Real.pi, Real.pi] := rfl
/-- Accessor lemma for `commensurateStarA.angle`. -/
lemma commensurateStarA_angle :
    commensurateStarA.angle = ![2 * Real.pi / 3, 2 * Real.pi / 3, 2 * Real.pi / 3] := rfl
/-- Accessor lemma for `commensurateStarB.angle`. -/
lemma commensurateStarB_angle :
    commensurateStarB.angle = ![Real.pi / 2, Real.pi / 2, Real.pi] := rfl

/-- Equilateral `3`-edge planar star graph with unit radial lengths `l_0 = l_1 = l_2 = 1` and
angles `(2π/3, 2π/3, 2π/3)`. -/
@[expose, nolint defsWithUnderscore] noncomputable def unitStarA : StarGraphConfig 3 :=
  scaledEquilateralStar 1 zero_lt_one
/-- Right-angled `3`-edge planar star graph with unit radial lengths `l_0 = l_1 = l_2 = 1` and
angles `(π/2, π/2, π)`. -/
@[expose, nolint defsWithUnderscore] noncomputable def unitStarB : StarGraphConfig 3 :=
  scaledRightStar 1 zero_lt_one

/-- Accessor lemma for `unitStarA.edgeLen`. -/
lemma unitStarA_edgeLen : unitStarA.edgeLen = ![1, 1, 1] := rfl
/-- Accessor lemma for `unitStarB.edgeLen`. -/
lemma unitStarB_edgeLen : unitStarB.edgeLen = ![1, 1, 1] := rfl
/-- Accessor lemma for `unitStarA.angle`. -/
lemma unitStarA_angle :
    unitStarA.angle = ![2 * Real.pi / 3, 2 * Real.pi / 3, 2 * Real.pi / 3] := rfl
/-- Accessor lemma for `unitStarB.angle`. -/
lemma unitStarB_angle : unitStarB.angle = ![Real.pi / 2, Real.pi / 2, Real.pi] := rfl

/-- Zero potentials on any star graph configuration. -/
@[expose, nolint defsWithUnderscore] noncomputable def zeroEdgePotentials {m : ℕ}
    (T : StarGraphConfig m) : EdgePotentials T where
  pot _ _ := 0
  memLp_pot j :=
    (MemLp.zero : MemLp (fun _ : ℝ ↦ (0 : ℂ)) 2 (volume.restrict (Ioc 0 (T.edgeLen j))))

private lemma complex_sin_int_mul_pi' (k : ℤ) : Complex.sin ((k : ℂ) * Real.pi) = 0 := by
  rw [← Complex.ofReal_intCast, ← Complex.ofReal_mul, ← Complex.ofReal_sin, Real.sin_int_mul_pi]
  simp

private lemma otherSinProd_eq_zero_of_all_sin_zero (T : StarGraphConfig 3) (z : ℂ)
    (h : ∀ k : Fin 3, Complex.sin (z * T.edgeLen k) = 0) (j : Fin 3) :
    otherSinProd T j z = 0 := by
  rw [otherSinProd_def]; fin_cases j
  · exact Finset.prod_eq_zero (i := (1 : Fin 3)) (by simp) (h 1)
  · exact Finset.prod_eq_zero (i := (0 : Fin 3)) (by simp) (h 0)
  · exact Finset.prod_eq_zero (i := (0 : Fin 3)) (by simp) (h 0)

private lemma charFunc_eq_zero_of_otherSinProd_eq_zero {m : ℕ} (T : StarGraphConfig m)
    (Q : EdgePotentials T) (z : ℂ) (h : ∀ j : Fin m, otherSinProd T j z = 0) :
    charFunc T Q z = 0 := by
  change (∑ j : Fin m, _ * otherSinProd T j z) + (∑ j : Fin m, _ * otherSinProd T j z) +
    (∑ j : Fin m, _ * otherSinProd T j z) = 0; simp [h]

private lemma charFuncAligned_eq_zero_of_otherSinProd_eq_zero {m : ℕ} (T : StarGraphConfig m)
    (Q : EdgePotentials T) (z : ℂ) (h : ∀ j : Fin m, otherSinProd T j z = 0) :
    charFuncAligned T Q z = 0 := by
  change (∑ j : Fin m, _ * otherSinProd T j z) + (∑ j : Fin m, _ * otherSinProd T j z) +
    (∑ j : Fin m, _ * otherSinProd T j z) = 0; simp [h]

/-- **Counterexample to Proposition 3.2 without rational independence / edge-scaled lattice**
(`Top_Star.tex:195-217`): `commensurateStarA` and `commensurateStarB` have identical radial edge
lengths `l_j = π`, identical zero potentials, and identical characteristic functions
`\Phi^1(k) = \Phi^2(k) = 0` for all `k ∈ ℤ`, yet their inter-edge angles differ
(`2π / 3 ≠ π / 2`). -/
theorem counterexample_prop_3_2_integer_lattice :
    commensurateStarA.edgeLen = commensurateStarB.edgeLen ∧
    (∀ (j : Fin 3) (x : ℝ),
      (zeroEdgePotentials commensurateStarA).pot j x =
        (zeroEdgePotentials commensurateStarB).pot j x) ∧
    (∀ k : ℤ,
      charFunc commensurateStarA (zeroEdgePotentials commensurateStarA) k =
        charFunc commensurateStarB (zeroEdgePotentials commensurateStarB) k) ∧
    commensurateStarA.angle 0 ≠ commensurateStarB.angle 0 := by
  refine ⟨by rw [commensurateStarA_edgeLen, commensurateStarB_edgeLen],
    fun _ _ ↦ rfl, fun k ↦ ?_, ?_⟩
  · have hA : ∀ j : Fin 3, otherSinProd commensurateStarA j k = 0 :=
      otherSinProd_eq_zero_of_all_sin_zero commensurateStarA k fun r ↦ by
        fin_cases r <;> simp [commensurateStarA_edgeLen, complex_sin_int_mul_pi']
    have hB : ∀ j : Fin 3, otherSinProd commensurateStarB j k = 0 :=
      otherSinProd_eq_zero_of_all_sin_zero commensurateStarB k fun r ↦ by
        fin_cases r <;> simp [commensurateStarB_edgeLen, complex_sin_int_mul_pi']
    rw [charFunc_eq_zero_of_otherSinProd_eq_zero _ _ _ hA,
      charFunc_eq_zero_of_otherSinProd_eq_zero _ _ _ hB]
  · rw [commensurateStarA_angle, commensurateStarB_angle]
    simp only [Matrix.cons_val_zero]; linarith [Real.pi_pos]

/-- **Counterexample to Proposition 3.2 on the edge-scaled lattice without pairwise rational
independence** (`Top_Star.tex:195-217`): `unitStarA` and `unitStarB` satisfy `l_j / π = 1 / π ∉ ℚ`
for every `j`, equal radial lengths `l_j = 1`, and identical characteristic functions on the entire
edge-scaled spectral lattice `(ℤ \ {0}) π / l_j`, yet their angles differ (`2π / 3 ≠ π / 2`). -/
theorem counterexample_prop_3_2_commensurate_scaled_lattice :
    (∀ j, Irrational (unitStarA.edgeLen j / Real.pi)) ∧
    unitStarA.edgeLen = unitStarB.edgeLen ∧
    (∀ (j : Fin 3) (n : ℤ), n ≠ 0 →
      charFunc unitStarA (zeroEdgePotentials unitStarA)
          ((n : ℂ) * Real.pi / unitStarA.edgeLen j) =
        charFunc unitStarB (zeroEdgePotentials unitStarB)
          ((n : ℂ) * Real.pi / unitStarA.edgeLen j)) ∧
    unitStarA.angle 0 ≠ unitStarB.angle 0 := by
  refine ⟨fun j ↦ ?_, ?_, fun j n _ ↦ ?_, ?_⟩
  · have hlen : unitStarA.edgeLen j = 1 := by
      rw [unitStarA_edgeLen]; fin_cases j <;> rfl
    rw [hlen, one_div]
    exact irrational_pi.inv
  · rw [unitStarA_edgeLen, unitStarB_edgeLen]
  · have hlen : (unitStarA.edgeLen j : ℂ) = 1 := by
      rw [unitStarA_edgeLen]; fin_cases j <;> simp
    rw [hlen, div_one]
    have hA : ∀ i : Fin 3, otherSinProd unitStarA i ((n : ℂ) * Real.pi) = 0 :=
      otherSinProd_eq_zero_of_all_sin_zero unitStarA ((n : ℂ) * Real.pi) fun r ↦ by
        rw [unitStarA_edgeLen]; fin_cases r <;> simp [complex_sin_int_mul_pi']
    have hB : ∀ i : Fin 3, otherSinProd unitStarB i ((n : ℂ) * Real.pi) = 0 :=
      otherSinProd_eq_zero_of_all_sin_zero unitStarB ((n : ℂ) * Real.pi) fun r ↦ by
        rw [unitStarB_edgeLen]; fin_cases r <;> simp [complex_sin_int_mul_pi']
    rw [charFunc_eq_zero_of_otherSinProd_eq_zero _ _ _ hA,
      charFunc_eq_zero_of_otherSinProd_eq_zero _ _ _ hB]
  · rw [unitStarA_angle, unitStarB_angle]
    simp only [Matrix.cons_val_zero]
    linarith [Real.pi_pos]

private lemma charFunc_zeroEdgePotentials_continuous {m : ℕ} (T : StarGraphConfig m) :
    Continuous (fun z : ℂ ↦ charFunc T (zeroEdgePotentials T) z) := by
  have hfn : (fun z : ℂ ↦ charFunc T (zeroEdgePotentials T) z) =
      fun z : ℂ ↦
        (∑ j : Fin m, ((z * Real.pi / T.edgeLen j) * Complex.cos (z * Real.pi)) *
          otherSinProd T j z) +
        (∑ j : Fin m,
          ((z * Real.pi / T.edgeLen j) +
            (z * Real.pi / T.extEdgeLen (prevIdx T.two_le_edges j)) +
            (z * Real.pi / T.extEdgeLen j) * Complex.cos (z * Real.pi)) *
            otherSinProd T j z) := by
    ext z
    simp [charFunc_def, fourierSineCoeff_def, zeroEdgePotentials]
  rw [hfn]
  simp only [otherSinProd_def]
  fun_prop

/-- **Limit-form counterexample to Proposition 3.2 without pairwise rational independence**
(`Top_Star.tex:195-217`): `unitStarA` and `unitStarB` satisfy `l_j / π ∉ ℚ` for every `j`, equal
radial lengths `l_j = 1`, and `charFunc unitStarA (zeroEdgePotentials unitStarA) z -
charFunc unitStarB (zeroEdgePotentials unitStarB) z → 0` in punctured neighborhoods of every
lattice point `z = nπ / l_j` (`n ≠ 0`), yet `unitStarA.angle 0 ≠ unitStarB.angle 0`. -/
theorem counterexample_prop_3_2_commensurate_scaled_lattice_tendsto :
    (∀ j, Irrational (unitStarA.edgeLen j / Real.pi)) ∧
    unitStarA.edgeLen = unitStarB.edgeLen ∧
    (∀ (j : Fin 3) (n : ℤ), n ≠ 0 →
      Filter.Tendsto
        (fun z : ℂ ↦
          charFunc unitStarA (zeroEdgePotentials unitStarA) z -
            charFunc unitStarB (zeroEdgePotentials unitStarB) z)
        (nhdsWithin ((n : ℂ) * Real.pi / unitStarA.edgeLen j)
          {((n : ℂ) * Real.pi / unitStarA.edgeLen j)}ᶜ)
        (nhds 0)) ∧
    unitStarA.angle 0 ≠ unitStarB.angle 0 := by
  obtain ⟨hirr, hlen, hchar, hang⟩ := counterexample_prop_3_2_commensurate_scaled_lattice
  refine ⟨hirr, hlen, fun j n hn ↦ ?_, hang⟩
  have hcont : Continuous
      (fun z : ℂ ↦
        charFunc unitStarA (zeroEdgePotentials unitStarA) z -
          charFunc unitStarB (zeroEdgePotentials unitStarB) z) :=
    (charFunc_zeroEdgePotentials_continuous unitStarA).sub
      (charFunc_zeroEdgePotentials_continuous unitStarB)
  have hval :
      charFunc unitStarA (zeroEdgePotentials unitStarA)
          ((n : ℂ) * Real.pi / unitStarA.edgeLen j) -
        charFunc unitStarB (zeroEdgePotentials unitStarB)
          ((n : ℂ) * Real.pi / unitStarA.edgeLen j) = 0 :=
    sub_eq_zero.mpr (hchar j n hn)
  rw [← hval]
  exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- Nonzero potential `q_0(x) = sin x` on edge `0` and `0` on edges `1, 2` of
`commensurateStarA`. -/
@[expose, nolint defsWithUnderscore] noncomputable def commensurateNonzeroPotentials :
    EdgePotentials commensurateStarA where
  pot j x := if j = 0 then ((Real.sin x : ℝ) : ℂ) else 0
  memLp_pot j := by
    by_cases hj : j = 0
    · subst hj
      have hfin :
          IsFiniteMeasure (volume.restrict (Ioc 0 (commensurateStarA.edgeLen 0))) := ⟨by simp⟩
      refine MemLp.of_bound
        (by fun_prop : Continuous fun x : ℝ ↦ ((Real.sin x : ℝ) : ℂ)).aestronglyMeasurable
        1 (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [↓reduceIte, Complex.norm_real, Real.norm_eq_abs]
      exact Real.abs_sin_le_one x
    · simp only [hj, ↓reduceIte]
      exact (MemLp.zero :
        MemLp (fun _ : ℝ ↦ (0 : ℂ)) 2 (volume.restrict (Ioc 0 (commensurateStarA.edgeLen j))))

/-- **Counterexample to Theorem 3.4 on `ℤ \ {±1}` with commensurate lengths**
(`Top_Star.tex:252-255`): `zeroEdgePotentials commensurateStarA` and
`commensurateNonzeroPotentials` have identical characteristic functions
`\Phi^1(k) = \Phi^2(k) = 0` for every `k ∈ ℤ` with `k ≠ 1 ∧ k ≠ -1` (avoiding the active
`n = 0` pole `(k : ℂ) ^ 2 = (1 : ℂ) ^ 2`), yet their potentials on edge `0` differ everywhere on
`(0, π)`. -/
theorem counterexample_thm_3_3_integer_lattice :
    (∀ k : ℤ, k ≠ 1 ∧ k ≠ -1 →
      charFuncAligned commensurateStarA (zeroEdgePotentials commensurateStarA) k =
        charFuncAligned commensurateStarA commensurateNonzeroPotentials k) ∧
    ∀ x ∈ Ioo (0 : ℝ) Real.pi,
      (zeroEdgePotentials commensurateStarA).pot 0 x ≠
        commensurateNonzeroPotentials.pot 0 x := by
  refine ⟨fun k _ ↦ ?_, fun x hx ↦ ?_⟩
  · have hA : ∀ j : Fin 3, otherSinProd commensurateStarA j k = 0 :=
      otherSinProd_eq_zero_of_all_sin_zero commensurateStarA k fun r ↦ by
        fin_cases r <;> simp [commensurateStarA_edgeLen, complex_sin_int_mul_pi']
    rw [charFuncAligned_eq_zero_of_otherSinProd_eq_zero _ _ _ hA,
      charFuncAligned_eq_zero_of_otherSinProd_eq_zero _ _ _ hA]
  · simp only [zeroEdgePotentials, commensurateNonzeroPotentials, ↓reduceIte, ne_eq]
    rw [eq_comm, Complex.ofReal_eq_zero]
    exact (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne'

/-- Nonzero potential `q_0(x) = sin(π(1 - x))` on edge `0` and `0` on edges `1, 2` of
`unitStarA`. -/
@[expose, nolint defsWithUnderscore] noncomputable def unitNonzeroPotentials :
    EdgePotentials unitStarA where
  pot j x := if j = 0 then ((Real.sin (Real.pi * (1 - x)) : ℝ) : ℂ) else 0
  memLp_pot j := by
    by_cases hj : j = 0
    · subst hj
      have hfin : IsFiniteMeasure (volume.restrict (Ioc 0 (unitStarA.edgeLen 0))) := ⟨by simp⟩
      refine MemLp.of_bound
        (by fun_prop :
          Continuous fun x : ℝ ↦ ((Real.sin (Real.pi * (1 - x)) : ℝ) : ℂ)).aestronglyMeasurable
        1 (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [↓reduceIte, Complex.norm_real, Real.norm_eq_abs]
      exact Real.abs_sin_le_one (Real.pi * (1 - x))
    · simp only [hj, ↓reduceIte]
      exact (MemLp.zero :
        MemLp (fun _ : ℝ ↦ (0 : ℂ)) 2 (volume.restrict (Ioc 0 (unitStarA.edgeLen j))))

/-- **Counterexample to Theorem 3.4 on the edge-scaled lattice without pairwise rational
independence** (`Top_Star.tex:252-271`): on `unitStarA`, `l_j / π = 1 / π ∉ ℚ` for every `j` yet
`l_i / l_j = 1 ∈ ℚ`, and `zeroEdgePotentials unitStarA` and `unitNonzeroPotentials` have
identical `charFuncAligned` at every edge-scaled lattice point `z = nπ / l_j` (`n : ℤ` with
`n ≠ 1 ∧ n ≠ -1`, avoiding the active `n = 0` pole `((n : ℂ) * Real.pi) ^ 2 = Real.pi ^ 2`) while
differing everywhere on `(0, 1)`. -/
theorem counterexample_thm_3_3_commensurate_scaled_lattice :
    (∀ j, Irrational (unitStarA.edgeLen j / Real.pi)) ∧
    (∀ (j : Fin 3) (n : ℤ), n ≠ 1 ∧ n ≠ -1 →
      charFuncAligned unitStarA (zeroEdgePotentials unitStarA)
          ((n : ℂ) * Real.pi / unitStarA.edgeLen j) =
        charFuncAligned unitStarA unitNonzeroPotentials
          ((n : ℂ) * Real.pi / unitStarA.edgeLen j)) ∧
    ∀ x ∈ Ioo (0 : ℝ) 1,
      (zeroEdgePotentials unitStarA).pot 0 x ≠ unitNonzeroPotentials.pot 0 x := by
  refine ⟨fun j ↦ ?_, fun j n _ ↦ ?_, fun x hx ↦ ?_⟩
  · have hlen : unitStarA.edgeLen j = 1 := by
      rw [unitStarA_edgeLen]; fin_cases j <;> rfl
    rw [hlen, one_div]
    exact irrational_pi.inv
  · have hlen : (unitStarA.edgeLen j : ℂ) = 1 := by
      rw [unitStarA_edgeLen]; fin_cases j <;> simp
    rw [hlen, div_one]
    have hA : ∀ i : Fin 3, otherSinProd unitStarA i ((n : ℂ) * Real.pi) = 0 :=
      otherSinProd_eq_zero_of_all_sin_zero unitStarA ((n : ℂ) * Real.pi) fun r ↦ by
        rw [unitStarA_edgeLen]; fin_cases r <;> simp [complex_sin_int_mul_pi']
    rw [charFuncAligned_eq_zero_of_otherSinProd_eq_zero _ _ _ hA,
      charFuncAligned_eq_zero_of_otherSinProd_eq_zero _ _ _ hA]
  · simp only [zeroEdgePotentials, unitNonzeroPotentials, ↓reduceIte, ne_eq]
    rw [eq_comm, Complex.ofReal_eq_zero]
    have harg_pos : 0 < Real.pi * (1 - x) := mul_pos Real.pi_pos (sub_pos.mpr hx.2)
    have harg_lt : Real.pi * (1 - x) < Real.pi :=
      mul_lt_of_lt_one_right Real.pi_pos (sub_lt_self 1 hx.1)
    exact (Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt).ne'

/-! ### 2. Counterexamples for Theorem 3.4 Real-Part Non-Uniqueness (Formalization Note 2) -/

/-- Resonant real potential `q_0(x) = (\pi / l_0) \sin((\pi / l_0)(l_0 - x))` on edge `0` and `0`
on edges `j ≠ 0`. -/
@[expose, nolint defsWithUnderscore] noncomputable def resonantRealPotential {m : ℕ}
    (T : StarGraphConfig m) (hm : 0 < m) : EdgePotentials T where
  pot j x :=
    if j = ⟨0, hm⟩ then
      (((Real.pi / T.edgeLen ⟨0, hm⟩) *
        Real.sin ((Real.pi / T.edgeLen ⟨0, hm⟩) * (T.edgeLen ⟨0, hm⟩ - x)) : ℝ) : ℂ)
    else 0
  memLp_pot j := by
    by_cases hj : j = ⟨0, hm⟩
    · subst hj
      have hfin : IsFiniteMeasure (volume.restrict (Ioc 0 (T.edgeLen ⟨0, hm⟩))) := ⟨by simp⟩
      refine MemLp.of_bound
        (by fun_prop : Continuous fun x : ℝ ↦
          (((Real.pi / T.edgeLen ⟨0, hm⟩) *
            Real.sin ((Real.pi / T.edgeLen ⟨0, hm⟩) * (T.edgeLen ⟨0, hm⟩ - x)) : ℝ) :
            ℂ)).aestronglyMeasurable
        |Real.pi / T.edgeLen ⟨0, hm⟩| (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [↓reduceIte, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
    · simp only [hj, ↓reduceIte]
      exact (MemLp.zero :
        MemLp (fun _ : ℝ ↦ (0 : ℂ)) 2 (volume.restrict (Ioc 0 (T.edgeLen j))))

private lemma integral_sin_mode_mul_sin_mode {L : ℝ} (hL : 0 < L) (n : ℕ) :
    ∫ x in (0 : ℝ)..L,
      Real.sin ((Real.pi / L) * (L - x)) *
        Real.sin ((((n + 1 : ℕ) : ℝ) * Real.pi / L) * (L - x)) =
      if n = 0 then L / 2 else 0 := by
  have hsub := integral_comp_sub_left
    (fun t : ℝ ↦ Real.sin ((Real.pi / L) * t) *
      Real.sin ((((n + 1 : ℕ) : ℝ) * Real.pi / L) * t)) L (a := 0) (b := L)
  rw [sub_self, sub_zero] at hsub
  rw [hsub]
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [↓reduceIte, zero_add, Nat.cast_one, one_mul]
    let c : ℝ := Real.pi / L
    have hc : 2 * c ≠ 0 := by positivity
    have htrig : ∀ t : ℝ,
        Real.sin (c * t) * Real.sin (c * t) = (1 - Real.cos (2 * c * t)) / 2 := fun t ↦ by
      rw [show 2 * c * t = 2 * (c * t) by ring, Real.cos_two_mul', Real.cos_sq']; ring
    have hint_eq : ∫ t in (0 : ℝ)..L, Real.sin (c * t) * Real.sin (c * t) =
        ∫ t in (0 : ℝ)..L, (1 - Real.cos (2 * c * t)) / 2 :=
      intervalIntegral.integral_congr fun t _ ↦ htrig t
    rw [hint_eq, intervalIntegral.integral_div,
      intervalIntegral.integral_sub intervalIntegrable_const
        ((by fun_prop : Continuous fun t : ℝ ↦ Real.cos (2 * c * t)).intervalIntegrable 0 L),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
    have hcomp := integral_comp_mul_left Real.cos hc (a := 0) (b := L)
    have hsin2pi : Real.sin (2 * Real.pi) = 0 := by simp
    rw [mul_zero, integral_cos, show 2 * c * L = 2 * Real.pi by dsimp only [c]; field_simp [hL.ne'],
      hsin2pi, Real.sin_zero, sub_self, smul_zero] at hcomp
    rw [hcomp, sub_zero]
  · simp only [hn, ↓reduceIte]
    let a : ℝ := Real.pi / L
    let b : ℝ := ((n + 1 : ℕ) : ℝ) * Real.pi / L
    have hab1 : a - b ≠ 0 := by
      dsimp only [a, b]
      have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 1 := by exact_mod_cast Nat.succ_ne_succ_iff.mpr hn
      intro h0
      have hmul : (1 - ((n + 1 : ℕ) : ℝ)) * Real.pi = 0 := by
        have := congrArg (fun x ↦ x * L) h0
        field_simp [hL.ne'] at this; linarith
      rcases mul_eq_zero.mp hmul with h1 | h2
      · exact hn1 (by linarith)
      · exact Real.pi_pos.ne' h2
    have hab2 : a + b ≠ 0 := by dsimp only [a, b]; positivity
    have htrig : ∀ t : ℝ,
        Real.sin (a * t) * Real.sin (b * t) =
          (Real.cos ((a - b) * t) - Real.cos ((a + b) * t)) / 2 := fun t ↦ by
      rw [show (a - b) * t = a * t - b * t by ring, show (a + b) * t = a * t + b * t by ring,
        Real.cos_sub, Real.cos_add]; ring
    have hint_eq : ∫ t in (0 : ℝ)..L, Real.sin (a * t) * Real.sin (b * t) =
        ∫ t in (0 : ℝ)..L, (Real.cos ((a - b) * t) - Real.cos ((a + b) * t)) / 2 :=
      intervalIntegral.integral_congr fun t _ ↦ htrig t
    rw [hint_eq, intervalIntegral.integral_div, intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.cos ((a - b) * t)).intervalIntegrable 0 L)
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.cos ((a + b) * t)).intervalIntegrable 0 L)]
    have hc1 := integral_comp_mul_left Real.cos hab1 (a := 0) (b := L)
    have hc2 := integral_comp_mul_left Real.cos hab2 (a := 0) (b := L)
    have harg_a : a * L = Real.pi := by dsimp only [a]; field_simp [hL.ne']
    have harg_b : b * L = ((n + 1 : ℕ) : ℝ) * Real.pi := by dsimp only [b]; field_simp [hL.ne']
    have hsubL : (a - b) * L = ((-n : ℤ) : ℝ) * Real.pi := by
      rw [show (a - b) * L = a * L - b * L by ring, harg_a, harg_b]; push_cast; ring
    have haddL : (a + b) * L = ((n + 2 : ℕ) : ℝ) * Real.pi := by
      rw [show (a + b) * L = a * L + b * L by ring, harg_a, harg_b]; push_cast; ring
    rw [mul_zero, integral_cos, hsubL, Real.sin_int_mul_pi, Real.sin_zero, sub_self,
      smul_zero] at hc1
    rw [mul_zero, integral_cos, haddL, Real.sin_nat_mul_pi, Real.sin_zero, sub_self,
      smul_zero] at hc2
    rw [hc1, hc2, sub_self, zero_div]

private lemma resonantRealPotential_fourierSineCoeff {m : ℕ} (T : StarGraphConfig m) (hm : 0 < m)
    (n : ℕ) :
    fourierSineCoeff (T.edgeLen ⟨0, hm⟩) ((resonantRealPotential T hm).pot ⟨0, hm⟩) (n + 1) =
      if n = 0 then ((Real.pi / T.edgeLen ⟨0, hm⟩ : ℝ) : ℂ) else 0 := by
  let L : ℝ := T.edgeLen ⟨0, hm⟩
  have hL : 0 < L := T.edgeLen_pos ⟨0, hm⟩
  simp only [fourierSineCoeff_def, resonantRealPotential, ↓reduceIte]
  change (2 / (L : ℂ)) * ∫ x in (0 : ℝ)..L,
      (((Real.pi / L) * Real.sin ((Real.pi / L) * (L - x)) : ℝ) : ℂ) *
        Complex.sin ((((n + 1 : ℕ) : ℂ) * Real.pi / L) * (L - x)) =
    if n = 0 then ((Real.pi / L : ℝ) : ℂ) else 0
  have hcast : ∀ x : ℝ,
      (((Real.pi / L) * Real.sin ((Real.pi / L) * (L - x)) : ℝ) : ℂ) *
        Complex.sin ((((n + 1 : ℕ) : ℂ) * Real.pi / L) * (L - x)) =
      (((Real.pi / L) *
        (Real.sin ((Real.pi / L) * (L - x)) *
          Real.sin ((((n + 1 : ℕ) : ℝ) * Real.pi / L) * (L - x))) : ℝ) : ℂ) := fun x ↦ by
    push_cast; ring
  simp_rw [hcast, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
    integral_sin_mode_mul_sin_mode hL n]
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [↓reduceIte, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
    have hL' : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
    field_simp [hL']
  · simp [hn]

private lemma resonantRealPotential_not_ae_eq_zero {m : ℕ} (T : StarGraphConfig m) (hm : 0 < m) :
    ¬ ((zeroEdgePotentials T).pot ⟨0, hm⟩ =ᵐ[volume.restrict (Ioc 0 (T.edgeLen ⟨0, hm⟩))]
        (resonantRealPotential T hm).pot ⟨0, hm⟩) := by
  intro hae
  let L : ℝ := T.edgeLen ⟨0, hm⟩
  have hL : 0 < L := T.edgeLen_pos ⟨0, hm⟩
  have hae_oo : (zeroEdgePotentials T).pot ⟨0, hm⟩ =ᵐ[volume.restrict (Ioo 0 L)]
      (resonantRealPotential T hm).pot ⟨0, hm⟩ :=
    ae_mono (Measure.restrict_mono Ioo_subset_Ioc_self le_rfl) hae
  have hpos_meas : (0 : ENNReal) < volume (Ioo 0 L) := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hL)
  have : Filter.NeBot (MeasureTheory.ae (volume.restrict (Ioo 0 L))) :=
    ae_neBot.mpr (by rw [ne_eq, Measure.restrict_eq_zero]; exact hpos_meas.ne')
  obtain ⟨x, hx_eq, hx_mem⟩ := (hae_oo.and (ae_restrict_mem measurableSet_Ioo)).exists
  change (0 : ℂ) = (((Real.pi / L) * Real.sin ((Real.pi / L) * (L - x)) : ℝ) : ℂ) at hx_eq
  have hx_real : (Real.pi / L) * Real.sin ((Real.pi / L) * (L - x)) = 0 :=
    Complex.ofReal_eq_zero.mp hx_eq.symm
  have hsin0 : Real.sin ((Real.pi / L) * (L - x)) = 0 :=
    (mul_eq_zero.mp hx_real).resolve_left (by positivity)
  have harg_pos : 0 < (Real.pi / L) * (L - x) :=
    mul_pos (by positivity) (sub_pos.mpr hx_mem.2)
  have harg_lt : (Real.pi / L) * (L - x) < Real.pi := by
    calc (Real.pi / L) * (L - x) < (Real.pi / L) * L :=
          mul_lt_mul_of_pos_left (sub_lt_self L hx_mem.1) (by positivity)
      _ = Real.pi := div_mul_cancel₀ Real.pi hL.ne'
  exact (Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt).ne' hsin0

/-- **Counterexample to Theorem 3.4 without non-resonance / `L²`-smallness**
(`Top_Star.tex:252-310`): `zeroEdgePotentials T` and `resonantRealPotential T hm` satisfy the
quadratic Fourier-coefficient residue relation Eq. (3.14) for every mode `n : ℕ`, yet they are
not almost everywhere equal on `(0, l_0]`. -/
theorem counterexample_thm_3_3_large_real_potential {m : ℕ} (T : StarGraphConfig m) (hm : 0 < m) :
    (∀ n : ℕ,
      conj (fourierSineCoeff (T.edgeLen ⟨0, hm⟩) ((zeroEdgePotentials T).pot ⟨0, hm⟩) (n + 1) -
            fourierSineCoeff (T.edgeLen ⟨0, hm⟩)
              ((resonantRealPotential T hm).pot ⟨0, hm⟩) (n + 1)) +
        (-1 : ℂ) ^ (n + 1) * ((T.edgeLen ⟨0, hm⟩ : ℂ) / (((n + 1 : ℕ) : ℂ) * Real.pi)) *
          ((‖fourierSineCoeff (T.edgeLen ⟨0, hm⟩)
              ((zeroEdgePotentials T).pot ⟨0, hm⟩) (n + 1)‖ ^ 2 : ℝ) -
           (‖fourierSineCoeff (T.edgeLen ⟨0, hm⟩)
              ((resonantRealPotential T hm).pot ⟨0, hm⟩) (n + 1)‖ ^ 2 : ℝ)) +
        (1 + (-1 : ℂ) ^ (n + 1)) *
          (fourierSineCoeff (T.edgeLen ⟨0, hm⟩) ((zeroEdgePotentials T).pot ⟨0, hm⟩) (n + 1) -
           fourierSineCoeff (T.edgeLen ⟨0, hm⟩)
             ((resonantRealPotential T hm).pot ⟨0, hm⟩) (n + 1)) = 0) ∧
    ¬ ((zeroEdgePotentials T).pot ⟨0, hm⟩ =ᵐ[volume.restrict (Ioc 0 (T.edgeLen ⟨0, hm⟩))]
        (resonantRealPotential T hm).pot ⟨0, hm⟩) := by
  let L : ℝ := T.edgeLen ⟨0, hm⟩
  have hL : 0 < L := T.edgeLen_pos ⟨0, hm⟩
  have hL' : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hpi' : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hzero_coeff : ∀ k : ℕ,
      fourierSineCoeff L ((zeroEdgePotentials T).pot ⟨0, hm⟩) (k + 1) = 0 := fun k ↦ by
    simp [fourierSineCoeff_def, zeroEdgePotentials]
  refine ⟨fun n ↦ ?_, resonantRealPotential_not_ae_eq_zero T hm⟩
  rw [hzero_coeff n, resonantRealPotential_fourierSineCoeff T hm n]
  rcases eq_or_ne n 0 with rfl | hn
  · have hnorm : ‖((Real.pi : ℂ) / (L : ℂ))‖ ^ 2 = (Real.pi / L) ^ 2 := by
      rw [← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp only [↓reduceIte, zero_sub, map_neg, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_add, Nat.cast_one, one_mul, pow_one, Complex.ofReal_div]
    change -(starRingEnd ℂ) (↑Real.pi / ↑L) +
        -1 * (↑L / ↑Real.pi) * ((0 : ℂ) - ↑(‖(↑Real.pi / ↑L : ℂ)‖ ^ 2)) +
      (1 + -1) * -(↑Real.pi / ↑L) = 0
    rw [hnorm]
    simp only [map_div₀, Complex.conj_ofReal, Complex.ofReal_div, Complex.ofReal_pow]
    field_simp [hL', hpi']; ring
  · simp [hn]

private lemma resonantRealPotential_mode_zero_val {m : ℕ} (T : StarGraphConfig m) (hm : 0 < m)
    (n : ℕ) (hn : n ≠ 0) :
    fourierSineCoeff (T.edgeLen ⟨0, hm⟩) ((resonantRealPotential T hm).pot ⟨0, hm⟩) (n + 1) =
      0 := by
  rw [resonantRealPotential_fourierSineCoeff T hm n, ite_eq_right_iff.mpr fun h ↦ absurd h hn]

/-- **Off-pole characteristic-function non-uniqueness in Theorem 3.4 without non-resonance /
`L²`-smallness** (`Top_Star.tex:252-310`): for any star graph `T` (`0 < m`),
`zeroEdgePotentials T` and `resonantRealPotential T hm` have identically equal `charFuncAligned`
at every off-pole `z : ℂ` yet disagree almost everywhere on `(0, l_0]`. -/
theorem counterexample_thm_3_3_charFuncAligned_off_poles {m : ℕ} (T : StarGraphConfig m)
    (hm : 0 < m) :
    (∀ z : ℂ,
      (∀ (i : Fin m) (k : ℕ), z ^ 2 ≠ (((k + 1 : ℕ) : ℂ) * Real.pi / T.edgeLen i) ^ 2) →
      charFuncAligned T (zeroEdgePotentials T) z =
        charFuncAligned T (resonantRealPotential T hm) z) ∧
    ¬ ((zeroEdgePotentials T).pot ⟨0, hm⟩ =ᵐ[volume.restrict (Ioc 0 (T.edgeLen ⟨0, hm⟩))]
        (resonantRealPotential T hm).pot ⟨0, hm⟩) := by
  refine ⟨fun z hz ↦ ?_, resonantRealPotential_not_ae_eq_zero T hm⟩
  let j₀ : Fin m := ⟨0, hm⟩
  let L : ℝ := T.edgeLen j₀
  have hL : 0 < L := T.edgeLen_pos j₀
  let α : ℂ := ((Real.pi / L : ℝ) : ℂ)
  have hα1 : (Real.pi : ℂ) / (T.edgeLen j₀ : ℂ) = α := by simp only [α, L, j₀, Complex.ofReal_div]
  have hα2 : ((Real.pi / T.edgeLen ⟨0, hm⟩ : ℝ) : ℂ) = α := rfl
  have hcz : ∀ (j : Fin m) (n : ℕ),
      fourierSineCoeff (T.edgeLen j) ((zeroEdgePotentials T).pot j) (n + 1) = 0 := fun j n ↦ by
    simp [fourierSineCoeff_def, zeroEdgePotentials]
  have hcne : ∀ (j : Fin m) (n : ℕ), j ≠ j₀ →
      fourierSineCoeff (T.edgeLen j) ((resonantRealPotential T hm).pot j) (n + 1) = 0 :=
    fun j n hj ↦ by
      have hj' : j ≠ ⟨0, hm⟩ := hj; simp [fourierSineCoeff_def, resonantRealPotential, hj']
  have hiz : ∀ j : Fin m,
      (∫ x in (0 : ℝ)..T.edgeLen j,
        Complex.sin (z * ((T.edgeLen j : ℂ) - (x : ℂ))) *
          conj ((zeroEdgePotentials T).pot j x)) = 0 := fun j ↦ by simp [zeroEdgePotentials]
  have hine : ∀ j : Fin m, j ≠ j₀ →
      (∫ x in (0 : ℝ)..T.edgeLen j,
        Complex.sin (z * ((T.edgeLen j : ℂ) - (x : ℂ))) *
          conj ((resonantRealPotential T hm).pot j x)) = 0 := fun j hj ↦ by
    have hj' : j ≠ ⟨0, hm⟩ := hj; simp [resonantRealPotential, hj']
  have hij0 :
      (∫ x in (0 : ℝ)..T.edgeLen j₀,
        Complex.sin (z * ((T.edgeLen j₀ : ℂ) - (x : ℂ))) *
          conj ((resonantRealPotential T hm).pot j₀ x)) =
      Complex.sin (z * T.edgeLen j₀) * (-α ^ 2 / (z ^ 2 - α ^ 2)) := by
    have hconj : ∀ x : ℝ,
        Complex.sin (z * ((T.edgeLen j₀ : ℂ) - (x : ℂ))) *
            conj ((resonantRealPotential T hm).pot j₀ x) =
          (resonantRealPotential T hm).pot j₀ x *
            Complex.sin (z * ((T.edgeLen j₀ : ℂ) - (x : ℂ))) := fun x ↦ by
      simp only [resonantRealPotential, j₀, ↓reduceIte, Complex.conj_ofReal]; ring
    rw [intervalIntegral.integral_congr fun x _ ↦ hconj x,
      integral_mul_sin_sub_eq_tsum hL ((resonantRealPotential T hm).memLp_pot j₀) z (hz j₀)]
    congr 1; rw [tsum_eq_single 0]
    · rw [resonantRealPotential_fourierSineCoeff T hm 0]
      simp only [↓reduceIte, zero_add, Nat.cast_one, one_mul, pow_one]
      have hα0 : (Real.pi : ℂ) / (L : ℂ) = α := by simp only [α, Complex.ofReal_div]
      rw [hα0, hα2]; ring
    · intro n hn; rw [resonantRealPotential_mode_zero_val T hm n hn, mul_zero, zero_div]
  have ht1 : (∑' n : ℕ, (fourierSineCoeff (T.edgeLen j₀)
        ((resonantRealPotential T hm).pot j₀) (n + 1) * conj (fourierSineCoeff (T.edgeLen j₀)
        ((resonantRealPotential T hm).pot j₀) (n + 1))) /
      (z ^ 2 - (((n + 1 : ℕ) : ℂ) * Real.pi / T.edgeLen j₀) ^ 2)) = α ^ 2 / (z ^ 2 - α ^ 2) := by
    rw [tsum_eq_single 0]
    · rw [resonantRealPotential_fourierSineCoeff T hm 0]
      simp only [↓reduceIte, zero_add, Nat.cast_one, one_mul]
      rw [hα1, hα2, Complex.conj_ofReal]; ring
    · intro n hn; rw [resonantRealPotential_mode_zero_val T hm n hn, zero_mul, zero_div]
  have ht2 : (∑' n : ℕ, ((-1 : ℂ) ^ (n + 1) * ((n + 1 : ℕ) : ℂ) * Real.pi / T.edgeLen j₀) *
      fourierSineCoeff (T.edgeLen j₀) ((resonantRealPotential T hm).pot j₀) (n + 1) /
      (z ^ 2 - (((n + 1 : ℕ) : ℂ) * Real.pi / T.edgeLen j₀) ^ 2)) = -(α ^ 2 / (z ^ 2 - α ^ 2)) := by
    rw [tsum_eq_single 0]
    · rw [resonantRealPotential_fourierSineCoeff T hm 0]
      simp only [↓reduceIte, zero_add, Nat.cast_one, one_mul, pow_one, neg_one_mul]
      rw [neg_div, hα1, hα2]; ring
    · intro n hn; rw [resonantRealPotential_mode_zero_val T hm n hn, mul_zero, zero_div]
  have ht3 : (∑' n : ℕ, (((n + 1 : ℕ) : ℂ) * Real.pi / T.edgeLen j₀) *
      fourierSineCoeff (T.edgeLen j₀) ((resonantRealPotential T hm).pot j₀) (n + 1) /
      (z ^ 2 - (((n + 1 : ℕ) : ℂ) * Real.pi / T.edgeLen j₀) ^ 2)) = α ^ 2 / (z ^ 2 - α ^ 2) := by
    rw [tsum_eq_single 0]
    · rw [resonantRealPotential_fourierSineCoeff T hm 0]
      simp only [↓reduceIte, zero_add, Nat.cast_one, one_mul]; rw [hα1, hα2]; ring
    · intro n hn; rw [resonantRealPotential_mode_zero_val T hm n hn, mul_zero, zero_div]
  have hS0 : charFuncAligned T (zeroEdgePotentials T) z =
      (∑ j : Fin m, ((z * Real.pi / T.edgeLen j) * Complex.cos (z * Real.pi)) *
        otherSinProd T j z) +
      (∑ j : Fin m, ((z * Real.pi / T.edgeLen j) +
          (z * Real.pi / T.extEdgeLen (prevIdx T.two_le_edges j)) +
          (z * Real.pi / T.extEdgeLen j) * Complex.cos (z * Real.pi)) * otherSinProd T j z) := by
    simp [charFuncAligned_def, hcz, hiz]
  have hS1 : (∑ j : Fin m, ((∫ x in (0 : ℝ)..T.edgeLen j,
        Complex.sin (z * ((T.edgeLen j : ℂ) - (x : ℂ))) *
          conj ((resonantRealPotential T hm).pot j x)) + Complex.sin (z * T.edgeLen j) *
        ∑' n : ℕ, let n1 : ℂ := ((n + 1 : ℕ) : ℂ)
          let qjn := fourierSineCoeff (T.edgeLen j) ((resonantRealPotential T hm).pot j) (n + 1)
          (qjn * conj qjn) / (z ^ 2 - (n1 * Real.pi / T.edgeLen j) ^ 2)) *
      otherSinProd T j z) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : j = j₀
    · rw [hj, hij0]; dsimp only; rw [ht1]; ring
    · rw [hine j hj]; simp [hcne j _ hj]
  have hS2 : (∑ j : Fin m, ((z * Real.pi / T.edgeLen j) * Complex.cos (z * Real.pi) +
        Complex.sin (z * T.edgeLen j) * ∑' n : ℕ, let n1 : ℂ := ((n + 1 : ℕ) : ℂ)
          let qjn := fourierSineCoeff (T.edgeLen j) ((resonantRealPotential T hm).pot j) (n + 1)
          ((-1 : ℂ) ^ (n + 1) * n1 * Real.pi / T.edgeLen j) * qjn /
            (z ^ 2 - (n1 * Real.pi / T.edgeLen j) ^ 2)) * otherSinProd T j z) =
      (∑ j : Fin m, ((z * Real.pi / T.edgeLen j) * Complex.cos (z * Real.pi)) *
        otherSinProd T j z) -
        Complex.sin (z * T.edgeLen j₀) * (α ^ 2 / (z ^ 2 - α ^ 2)) * otherSinProd T j₀ z := by
    simp_rw [add_mul, Finset.sum_add_distrib]
    rw [sub_eq_add_neg, add_left_cancel_iff, Finset.sum_eq_single j₀]
    · rw [ht2]; ring
    · intro j _ hj; simp [hcne j _ hj]
    · simp
  have hS3 : (∑ j : Fin m, ((z * Real.pi / T.edgeLen j) +
        (z * Real.pi / T.extEdgeLen (prevIdx T.two_le_edges j)) +
        (z * Real.pi / T.extEdgeLen j) * Complex.cos (z * Real.pi) +
        Complex.sin (z * T.edgeLen j) * ∑' n : ℕ, let n1 : ℂ := ((n + 1 : ℕ) : ℂ)
          let qjn := fourierSineCoeff (T.edgeLen j) ((resonantRealPotential T hm).pot j) (n + 1)
          (n1 * Real.pi / T.edgeLen j) * qjn / (z ^ 2 - (n1 * Real.pi / T.edgeLen j) ^ 2)) *
        otherSinProd T j z) =
      (∑ j : Fin m, ((z * Real.pi / T.edgeLen j) +
          (z * Real.pi / T.extEdgeLen (prevIdx T.two_le_edges j)) +
          (z * Real.pi / T.extEdgeLen j) * Complex.cos (z * Real.pi)) * otherSinProd T j z) +
        Complex.sin (z * T.edgeLen j₀) * (α ^ 2 / (z ^ 2 - α ^ 2)) * otherSinProd T j₀ z := by
    simp_rw [add_mul, Finset.sum_add_distrib]
    rw [add_left_cancel_iff, Finset.sum_eq_single j₀]
    · rw [ht3]
    · intro j _ hj; simp [hcne j _ hj]
    · simp
  rw [hS0, charFuncAligned_def]; dsimp only; rw [hS1, hS2, hS3]; ring

/-- **Full intended-domain counterexample to Theorem 3.4 without non-resonance / `L²`-smallness**
(`Top_Star.tex:252-310`): on `sampleStarGraph` (which satisfies `PairwiseIncommensurable` and
`∀ j, Irrational (l_j / π)`), `zeroEdgePotentials sampleStarGraph` and
`resonantRealPotential sampleStarGraph (by norm_num)` have identical `charFuncAligned` everywhere
off the Dirichlet poles in `ℂ`, yet differ almost everywhere on edge `0`. -/
theorem counterexample_thm_3_3_sampleStarGraph_off_poles :
    PairwiseIncommensurable sampleStarGraph.edgeLen ∧
    (∀ j : Fin 3, Irrational (sampleStarGraph.edgeLen j / Real.pi)) ∧
    (∀ z : ℂ,
      (∀ (i : Fin 3) (k : ℕ),
        z ^ 2 ≠ (((k + 1 : ℕ) : ℂ) * Real.pi / sampleStarGraph.edgeLen i) ^ 2) →
      charFuncAligned sampleStarGraph (zeroEdgePotentials sampleStarGraph) z =
        charFuncAligned sampleStarGraph (resonantRealPotential sampleStarGraph (by norm_num)) z) ∧
    ¬ ((zeroEdgePotentials sampleStarGraph).pot 0 =ᵐ[volume.restrict
        (Ioc 0 (sampleStarGraph.edgeLen 0))]
      (resonantRealPotential sampleStarGraph (by norm_num)).pot 0) :=
  ⟨sampleStarGraph_pairwiseIncommensurable, sampleStarGraph_irrational_div_pi,
    (counterexample_thm_3_3_charFuncAligned_off_poles sampleStarGraph (by norm_num)).1,
    (counterexample_thm_3_3_charFuncAligned_off_poles sampleStarGraph (by norm_num)).2⟩

/-! ### 3. Counterexamples for Section 2, Lemma 3.1, and Lemma 3.3 (Formalization Note 3) -/

/-- Two-mode potential `q_0(x) = \sin(2\pi(1 - x))` on edge `0` and `0` on edges `1, 2` of
`sampleStarGraph`. -/
@[expose, nolint defsWithUnderscore] noncomputable def twoModePotentials :
    EdgePotentials sampleStarGraph where
  pot j x := if j = 0 then ((Real.sin (2 * Real.pi * (1 - x)) : ℝ) : ℂ) else 0
  memLp_pot j := by
    by_cases hj : j = 0
    · subst hj
      have hfin :
          IsFiniteMeasure (volume.restrict (Ioc 0 (sampleStarGraph.edgeLen 0))) := ⟨by simp⟩
      refine MemLp.of_bound
        (by fun_prop : Continuous fun x : ℝ ↦
          ((Real.sin (2 * Real.pi * (1 - x)) : ℝ) : ℂ)).aestronglyMeasurable
        1 (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [↓reduceIte, Complex.norm_real, Real.norm_eq_abs]
      exact Real.abs_sin_le_one (2 * Real.pi * (1 - x))
    · simp only [hj, ↓reduceIte]
      exact (MemLp.zero :
        MemLp (fun _ : ℝ ↦ (0 : ℂ)) 2 (volume.restrict (Ioc 0 (sampleStarGraph.edgeLen j))))

/-- Exact Fourier-sine coefficients of `twoModePotentials` on edge `0` of `sampleStarGraph`:
`q_{0, n+1} = 1` for `n = 1` and `0` otherwise. -/
theorem twoModePotentials_fourierSineCoeff (n : ℕ) :
    fourierSineCoeff (sampleStarGraph.edgeLen 0) (twoModePotentials.pot 0) (n + 1) =
      if n = 1 then 1 else 0 := by
  rw [sampleStarGraph_edgeLen_0, fourierSineCoeff_def]
  simp only [twoModePotentials, ↓reduceIte]
  have hcast : ∀ x : ℝ,
      ((Real.sin (2 * Real.pi * (1 - x)) : ℝ) : ℂ) *
        Complex.sin ((((n + 1 : ℕ) : ℂ) * Real.pi / (1 : ℝ)) * ((1 : ℝ) - x)) =
      ((Real.sin (2 * Real.pi * (1 - x)) *
        Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * (1 - x)) : ℝ) : ℂ) := fun x ↦ by
    push_cast; simp only [div_one]
  simp_rw [hcast, intervalIntegral.integral_ofReal]
  have hsub := integral_comp_sub_left
    (fun t : ℝ ↦ Real.sin (2 * Real.pi * t) *
      Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * t)) (1 : ℝ) (a := 0) (b := 1)
  rw [sub_self, sub_zero] at hsub
  change ((2 : ℝ) / 1 : ℂ) *
      ((∫ x in (0 : ℝ)..1,
        Real.sin (2 * Real.pi * (1 - x)) *
          Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * (1 - x)) : ℝ) : ℂ) =
    if n = 1 then 1 else 0
  rw [hsub]
  rcases eq_or_ne n 1 with rfl | hn
  · simp only [↓reduceIte, one_add_one_eq_two, Nat.cast_ofNat]
    have h4pi : 4 * Real.pi ≠ 0 := by positivity
    have htrig : ∀ t : ℝ,
        Real.sin (2 * Real.pi * t) * Real.sin (2 * Real.pi * t) =
          (1 - Real.cos (4 * Real.pi * t)) / 2 := fun t ↦ by
      rw [show 4 * Real.pi * t = 2 * (2 * Real.pi * t) by ring,
        Real.cos_two_mul', Real.cos_sq']; ring
    have hint_eq : ∫ t in (0 : ℝ)..1, Real.sin (2 * Real.pi * t) * Real.sin (2 * Real.pi * t) =
        ∫ t in (0 : ℝ)..1, (1 - Real.cos (4 * Real.pi * t)) / 2 :=
      intervalIntegral.integral_congr fun t _ ↦ htrig t
    rw [hint_eq, intervalIntegral.integral_div,
      intervalIntegral.integral_sub intervalIntegrable_const
        ((by fun_prop : Continuous fun t : ℝ ↦
          Real.cos (4 * Real.pi * t)).intervalIntegrable 0 1),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
    have hcomp := integral_comp_mul_left Real.cos h4pi (a := 0) (b := 1)
    have hsin4pi : Real.sin (4 * Real.pi) = 0 := by simpa using Real.sin_nat_mul_pi 4
    rw [mul_zero, mul_one, integral_cos, hsin4pi, Real.sin_zero, sub_self, smul_zero] at hcomp
    rw [hcomp, sub_zero]
    norm_num
  · simp only [hn, ↓reduceIte]
    let a : ℝ := 2 * Real.pi
    let b : ℝ := ((n + 1 : ℕ) : ℝ) * Real.pi
    have hab1 : a - b ≠ 0 := by
      dsimp only [a, b]
      have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 2 := by
        intro h2
        have : n + 1 = 2 := by exact_mod_cast h2
        exact hn (by omega)
      intro h0
      rcases mul_eq_zero.mp (show (2 - ((n + 1 : ℕ) : ℝ)) * Real.pi = 0 by linarith) with
        h1 | h2
      · exact hn1 (by linarith)
      · exact Real.pi_pos.ne' h2
    have hab2 : a + b ≠ 0 := by dsimp only [a, b]; positivity
    have htrig : ∀ t : ℝ,
        Real.sin (a * t) * Real.sin (b * t) =
          (Real.cos ((a - b) * t) - Real.cos ((a + b) * t)) / 2 := fun t ↦ by
      rw [show (a - b) * t = a * t - b * t by ring, show (a + b) * t = a * t + b * t by ring,
        Real.cos_sub, Real.cos_add]; ring
    have hint_eq : ∫ t in (0 : ℝ)..1, Real.sin (a * t) * Real.sin (b * t) =
        ∫ t in (0 : ℝ)..1, (Real.cos ((a - b) * t) - Real.cos ((a + b) * t)) / 2 :=
      intervalIntegral.integral_congr fun t _ ↦ htrig t
    rw [hint_eq, intervalIntegral.integral_div, intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.cos ((a - b) * t)).intervalIntegrable 0 1)
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.cos ((a + b) * t)).intervalIntegrable 0 1)]
    have hc1 := integral_comp_mul_left Real.cos hab1 (a := 0) (b := 1)
    have hc2 := integral_comp_mul_left Real.cos hab2 (a := 0) (b := 1)
    have hsub1 : (a - b) * 1 = ((1 - (n : ℤ) : ℤ) : ℝ) * Real.pi := by
      dsimp only [a, b]; push_cast; ring
    have hadd1 : (a + b) * 1 = ((n + 3 : ℕ) : ℝ) * Real.pi := by
      dsimp only [a, b]; push_cast; ring
    rw [mul_zero, integral_cos, hsub1, Real.sin_int_mul_pi, Real.sin_zero, sub_self,
      smul_zero] at hc1
    rw [mul_zero, integral_cos, hadd1, Real.sin_nat_mul_pi, Real.sin_zero, sub_self,
      smul_zero] at hc2
    rw [hc1, hc2, sub_self, zero_div, Complex.ofReal_zero, mul_zero]

private lemma twoModePotentials_active_mode_ne_pole :
    ∀ n : ℕ,
      fourierSineCoeff (sampleStarGraph.edgeLen 0) (twoModePotentials.pot 0) (n + 1) ≠ 0 →
        ((1 : ℂ) * Real.pi / sampleStarGraph.edgeLen 0) ^ 2 ≠
          (((n + 1 : ℕ) : ℂ) * Real.pi / sampleStarGraph.edgeLen 0) ^ 2 := by
  intro n hn
  rw [twoModePotentials_fourierSineCoeff] at hn
  have hn1 : n = 1 := by
    by_contra hne
    simp [hne] at hn
  subst hn1
  rw [sampleStarGraph_edgeLen_0]
  simp only [Complex.ofReal_one, div_one, one_mul, one_add_one_eq_two, Nat.cast_ofNat]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  intro heq
  have h3 : (3 : ℂ) * (Real.pi : ℂ) ^ 2 = 0 := by linear_combination -heq
  rcases mul_eq_zero.mp h3 with h30 | hpi0
  · norm_num at h30
  · exact pow_ne_zero 2 hpi hpi0

private lemma twoModePotentials_summable_fourierSineCoeff :
    Summable (fun n : ℕ ↦
      ‖fourierSineCoeff (sampleStarGraph.edgeLen 0) (twoModePotentials.pot 0) (n + 1)‖) := by
  simp_rw [twoModePotentials_fourierSineCoeff]
  have hite : (fun n : ℕ ↦ ‖if n = 1 then (1 : ℂ) else 0‖) =
      fun n : ℕ ↦ if n = 1 then (1 : ℝ) else 0 := by
    ext n
    split_ifs <;> simp
  rw [hite]
  exact (hasSum_ite_eq 1 (1 : ℝ)).summable

private lemma hasDerivAt_starEdgeSol_twoModePotentials :
    HasDerivAt (fun t : ℝ ↦ starEdgeSol sampleStarGraph twoModePotentials 0 t 1)
      (starEdgeSolDeriv sampleStarGraph twoModePotentials 0 (1 / 4) 1) (1 / 4) :=
  hasDerivAt_starEdgeSol sampleStarGraph twoModePotentials 0 1
    twoModePotentials_active_mode_ne_pole (1 / 4)

private lemma hasDerivAt_starEdgeSolDeriv_twoModePotentials :
    HasDerivAt (fun t : ℝ ↦ starEdgeSolDeriv sampleStarGraph twoModePotentials 0 t 1)
      (starEdgeSolSecondDeriv sampleStarGraph twoModePotentials 0 (1 / 4) 1) (1 / 4) :=
  hasDerivAt_starEdgeSolDeriv sampleStarGraph twoModePotentials 0 1
    twoModePotentials_active_mode_ne_pole twoModePotentials_summable_fourierSineCoeff (1 / 4)

/-- **Counterexample to Lemma 3.1 for general integer `z = 1 ∈ ℤ` and nonzero
`q_0(x) = \sin(2\pi(1 - x))`** (`Top_Star.tex:173-190`): on `sampleStarGraph`
(`l_0 = 1, l_1 = \pi + 1, l_2 = 2\pi + 1`), `starEdgeSol` is genuinely `C²` at
`(j, x, z) = (0, 1/4, 1)` off all active poles (`\pi^2 \neq (2\pi)^2`) and its
differential-operator residual evaluates to `-\sin(1)^3 \neq 0`. -/
theorem counterexample_lemma_3_1_nonzero_residual :
    HasDerivAt (fun t : ℝ ↦ starEdgeSol sampleStarGraph twoModePotentials 0 t 1)
      (starEdgeSolDeriv sampleStarGraph twoModePotentials 0 (1 / 4) 1) (1 / 4) ∧
    HasDerivAt (fun t : ℝ ↦ starEdgeSolDeriv sampleStarGraph twoModePotentials 0 t 1)
      (starEdgeSolSecondDeriv sampleStarGraph twoModePotentials 0 (1 / 4) 1) (1 / 4) ∧
    -starEdgeSolSecondDeriv sampleStarGraph twoModePotentials 0 (1 / 4) 1 +
        twoModePotentials.pot 0 (1 / 4) *
          starEdgeSol sampleStarGraph twoModePotentials 0 0 1 -
        ((1 : ℂ) * Real.pi / sampleStarGraph.edgeLen 0) ^ 2 *
          starEdgeSol sampleStarGraph twoModePotentials 0 (1 / 4) 1 ≠ 0 := by
  refine ⟨hasDerivAt_starEdgeSol_twoModePotentials,
    hasDerivAt_starEdgeSolDeriv_twoModePotentials, ?_⟩
  have hzero0 : starEdgeSol sampleStarGraph twoModePotentials 0 0 1 = 0 := by
    simpa only [Int.cast_one] using starEdgeSol_zero_of_int sampleStarGraph twoModePotentials 0 1
  rw [hzero0, mul_zero, add_zero,
    starEdgeSol_ode_residual sampleStarGraph twoModePotentials 0 1
      twoModePotentials_active_mode_ne_pole twoModePotentials_summable_fourierSineCoeff (1 / 4)]
  have htsum : (∑' n : ℕ,
      fourierSineCoeff (sampleStarGraph.edgeLen 0) (twoModePotentials.pot 0) (n + 1) *
        Complex.sin ((((n + 1 : ℕ) : ℂ) * Real.pi / sampleStarGraph.edgeLen 0) *
          (sampleStarGraph.edgeLen 0 - ((1 / 4 : ℝ) : ℂ)))) = -1 := by
    rw [tsum_eq_single 1]
    · rw [twoModePotentials_fourierSineCoeff 1, sampleStarGraph_edgeLen_0]
      simp only [↓reduceIte, one_add_one_eq_two, Nat.cast_ofNat, Complex.ofReal_one, div_one,
        one_mul]
      have harg : (2 : ℂ) * Real.pi * (1 - ((1 / 4 : ℝ) : ℂ)) =
          ((Real.pi + Real.pi / 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [harg, ← Complex.ofReal_sin, Real.sin_add_pi_div_two, Real.cos_pi,
        Complex.ofReal_neg, Complex.ofReal_one]
    · intro n hn
      simp only [twoModePotentials_fourierSineCoeff n, hn, ↓reduceIte, zero_mul]
  rw [htsum]
  have hsin0 : Complex.sin ((1 : ℂ) * sampleStarGraph.edgeLen 0) = ((Real.sin 1 : ℝ) : ℂ) := by
    rw [sampleStarGraph_edgeLen_0, Complex.ofReal_one, mul_one, ← Complex.ofReal_one,
      ← Complex.ofReal_sin]
  have hprod : otherSinProd sampleStarGraph 0 1 = ((-(Real.sin 1 ^ 2) : ℝ) : ℂ) := by
    have hset : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
    rw [otherSinProd_def, hset, Finset.prod_pair (by decide)]
    have h1 : (1 : ℂ) * sampleStarGraph.edgeLen 1 = ((1 + Real.pi : ℝ) : ℂ) := by
      rw [sampleStarGraph_edgeLen_1]; push_cast; ring
    have h2 : (1 : ℂ) * sampleStarGraph.edgeLen 2 = ((1 + 2 * Real.pi : ℝ) : ℂ) := by
      rw [sampleStarGraph_edgeLen_2]; push_cast; ring
    rw [h1, h2, ← Complex.ofReal_sin, ← Complex.ofReal_sin,
      Real.sin_add_pi, Real.sin_add_two_pi]
    push_cast; ring
  rw [hsin0, hprod]
  have hval : -((Real.sin 1 : ℝ) : ℂ) * ((-(Real.sin 1 ^ 2) : ℝ) : ℂ) * (-1) =
      ((-(Real.sin 1 ^ 3) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hval, ne_eq, Complex.ofReal_eq_zero, neg_eq_zero]
  have hsin1 : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.pi_gt_three])
  exact pow_ne_zero 3 hsin1.ne'

private lemma sampleStarGraph_otherSinProd_zero_half :
    otherSinProd sampleStarGraph 0 (1 / 2) =
      ((Real.cos (1 / 2) * (-Real.sin (1 / 2)) : ℝ) : ℂ) := by
  have hset : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
  rw [otherSinProd_def, hset, Finset.prod_pair (by decide)]
  have h1 : (1 / 2 : ℂ) * sampleStarGraph.edgeLen 1 = ((1 / 2 + Real.pi / 2 : ℝ) : ℂ) := by
    rw [sampleStarGraph_edgeLen_1]; push_cast; ring
  have h2 : (1 / 2 : ℂ) * sampleStarGraph.edgeLen 2 = ((1 / 2 + Real.pi : ℝ) : ℂ) := by
    rw [sampleStarGraph_edgeLen_2]; push_cast; ring
  rw [h1, h2, ← Complex.ofReal_sin, ← Complex.ofReal_sin,
    Real.sin_add_pi_div_two, Real.sin_add_pi]
  push_cast; ring

/-- Potential `q_0(x) = \sin(\pi(1 - x))` on edge `0` and `0` on edges `1, 2` of
`sampleStarGraph`. -/
@[expose, nolint defsWithUnderscore] noncomputable def oneModePotentials :
    EdgePotentials sampleStarGraph where
  pot j x := if j = 0 then ((Real.sin (Real.pi * (1 - x)) : ℝ) : ℂ) else 0
  memLp_pot j := by
    by_cases hj : j = 0
    · subst hj
      have hfin :
          IsFiniteMeasure (volume.restrict (Ioc 0 (sampleStarGraph.edgeLen 0))) := ⟨by simp⟩
      refine MemLp.of_bound
        (by fun_prop : Continuous fun x : ℝ ↦
          ((Real.sin (Real.pi * (1 - x)) : ℝ) : ℂ)).aestronglyMeasurable
        1 (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [↓reduceIte, Complex.norm_real, Real.norm_eq_abs]
      exact Real.abs_sin_le_one (Real.pi * (1 - x))
    · simp only [hj, ↓reduceIte]
      exact (MemLp.zero :
        MemLp (fun _ : ℝ ↦ (0 : ℂ)) 2 (volume.restrict (Ioc 0 (sampleStarGraph.edgeLen j))))

private lemma oneModePotentials_fourierSineCoeff (n : ℕ) :
    fourierSineCoeff (sampleStarGraph.edgeLen 0) (oneModePotentials.pot 0) (n + 1) =
      if n = 0 then 1 else 0 := by
  rw [sampleStarGraph_edgeLen_0, fourierSineCoeff_def]
  simp only [oneModePotentials, ↓reduceIte]
  have hcast : ∀ x : ℝ,
      ((Real.sin (Real.pi * (1 - x)) : ℝ) : ℂ) *
        Complex.sin ((((n + 1 : ℕ) : ℂ) * Real.pi / (1 : ℝ)) * ((1 : ℝ) - x)) =
      ((Real.sin ((Real.pi / 1) * (1 - x)) *
        Real.sin ((((n + 1 : ℕ) : ℝ) * Real.pi / 1) * (1 - x)) : ℝ) : ℂ) := fun x ↦ by
    push_cast; simp only [div_one]
  simp_rw [hcast, intervalIntegral.integral_ofReal, integral_sin_mode_mul_sin_mode zero_lt_one n]
  split_ifs <;> norm_num

private lemma tsum_oneModePotentials (w : ℂ) :
    (∑' n : ℕ,
      (fourierSineCoeff (sampleStarGraph.edgeLen 0) (oneModePotentials.pot 0) (n + 1) *
        Complex.sin ((((n + 1 : ℕ) : ℂ) * Real.pi / (sampleStarGraph.edgeLen 0 : ℂ)) *
          ((sampleStarGraph.edgeLen 0 : ℂ) - ((1 / 2 : ℝ) : ℂ)))) /
        (w - (((n + 1 : ℕ) : ℂ) * Real.pi / (sampleStarGraph.edgeLen 0 : ℂ)) ^ 2)) =
    (1 : ℂ) / (w - (Real.pi : ℂ) ^ 2) := by
  have hlen : (sampleStarGraph.edgeLen 0 : ℂ) = 1 := by
    rw [sampleStarGraph_edgeLen_0, Complex.ofReal_one]
  have hsin_pi2 : Complex.sin ((Real.pi : ℂ) * (1 - ((1 / 2 : ℝ) : ℂ))) = 1 := by
    rw [show (Real.pi : ℂ) * (1 - ((1 / 2 : ℝ) : ℂ)) = ((Real.pi / 2 : ℝ) : ℂ) by
      push_cast; ring, ← Complex.ofReal_sin, Real.sin_pi_div_two, Complex.ofReal_one]
  rw [tsum_eq_single 0]
  · rw [oneModePotentials_fourierSineCoeff 0, hlen]
    simp only [↓reduceIte, zero_add, Nat.cast_one, one_mul, div_one, hsin_pi2]
  · intro n hn
    simp only [oneModePotentials_fourierSineCoeff n, hn, ↓reduceIte, zero_mul, zero_div]

/-- **Counterexample to the unscaled denominator `z^2 - (n\pi / l_j)^2` in Eq. (2.3)**
(`Top_Star.tex:116`): on `sampleStarGraph` with `oneModePotentials`, `starEdgeSolPaper` and
`starEdgeSol` disagree at `(j, x, z) = (0, 1/2, 1/2)`. -/
theorem counterexample_starEdgeSolPaper_mismatch :
    starEdgeSolPaper sampleStarGraph oneModePotentials 0 (1 / 2) (1 / 2) ≠
      starEdgeSol sampleStarGraph oneModePotentials 0 (1 / 2) (1 / 2) := by
  have hlen : (sampleStarGraph.edgeLen 0 : ℂ) = 1 := by
    rw [sampleStarGraph_edgeLen_0, Complex.ofReal_one]
  rw [starEdgeSolPaper_def, starEdgeSol_def]; dsimp only
  rw [tsum_oneModePotentials ((1 / 2 : ℂ) ^ 2),
    tsum_oneModePotentials (((1 / 2 : ℂ) * Real.pi / (sampleStarGraph.edgeLen 0 : ℂ)) ^ 2)]
  simp only [hlen, div_one, mul_one]
  intro heq
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hprod_ne : otherSinProd sampleStarGraph 0 (1 / 2) ≠ 0 := by
    rw [sampleStarGraph_otherSinProd_zero_half, ne_eq, Complex.ofReal_eq_zero]
    have hcos : 0 < Real.cos (1 / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hsin' : 0 < Real.sin (1 / 2) := Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith)
    nlinarith
  have hsin_half : Complex.sin (1 / 2 : ℂ) ≠ 0 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_sin, ne_eq,
      Complex.ofReal_eq_zero]
    exact (Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith)).ne'
  have h2 := mul_left_cancel₀ hsin_half (add_left_cancel (mul_right_cancel₀ hprod_ne heq))
  have hd1 : ((1 / 2 : ℂ) ^ 2 - (Real.pi : ℂ) ^ 2) ≠ 0 := by
    rw [show (1 / 2 : ℂ) ^ 2 - (Real.pi : ℂ) ^ 2 = ((1 / 4 - Real.pi ^ 2 : ℝ) : ℂ) by
      push_cast; norm_num, ne_eq, Complex.ofReal_eq_zero]; nlinarith
  have hd2 : (((1 / 2 : ℂ) * Real.pi) ^ 2 - (Real.pi : ℂ) ^ 2) ≠ 0 := by
    rw [show ((1 / 2 : ℂ) * Real.pi) ^ 2 - (Real.pi : ℂ) ^ 2 =
      ((Real.pi ^ 2 / 4 - Real.pi ^ 2 : ℝ) : ℂ) by push_cast; ring, ne_eq, Complex.ofReal_eq_zero]
    nlinarith
  rw [div_eq_div_iff hd1 hd2, one_mul, one_mul] at h2
  have hreal : (1 / 4 - Real.pi ^ 2 : ℝ) = Real.pi ^ 2 / 4 - Real.pi ^ 2 := by
    rw [← Complex.ofReal_inj]
    calc ((1 / 4 - Real.pi ^ 2 : ℝ) : ℂ) = (1 / 2 : ℂ) ^ 2 - (Real.pi : ℂ) ^ 2 := by
          push_cast; norm_num
      _ = ((1 / 2 : ℂ) * Real.pi) ^ 2 - (Real.pi : ℂ) ^ 2 := h2.symm
      _ = ((Real.pi ^ 2 / 4 - Real.pi ^ 2 : ℝ) : ℂ) := by push_cast; ring
  nlinarith

/-- **Counterexample to `Top_Star.tex:119` for non-integer `z = 1 / 2`**: on
`sampleStarGraph`, `\phi_0(0; 1/2) =
  \sin(\pi/2) \prod_{k \neq 0} \sin(l_k / 2) \neq \sin(\pi/2)`. -/
theorem counterexample_eq_119_non_integer :
    starEdgeSol sampleStarGraph samplePotentials 0 0 (1 / 2) ≠
      Complex.sin ((1 / 2 : ℂ) * Real.pi) := by
  rw [starEdgeSol_zero]
  have hsin : Complex.sin ((1 / 2 : ℂ) * Real.pi) = 1 := by
    rw [show (1 / 2 : ℂ) * Real.pi = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_sin, Real.sin_pi_div_two, Complex.ofReal_one]
  rw [hsin, one_mul, sampleStarGraph_otherSinProd_zero_half, ne_eq,
    ← Complex.ofReal_one, Complex.ofReal_inj]
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hcos : 0 < Real.cos (1 / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsin' : 0 < Real.sin (1 / 2) := Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith)
  nlinarith

/-- **Counterexample to the single vertex product factor in `Top_Star.tex:152`**:
on `sampleStarGraph` at vertex `1` and `z = 1`, the outer-edge product factor
`otherSinProd sampleStarGraph (prevIdx _ 1) 1 = -\sin^2 1` differs from
`otherSinProd sampleStarGraph 1 1 = \sin^2 1`. -/
theorem counterexample_eq_288_single_vertex_factor :
    otherSinProd sampleStarGraph (prevIdx sampleStarGraph.two_le_edges 1) 1 ≠
      otherSinProd sampleStarGraph 1 1 := by
  have hp : prevIdx sampleStarGraph.two_le_edges 1 = 0 := by rw [prevIdx_def]; decide
  have hs0 : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
  have hs1 : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by decide
  rw [hp, otherSinProd_def, otherSinProd_def, hs0, hs1,
    Finset.prod_pair (by decide), Finset.prod_pair (by decide)]
  have hlen0 : (1 : ℂ) * sampleStarGraph.edgeLen 0 = ((1 : ℝ) : ℂ) := by
    rw [sampleStarGraph_edgeLen_0, one_mul]
  have hlen1 : (1 : ℂ) * sampleStarGraph.edgeLen 1 = ((Real.pi + 1 : ℝ) : ℂ) := by
    rw [sampleStarGraph_edgeLen_1, one_mul, Complex.ofReal_add, Complex.ofReal_one]
  have hlen2 : (1 : ℂ) * sampleStarGraph.edgeLen 2 = ((2 * Real.pi + 1 : ℝ) : ℂ) := by
    rw [sampleStarGraph_edgeLen_2, one_mul, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_one]
  rw [hlen0, hlen1, hlen2, ← Complex.ofReal_sin, ← Complex.ofReal_sin, ← Complex.ofReal_sin,
    add_comm Real.pi 1, Real.sin_add_pi, add_comm (2 * Real.pi) 1, Real.sin_add_two_pi,
    Complex.ofReal_neg, neg_mul, ← Complex.ofReal_mul, ← Complex.ofReal_neg,
    ne_eq, Complex.ofReal_inj]
  have hsin1 : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.pi_gt_three])
  nlinarith

/-- Constant unit potential `q_j(x) = 1` on `sampleStarGraph`. -/
@[expose, nolint defsWithUnderscore] noncomputable def unitPotentials :
    EdgePotentials sampleStarGraph where
  pot _ _ := 1
  memLp_pot j := by
    have hfin : IsFiniteMeasure (volume.restrict (Ioc 0 (sampleStarGraph.edgeLen j))) := ⟨by simp⟩
    exact memLp_const (1 : ℂ)

private lemma unitPotentials_fourierSineCoeff (n : ℕ) :
    fourierSineCoeff (sampleStarGraph.edgeLen 0) (unitPotentials.pot 0) (n + 1) =
      ((2 * (1 - (-1 : ℝ) ^ (n + 1)) / (((n + 1 : ℕ) : ℝ) * Real.pi) : ℝ) : ℂ) := by
  rw [sampleStarGraph_edgeLen_0]
  simp only [fourierSineCoeff_def, unitPotentials, Complex.ofReal_one, div_one, one_mul]
  have hcast : ∀ x : ℝ,
      Complex.sin ((((n + 1 : ℕ) : ℂ) * Real.pi) * ((1 : ℂ) - x)) =
        ((Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * (1 - x)) : ℝ) : ℂ) := fun x ↦ by
    push_cast; ring
  simp_rw [hcast, intervalIntegral.integral_ofReal]
  have hsub := integral_comp_sub_left
    (fun t : ℝ ↦ Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * t)) (1 : ℝ) (a := 0) (b := 1)
  rw [sub_self, sub_zero] at hsub
  let c : ℝ := ((n + 1 : ℕ) : ℝ) * Real.pi
  have hc : c ≠ 0 := by positivity
  have hcomp := integral_comp_mul_left Real.sin hc (a := 0) (b := 1)
  rw [mul_zero, mul_one, integral_sin, Real.cos_zero, smul_eq_mul] at hcomp
  change ((2 : ℝ) : ℂ) * ((∫ x in (0 : ℝ)..1, Real.sin (c * (1 - x)) : ℝ) : ℂ) = _
  rw [hsub, hcomp]; simp only [c, Real.cos_nat_mul_pi]; push_cast; field_simp [hc]

/-- **Counterexample to the residue of `charFunc` vs. `charFuncAligned` in Eq. (2.13)**
(`Top_Star.tex:164, 263`): on `sampleStarGraph` (`l_0 = 1`) with `unitPotentials` at `n = 1`
(`z = \pi / l_0`), the first integral in `charFunc` evaluates to `(1 - \cos(\pi^2)) / \pi^2`,
which differs from `(l_0 / 2) \overline{q_{0,1}} = 2 / \pi`. -/
theorem counterexample_charFunc_vs_charFuncAligned_residue :
    (∫ x in (0 : ℝ)..sampleStarGraph.edgeLen 0,
      Complex.sin (((1 : ℂ) * Real.pi / sampleStarGraph.edgeLen 0) * Real.pi *
        (1 - (x : ℂ) / sampleStarGraph.edgeLen 0)) * conj (unitPotentials.pot 0 x)) ≠
      ((sampleStarGraph.edgeLen 0 : ℂ) / 2) *
        conj (fourierSineCoeff (sampleStarGraph.edgeLen 0) (unitPotentials.pot 0) 1) := by
  have hcoeff := unitPotentials_fourierSineCoeff 0
  rw [sampleStarGraph_edgeLen_0] at hcoeff ⊢
  have hcast : ∀ x : ℝ,
      Complex.sin (((1 : ℂ) * Real.pi / (1 : ℝ)) * Real.pi * (1 - (x : ℂ) / (1 : ℝ))) *
        conj (unitPotentials.pot 0 x) =
      ((Real.sin (Real.pi ^ 2 * (1 - x)) : ℝ) : ℂ) := fun x ↦ by
    simp only [unitPotentials, map_one, mul_one]
    rw [show ((1 : ℂ) * Real.pi / ((1 : ℝ) : ℂ)) * Real.pi * (1 - (x : ℂ) / ((1 : ℝ) : ℂ)) =
      ((Real.pi ^ 2 * (1 - x) : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_sin]
  simp_rw [hcast, intervalIntegral.integral_ofReal]
  have hsub := integral_comp_sub_left
    (fun t : ℝ ↦ Real.sin (Real.pi ^ 2 * t)) (1 : ℝ) (a := 0) (b := 1)
  rw [sub_self, sub_zero] at hsub
  have hpi2_ne : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_pos.ne'
  have hcomp := integral_comp_mul_left Real.sin hpi2_ne (a := 0) (b := 1)
  rw [mul_zero, mul_one, integral_sin, Real.cos_zero, smul_eq_mul] at hcomp
  have hrhs :
      (((1 : ℝ) : ℂ) / 2) * conj (fourierSineCoeff 1 (unitPotentials.pot 0) (0 + 1)) =
        ((2 / Real.pi : ℝ) : ℂ) := by
    rw [hcoeff]
    simp only [zero_add, Nat.cast_one, pow_one, one_mul, Complex.conj_ofReal]
    push_cast; ring
  change ((∫ x in (0 : ℝ)..1, Real.sin (Real.pi ^ 2 * (1 - x)) : ℝ) : ℂ) ≠
    (((1 : ℝ) : ℂ) / 2) * conj (fourierSineCoeff 1 (unitPotentials.pot 0) (0 + 1))
  rw [hsub, hcomp, hrhs, ne_eq, Complex.ofReal_inj]
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have hcos_ge : -1 ≤ Real.cos (Real.pi ^ 2) := Real.neg_one_le_cos _
  have hpi2_gt9 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
  have hlhs_lt : (Real.pi ^ 2)⁻¹ * (1 - Real.cos (Real.pi ^ 2)) < 1 / 2 := by
    rw [inv_mul_eq_div, div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hrhs_gt : (1 / 2 : ℝ) < 2 / Real.pi := by
    rw [div_lt_div_iff₀ (by norm_num) Real.pi_pos]; linarith
  linarith

/-- **Counterexample to the unscaled right-hand side integral in Lemma 3.3**
(`Top_Star.tex:222`): for `L = 1`, `f = 1`, and `z = 1`,
`\int_0^1 \sin(1 - x)\,dx = 1 - \cos 1 \neq 2 = \int_0^\pi \sin x\,dx`. -/
theorem counterexample_lemma_3_3_unscaled_rhs :
    (∫ x in (0 : ℝ)..1, (1 : ℂ) * Complex.sin (1 * (1 - x))) ≠
      ∫ x in (0 : ℝ)..Real.pi, (1 : ℂ) * Complex.sin (1 * x) := by
  have hcastL : ∀ x : ℝ, (1 : ℂ) * Complex.sin ((1 : ℂ) * (1 - (x : ℂ))) =
      ((Real.sin (1 - x) : ℝ) : ℂ) := fun x ↦ by
    rw [one_mul, one_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sin]
  have hcastR : ∀ x : ℝ, (1 : ℂ) * Complex.sin ((1 : ℂ) * (x : ℂ)) =
      ((Real.sin x : ℝ) : ℂ) := fun x ↦ by
    rw [one_mul, one_mul, ← Complex.ofReal_sin]
  simp_rw [hcastL, hcastR, intervalIntegral.integral_ofReal]
  have hsub := integral_comp_sub_left Real.sin (1 : ℝ) (a := 0) (b := 1)
  rw [sub_self, sub_zero] at hsub
  rw [hsub, integral_sin, integral_sin, Real.cos_zero, Real.cos_pi, ne_eq, Complex.ofReal_inj]
  have hcos : 0 < Real.cos 1 :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  linarith

end

end Papers.arxiv_2506_22322
