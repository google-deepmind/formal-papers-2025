module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Åkerstedt, Harald Hultin, B. L. G.
   Jonsson, "An Array Decomposition Method for Finite Arrays with Electrically Connected
   Elements for fast Toeplitz Solvers", arXiv:2506.04710 (v1), https://arxiv.org/abs/2506.04710,
   DOI: https://doi.org/10.1109/TAP.2025.3634975. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_04710.EFIE
public import Papers.arxiv_2506_04710.SubdomainPartition
public import Papers.arxiv_2506_04710.ArrayGeometry
public import Papers.arxiv_2506_04710.MemoryScaling
public import Papers.arxiv_2506_04710.BlockToeplitzStructure
public import Papers.arxiv_2506_04710.SparseReconstruction
public import Papers.arxiv_2506_04710.LinearSolverAndPhysics
public import Papers.arxiv_2506_04710.AsymBowtieGeometry
public import Papers.arxiv_2506_04710.AsymBowtieEFIEBounds

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.Geometry.Euclidean.Volume.MeasureSimplex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Far-Field Phase Erratum, Algorithm 2 Counterexample, and Joint Intended-Domain Witness

This module formalizes under standard Lean axioms the counterexamples and repaired theorems for
Section II.E (`eq:efieldFF`, Eq. (22)) and Section II.A (`algo:partitioningAlgo`, Algorithm 2) of
Åkerstedt, Hultin, and Jonsson (`arXiv:2506.04710v1`, `main.tex`),
together with a joint intended-domain non-vacuity theorem simultaneously inhabiting all array
decomposition, multilevel block-Toeplitz, lossless reconstruction, and memory-scaling hypotheses on
concrete 3D RWG arrays (`bowtieArrayMesh` and `asymArrayMesh`).

1. **Outgoing spherical phase sign in `eq:efieldFF` (Section II.E, Eq. (22), line 1149)**:
   Eq. (22) prints `\exp(\mathrm{j} k r)` instead of `\exp(-\mathrm{j} k r)` as required by
   Eqs. (23)–(24) (`eq:farfield` and `eq:farfieldThetaPhi`). On `asymBowtieRWG` with broadside
   $\hat{\bm{r}} = (0, 0, 1)$ and $r = \pi / 4$, `literalScatteredFarField` differs strictly from
   `scatteredFarField` (`errata_efieldFF_sign_counterexample`), while `repaired_efieldFF_consistent`
   establishes exact agreement with `farFieldVector` and `farFieldPolarization`.
2. **Literal edge-complement omission in Algorithm 2 (`algo:partitioningAlgo`, lines 481–488)**:
   Lines 10–12 of Algorithm 2 split $Z_{ij}$ at the edge-subset level `(ℐ, 𝒥)` and their
   complements, omitting nonzero cross-terms when `∅ ⊂neq ℐ ⊂neq [1, N_i]` or
   `∅ ⊂neq 𝒥 ⊂neq [1, N_j]` (`errata_algo2_literal_complement_counterexample`), whereas
   `sharedTriPairBlock_add_regularTriPairBlock` recovers `Z_{ij}` identically.
3. **Joint intended-domain non-vacuity (`intendedDomain_joint_witness`)**:
   Simultaneously verifies on `bowtieArrayMesh` ($2 \times 2$ and $4 \times 6$) and
   `asymArrayMesh` ($2 \times 2$) positive component edge counts, `ZPart_eq_fromBlocks`, two-level
   `Matrix.IsBlockToeplitz` structure of `blockA`, `Matrix.IsBlockToeplitz` structure of
   `blockB1`–`blockB4` and `C_{11}, C_{21}, C_{22}, C_{33}, C_{43}, C_{44}`, and lossless
   `SparseADMStorage.ofMesh` reconstruction with `memTotal < memSemiSparse < memFull`.

## Main declarations

* `Papers.«arxiv-2506.04710».literalScatteredFarField`,
  `Papers.«arxiv-2506.04710».errata_efieldFF_sign_counterexample`,
  `Papers.«arxiv-2506.04710».repaired_efieldFF_consistent`.
* `Papers.«arxiv-2506.04710».errata_algo2_literal_complement_counterexample`.
* `Papers.«arxiv-2506.04710».intendedDomain_joint_witness`.

## Source correspondence

* `main.tex` (`arXiv:2506.04710v1`):
  * Section II.A, lines 370–379 and 481–488 (`algo:partitioningAlgo`, Algorithm 2):
    shared-triangle vs regular-triangle quadrature splitting (`sharedTriPairBlock`,
    `regularTriPairBlock`, `errata_algo2_literal_complement_counterexample`).
  * Section II.E, lines 1149, 1163, and 1174 (`eq:efieldFF`, `eq:farfield`,
    `eq:farfieldThetaPhi`, Eqs. (22)–(24)): Discrepancy 3 (`eq:efieldFF`, Eq. (22):
    propagation phase factor `\exp(\mathrm{j} k r)` is repaired to `\exp(-\mathrm{j} k r)` to
    match `eq:farfield` (Eq. (23)) and `eq:farfieldThetaPhi` (Eq. (24))).
-/

open MeasureTheory
open scoped Matrix RealInnerProductSpace

public section

namespace Papers.arxiv_2506_04710

private abbrev ltTop := euclideanHausdorffMeasure_closedInterior_lt_top

private lemma affineIndependent_three_of_coords''' {p0 p1 p2 : Point3}
    (h01_0 : (p1 -ᵥ p0) 0 ≠ 0) (h01_1 : (p1 -ᵥ p0) 1 = 0) (h02_1 : (p2 -ᵥ p0) 1 ≠ 0) :
    AffineIndependent ℝ ![p0, p1, p2] := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0, Fintype.linearIndependent_iff]
  intro g hg i
  have huniv : (Finset.univ : Finset { x : Fin 3 // x ≠ 0 }) =
      {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
  have h0 := congrArg (· (0 : Fin 3)) hg
  have h1 := congrArg (· (1 : Fin 3)) hg
  simp only [PiLp.zero_apply, huniv,
    Finset.sum_pair (by decide : (⟨1, by decide⟩ : { x : Fin 3 // x ≠ 0 }) ≠ ⟨2, by decide⟩),
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_zero, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one] at h0 h1
  rw [h01_1, mul_zero, zero_add] at h1
  have hg2 : g ⟨2, by decide⟩ = 0 := (mul_eq_zero.mp h1).resolve_right h02_1
  rw [hg2, zero_mul, add_zero] at h0
  have hg1 : g ⟨1, by decide⟩ = 0 := (mul_eq_zero.mp h0).resolve_right h01_0
  fin_cases i <;> assumption

/-- Literal scattered electric far-field expression from `eq:efieldFF` (Eq. (22), Section II.E),
printed with `Complex.exp (Complex.I * k * r)` instead of `Complex.exp (-Complex.I * k * r)`. -/
@[expose] noncomputable def literalScatteredFarField (k η r : ℝ) (rHat : Point3) (S : Set Point3)
    (J : Point3 → Fin 3 → ℂ) : Fin 3 → ℂ :=
  (Complex.I * (k : ℂ) * (η : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) /
    (4 * (Real.pi : ℂ) * (r : ℂ))) •
    cross3 (toC3 rHat) (cross3 (toC3 rHat) (radiationIntegral k rHat S J))

/-- Unfolding lemma for `literalScatteredFarField`. -/
theorem literalScatteredFarField_def (k η r : ℝ) (rHat : Point3) (S : Set Point3)
    (J : Point3 → Fin 3 → ℂ) :
    literalScatteredFarField k η r rHat S J =
      (Complex.I * (k : ℂ) * (η : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) /
        (4 * (Real.pi : ℂ) * (r : ℂ))) •
        cross3 (toC3 rHat) (cross3 (toC3 rHat) (radiationIntegral k rHat S J)) :=
  rfl

/-- **Counterexample to Literal `eq:efieldFF` (Eq. (22)) Phase Sign**:
on `asymBowtieRWG` with RWG current over `asymBowtieRWG.support`, `k = 1`, `η = 1`,
`rHat = !₂[0, 0, 1]`, and `r = Real.pi / 4`, `0 < (radiationIntegral 1 rHat S J 0).re` and
`literalScatteredFarField 1 1 (Real.pi / 4) rHat S J ≠
scatteredFarField 1 1 (Real.pi / 4) rHat S J`. -/
theorem errata_efieldFF_sign_counterexample :
    let rHat : Point3 := !₂[0, 0, 1]
    let S : Set Point3 := asymBowtieRWG.support
    let J : Point3 → Fin 3 → ℂ := fun r' ↦ toC3 (asymBowtieRWG.eval r')
    0 < (radiationIntegral 1 rHat S J 0).re ∧
      literalScatteredFarField 1 1 (Real.pi / 4) rHat S J ≠
        scatteredFarField 1 1 (Real.pi / 4) rHat S J := by
  intro rHat S J
  have hinner0 : ∀ r' ∈ S, ⟪rHat, r'⟫ = 0 := by
    intro r' hr'
    have hz : r' 2 = 0 := by
      rcases hr' with hr' | hr'
      · exact (asymBowtie_mem_triPlus hr').2.2
      · exact (asymBowtie_mem_triMinus hr').2.2
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [rHat, dotProduct, Fin.sum_univ_three, hz]
  have hrad_eq : radiationIntegral 1 rHat S J =
      ∫ r' in S, toC3 (asymBowtieRWG.eval r') ∂μHE[2] := by
    rw [radiationIntegral_def]
    refine setIntegral_congr_fun asymBowtieRWG.measurableSet_support fun r' hr' ↦ ?_
    rw [hinner0 r' hr', Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul]
  have hInt_toC3 : IntegrableOn (fun r' ↦ toC3 (asymBowtieRWG.eval r')) S μHE[2] := by
    have hcont : Continuous (toC3 : Point3 → Fin 3 → ℂ) := continuous_pi fun i ↦
      Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i)
    refine IntegrableOn.of_bound asymBowtieRWG.euclideanHausdorffMeasure_support_lt_top
      (hcont.measurable.comp asymBowtieRWG.measurable_eval).aestronglyMeasurable 2
      (Filter.Eventually.of_forall fun r' ↦
        (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_)
    rw [toC3_apply, Complex.norm_real]
    exact (PiLp.norm_apply_le (asymBowtieRWG.eval r') i).trans (asymBowtie_norm_eval_le r')
  have heval0_nonneg : ∀ r' : Point3, 0 ≤ (asymBowtieRWG.eval r') 0 := by
    intro r'
    classical
    rw [asymBowtieRWG.eval_def]
    split_ifs with h1 h2
    · obtain ⟨h0, _, _⟩ := asymBowtie_mem_triPlus h1
      have h0' := (Set.mem_Icc).mp h0
      rw [PiLp.smul_apply, smul_eq_mul, asymBowtieRWG_edgeLength, asymBowtieRWG_areaPlus]
      have hfp0 : asymBowtieRWG.freePlus 0 = -1000 := by rw [asymBowtieRWG_freePlus]; simp
      have hc : (1 / 1000 : ℝ) / (2 * (1 / 2)) = 1 / 1000 := by norm_num
      simp only [PiLp.sub_apply, hfp0, hc]
      linarith [h0'.1]
    · obtain ⟨h0, _, _⟩ := asymBowtie_mem_triMinus h2
      have h0' := (Set.mem_Icc).mp h0
      rw [PiLp.smul_apply, smul_eq_mul, asymBowtieRWG_edgeLength, asymBowtieRWG_areaMinus]
      have hfm0 : asymBowtieRWG.freeMinus 0 = 1 / 1000 := by rw [asymBowtieRWG_freeMinus]; simp
      have hc : (1 / 1000 : ℝ) / (2 * (1 / 2000000)) = 1000 := by norm_num
      simp only [PiLp.sub_apply, hfm0, hc]
      linarith [h0'.2]
    · simp
  have hrad0_re : 0 < (radiationIntegral 1 rHat S J 0).re := by
    let proj0 : (Fin 3 → ℂ) →L[ℝ] ℝ :=
      Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) 0)
    have hcoord0 : (radiationIntegral 1 rHat S J 0).re =
        ∫ r' in S, (asymBowtieRWG.eval r') 0 ∂μHE[2] := by
      rw [hrad_eq]
      exact (proj0.integral_comp_comm hInt_toC3).symm
    have hInt_real : IntegrableOn (fun r' ↦ (asymBowtieRWG.eval r') 0) S μHE[2] :=
      proj0.integrable_comp hInt_toC3
    let q0 : Point3 := !₂[(-500 : ℝ), 0, 0]
    let q1 : Point3 := !₂[(0 : ℝ), 0, 0]
    let q2 : Point3 := !₂[(0 : ℝ), 1 / 2000, 0]
    let hInd : AffineIndependent ℝ ![q0, q1, q2] :=
      affineIndependent_three_of_coords''' (by simp [q0, q1]) (by simp [q0, q1])
        (by simp [q0, q2])
    let Thalf : Tri3 := ⟨![q0, q1, q2], hInd⟩
    have hThalf_sub : Thalf.closedInterior ⊆ asymBowtieRWG.triPlus.closedInterior := by
      intro r' hr'
      obtain ⟨w, hw1, rfl⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype
        (Thalf.closedInterior_subset_affineSpan hr')
      have hw := (Thalf.affineCombination_mem_closedInterior_iff hw1).mp hr'
      have hsum : w 0 + w 1 + w 2 = 1 := by simpa [Fin.sum_univ_three] using hw1
      let w' : Fin 3 → ℝ := ![w 0 / 2, w 1 + w 0 / 2 + w 2 / 2, w 2 / 2]
      have hw'1 : ∑ i : Fin 3, w' i = 1 := by simp [w', Fin.sum_univ_three]; linarith
      have hr'_eq : Finset.univ.affineCombination ℝ asymBowtieRWG.triPlus.points w' =
          Finset.univ.affineCombination ℝ Thalf.points w := by
        rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1,
          Finset.affineCombination_eq_linear_combination _ _ _ hw'1]
        ext i
        change (∑ j : Fin 3, (w' j • asymBowtieRWG.triPlus.points j) i) =
          (∑ j : Fin 3, (w j • Thalf.points j) i)
        rw [asymBowtieRWG_triPlus_points]
        fin_cases i <;>
          simp [w', Thalf, q0, q1, q2, Fin.sum_univ_three] <;> ring
      rw [← hr'_eq]
      exact (asymBowtieRWG.triPlus.affineCombination_mem_closedInterior_iff hw'1).mpr
        (fun i ↦ by fin_cases i <;> simp [w'] <;> constructor <;>
          linarith [hsum, (hw 0).1, (hw 1).1, (hw 2).1])
    have hThalf_low : ∀ r' ∈ Thalf.closedInterior, (1 / 2 : ℝ) ≤ (asymBowtieRWG.eval r') 0 := by
      intro r' hr'
      rw [asymBowtieRWG.eval_of_mem_triPlus (hThalf_sub hr'), PiLp.smul_apply, smul_eq_mul,
        asymBowtieRWG_edgeLength, asymBowtieRWG_areaPlus]
      have hfp0 : asymBowtieRWG.freePlus 0 = -1000 := by rw [asymBowtieRWG_freePlus]; simp
      simp only [PiLp.sub_apply, hfp0]
      obtain ⟨w, hw1, rfl⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype
        (Thalf.closedInterior_subset_affineSpan hr')
      have hw := (Thalf.affineCombination_mem_closedInterior_iff hw1).mp hr'
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1]
      change 1 / 2 ≤ (1 / 1000) / (2 * (1 / 2)) *
        ((∑ i : Fin 3, (w i • Thalf.points i) 0) - -1000)
      simp only [Fin.sum_univ_three, Thalf, q0, q1, q2]
      simp
      linarith [(hw 0).2]
    have hvol_half : Thalf.volume = 1 / 8 := by
      have h := rightTri3_volume hInd
        (by simp [q0, q1, q2, EuclideanSpace.inner_eq_star_dotProduct])
        (by norm_num : (0 : ℝ) ≤ 500) (by norm_num : (0 : ℝ) ≤ 1 / 2000)
        (by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [q0, q1])
        (by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [q1, q2])
      change Thalf.volume = (2 : ℝ)⁻¹ * 500 * (1 / 2000) at h
      linarith
    have hInt_half : IntegrableOn (fun r' ↦ (asymBowtieRWG.eval r') 0)
        Thalf.closedInterior μHE[2] := hInt_real.mono_set (hThalf_sub.trans Set.subset_union_left)
    have hmono1 : (1 / 16 : ℝ) ≤
        ∫ r' in Thalf.closedInterior, (asymBowtieRWG.eval r') 0 ∂μHE[2] := by
      have hconst : (1 / 16 : ℝ) = ∫ _ in Thalf.closedInterior, (1 / 2 : ℝ) ∂μHE[2] := by
        rw [setIntegral_const, smul_eq_mul,
          ← Affine.Simplex.volume_eq_euclideanHausdorffMeasure_real_closedInterior, hvol_half]
        norm_num
      rw [hconst]
      exact setIntegral_mono_on (integrableOn_const (ltTop Thalf).ne)
        hInt_half Thalf.measurableSet_closedInterior hThalf_low
    have hmono2 : ∫ r' in Thalf.closedInterior, (asymBowtieRWG.eval r') 0 ∂μHE[2] ≤
        ∫ r' in S, (asymBowtieRWG.eval r') 0 ∂μHE[2] :=
      setIntegral_mono_set hInt_real (Filter.Eventually.of_forall heval0_nonneg)
        (ae_of_all _ fun _ hx ↦ Set.mem_union_left _ (hThalf_sub hx))
    rw [hcoord0]
    linarith
  refine ⟨hrad0_re, ?_⟩
  intro h
  have h0 := congrArg (· (0 : Fin 3)) h
  set I := radiationIntegral 1 rHat S J
  have hcross0 : cross3 (toC3 rHat) (cross3 (toC3 rHat) I) 0 = -I 0 := by
    simp [rHat]
  simp only [literalScatteredFarField_def, scatteredFarField_def, Pi.smul_apply, smul_eq_mul,
    Complex.ofReal_one, mul_one] at h0
  rw [hcross0] at h0
  have hI0_ne : I 0 ≠ 0 := fun hzero ↦ by
    rw [hzero, Complex.zero_re] at hrad0_re
    exact lt_irrefl 0 hrad0_re
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hden_ne : (4 * (Real.pi : ℂ) * ((Real.pi / 4 : ℝ) : ℂ)) ≠ 0 := by
    push_cast
    exact mul_ne_zero (mul_ne_zero (by norm_num) hpi_ne) (div_ne_zero hpi_ne (by norm_num))
  have hexp_eq : Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) := by
    have hfac_ne : Complex.I * (-I 0) ≠ 0 := mul_ne_zero Complex.I_ne_zero (neg_ne_zero.mpr hI0_ne)
    refine mul_right_cancel₀ (div_ne_zero hfac_ne hden_ne) ?_
    calc Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) *
          (Complex.I * (-I 0) / (4 * (Real.pi : ℂ) * ((Real.pi / 4 : ℝ) : ℂ)))
        = (Complex.I * Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) /
            (4 * (Real.pi : ℂ) * ((Real.pi / 4 : ℝ) : ℂ))) * (-I 0) := by ring
      _ = (Complex.I * (Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) /
            (4 * (Real.pi : ℂ) * ((Real.pi / 4 : ℝ) : ℂ)))) * (-I 0) := h0
      _ = Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) *
          (Complex.I * (-I 0) / (4 * (Real.pi : ℂ) * ((Real.pi / 4 : ℝ) : ℂ))) := by ring
  have him_eq := congrArg Complex.im hexp_eq
  rw [show Complex.I * ((Real.pi / 4 : ℝ) : ℂ) = (((Real.pi / 4 : ℝ) : ℂ)) * Complex.I by
      push_cast; ring,
    show -Complex.I * ((Real.pi / 4 : ℝ) : ℂ) = (((-(Real.pi / 4) : ℝ) : ℂ)) * Complex.I by
      push_cast; ring,
    Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I] at him_eq
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re,
    Real.sin_neg, Real.sin_pi_div_four] at him_eq
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- **Repaired `eq:efieldFF` (Eq. (22)) Consistency Theorem**:
with outgoing phase `Complex.exp (-Complex.I * k * r)`, `scatteredFarField` agrees identically
with `farFieldVector` (`eq:farfield`, Eq. (23)) and `farFieldPolarization`
(`eq:farfieldThetaPhi`, Eq. (24)). -/
theorem repaired_efieldFF_consistent (k η r : ℝ) (rHat : Point3) (eTau : Fin 3 → ℂ)
    (S : Set Point3) (J : Point3 → Fin 3 → ℂ) :
    scatteredFarField k η r rHat S J =
      (Complex.exp (-Complex.I * (k : ℂ) * (r : ℂ)) / (4 * (Real.pi : ℂ) * (r : ℂ))) •
        farFieldVector k η rHat S J ∧
    (dotProduct (toC3 rHat) (toC3 rHat) = 1 →
      dotProduct eTau (toC3 rHat) = 0 →
      farFieldPolarization k η rHat eTau S J =
        -(Complex.I * (k : ℂ) * (η : ℂ)) *
          dotProduct (star eTau) (radiationIntegral k rHat S J) ∧
      dotProduct (star eTau) (scatteredFarField k η r rHat S J) =
        (Complex.exp (-Complex.I * (k : ℂ) * (r : ℂ)) / (4 * (Real.pi : ℂ) * (r : ℂ))) *
          farFieldPolarization k η rHat eTau S J ∧
      dotProduct (star eTau) (scatteredFarField k η r rHat S J) =
        -(Complex.I * (k : ℂ) * (η : ℂ)) *
          (Complex.exp (-Complex.I * (k : ℂ) * (r : ℂ)) / (4 * (Real.pi : ℂ) * (r : ℂ))) *
          dotProduct (star eTau) (radiationIntegral k rHat S J)) := by
  refine ⟨scatteredFarField_eq_farFieldVector k η r rHat S J, fun hr he ↦ ?_⟩
  have hpol := farFieldPolarization_eq k η rHat eTau S J hr he
  have hdot : dotProduct (star eTau) (scatteredFarField k η r rHat S J) =
      (Complex.exp (-Complex.I * (k : ℂ) * (r : ℂ)) / (4 * (Real.pi : ℂ) * (r : ℂ))) *
        farFieldPolarization k η rHat eTau S J := by
    rw [scatteredFarField_eq_farFieldVector, dotProduct_smul, smul_eq_mul, farFieldPolarization_def]
  refine ⟨hpol, hdot, ?_⟩
  rw [hdot, hpol]
  ring

/-! ### Algorithm 2 Literal Edge-Complement Counterexample (`algo:partitioningAlgo`) -/

private lemma algo2_affineIndependent_yz {p0 p1 p2 : Point3}
    (h01_1 : (p1 -ᵥ p0) 1 ≠ 0) (h02_1 : (p2 -ᵥ p0) 1 = 0) (h02_2 : (p2 -ᵥ p0) 2 ≠ 0) :
    AffineIndependent ℝ ![p0, p1, p2] := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0, Fintype.linearIndependent_iff]
  intro g hg i
  have huniv : (Finset.univ : Finset { x : Fin 3 // x ≠ 0 }) =
      {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
  have h1 := congrArg (· (1 : Fin 3)) hg
  have h2 := congrArg (· (2 : Fin 3)) hg
  simp only [PiLp.zero_apply, huniv,
    Finset.sum_pair (by decide : (⟨1, by decide⟩ : { x : Fin 3 // x ≠ 0 }) ≠ ⟨2, by decide⟩),
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_zero, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one] at h1 h2
  rw [h02_1, mul_zero, add_zero] at h1
  have hg1 : g ⟨1, by decide⟩ = 0 := (mul_eq_zero.mp h1).resolve_right h01_1
  rw [hg1, zero_mul, zero_add] at h2
  have hg2 : g ⟨2, by decide⟩ = 0 := (mul_eq_zero.mp h2).resolve_right h02_2
  fin_cases i <;> assumption

private noncomputable def algo2BridgeTri : Tri3 :=
  ⟨![!₂[(0 : ℝ), 0, 1], !₂[(0 : ℝ), 1 / 1000, 0], !₂[(0 : ℝ), 0, 0]],
    algo2_affineIndependent_yz (by simp) (by simp) (by simp)⟩

private lemma algo2Bridge_inter_measure_zero :
    μHE[2] (asymBowtieRWG.triPlus.closedInterior ∩ algo2BridgeTri.closedInterior) = 0 := by
  let f : ℝ → Point3 := fun t ↦ !₂[0, t, 0]
  have hf : Isometry f := isometry_iff_dist_eq.mpr fun t₁ t₂ ↦ by
    rw [dist_eq_norm, Real.dist_eq]
    have hsq : ‖f t₁ - f t₂‖ ^ 2 = |t₁ - t₂| ^ 2 := by
      simp [f, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, sq_abs]
    nlinarith [norm_nonneg (f t₁ - f t₂), abs_nonneg (t₁ - t₂)]
  have hsub : asymBowtieRWG.triPlus.closedInterior ∩ algo2BridgeTri.closedInterior ⊆
      f '' Set.Icc 0 (1 / 1000) := by
    rintro x ⟨hxp, hxm⟩
    obtain ⟨wp, hwp1, rfl⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype
      (asymBowtieRWG.triPlus.closedInterior_subset_affineSpan hxp)
    obtain ⟨wm, hwm1, heq⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype
      (algo2BridgeTri.closedInterior_subset_affineSpan hxm)
    have hwm := (algo2BridgeTri.affineCombination_mem_closedInterior_iff hwm1).mp (heq ▸ hxm)
    have hcoord2 := congrArg (· (2 : Fin 3)) heq
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hwp1,
      Finset.affineCombination_eq_linear_combination _ _ _ hwm1] at hcoord2
    change (∑ i : Fin 3, (wp i • asymBowtieRWG.triPlus.points i) 2) =
        (∑ i : Fin 3, (wm i • algo2BridgeTri.points i) 2) at hcoord2
    simp only [Fin.sum_univ_three, asymBowtieRWG_triPlus_points, algo2BridgeTri,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, PiLp.smul_apply, smul_eq_mul,
      mul_zero, mul_one, zero_add] at hcoord2
    have hwm0 : wm 0 = 0 := by linarith [hcoord2]
    refine ⟨(1 / 1000 : ℝ) * wm 1, ⟨by have := (hwm 1).1; positivity,
      by have := (hwm 1).2; linarith⟩, ?_⟩
    rw [heq, Finset.affineCombination_eq_linear_combination _ _ _ hwm1]
    ext i
    change (f ((1 / 1000 : ℝ) * wm 1)) i = (∑ j : Fin 3, (wm j • algo2BridgeTri.points j) i)
    fin_cases i <;> simp [f, hwm0, algo2BridgeTri, Fin.sum_univ_three, mul_comm]
  have h1_lt : μHE[1] (f '' Set.Icc 0 (1 / 1000)) < ⊤ := by
    rw [hf.euclideanHausdorffMeasure_image,
      show (1 : ℕ) = Module.finrank ℝ ℝ from (Module.finrank_self ℝ).symm,
      InnerProductSpace.euclideanHausdorffMeasure_eq_volume, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  rcases Measure.euclideanHausdorffMeasure_zero_or_top (by decide : 1 < 2)
      (f '' Set.Icc 0 (1 / 1000)) with h0 | htop
  · exact measure_mono_null hsub h0
  · exact False.elim (h1_lt.ne htop)

/-- Auxiliary non-degenerate RWG bridge edge sharing `asymBowtieRWG.triPlus`. -/
noncomputable def algo2BridgeEdge : RWGElement where
  triPlus := asymBowtieRWG.triPlus
  triMinus := algo2BridgeTri
  edgeVert0 := !₂[(0 : ℝ), 0, 0]
  edgeVert1 := !₂[(0 : ℝ), 1 / 1000, 0]
  freePlus := !₂[(-1000 : ℝ), 0, 0]
  freeMinus := !₂[(0 : ℝ), 0, 1]
  triPlus_eq := asymBowtieRWG_triPlus_points
  triMinus_eq := rfl
  edge_ne := fun h ↦ by have h1 := congrArg (· (1 : Fin 3)) h; simp at h1
  areaPlus_pos := Affine.Simplex.volume_pos asymBowtieRWG.triPlus
  areaMinus_pos := Affine.Simplex.volume_pos algo2BridgeTri
  inter_measure_zero := algo2Bridge_inter_measure_zero

/-- Non-degenerate 3-edge, 5-triangle RWG mesh witnessing Algorithm 2's missing cross-term when
edges are split by literal set complement rather than supporting triangle pairs. -/
noncomputable def algo2CounterMesh : RWGMesh 3 5 where
  triangles := ![asymBowtieRWG.triPlus, asymBowtieRWG.triMinus, algo2BridgeTri,
    (translateRWG !₂[(0 : ℝ), 1, 0] asymBowtieRWG).triPlus,
    (translateRWG !₂[(0 : ℝ), 1, 0] asymBowtieRWG).triMinus]
  edges := ![algo2BridgeEdge, translateRWG !₂[(0 : ℝ), 1, 0] asymBowtieRWG, asymBowtieRWG]
  plusTri := ![0, 3, 0]
  minusTri := ![2, 4, 1]
  triPlus_eq m := by fin_cases m <;> rfl
  triMinus_eq m := by fin_cases m <;> rfl
  plus_ne_minus m := by fin_cases m <;> decide

private theorem algo2CounterMesh_plusTri (m : Fin 3) :
    algo2CounterMesh.plusTri m = ![0, 3, 0] m := by
  rw [algo2CounterMesh]

private theorem algo2CounterMesh_minusTri (m : Fin 3) :
    algo2CounterMesh.minusTri m = ![2, 4, 1] m := by
  rw [algo2CounterMesh]

/-- Two-subdomain partition of `algo2CounterMesh`: subdomain `0` has `{edge 0, edge 1}`
and subdomain `1` has `{edge 2}`, sharing triangle `0`. -/
def algo2CounterPart : SubdomainPartition algo2CounterMesh 2 where
  numEdges
    | 0 => 2
    | 1 => 1
  edgeIdx
    | 0 => ⟨![0, 1], fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩
    | 1 => ⟨![2], fun a b _ ↦ Subsingleton.elim a b⟩
  edge_disjoint {i j} a b h := by
    dsimp at h
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
      first | rfl | exact absurd h (by decide)
  edge_cover m := by
    fin_cases m
    · exact ⟨0, 0, rfl⟩
    · exact ⟨0, 1, rfl⟩
    · exact ⟨1, 0, rfl⟩

private theorem algo2CounterMesh_edges (m : Fin 3) :
    algo2CounterMesh.edges m =
      ![algo2BridgeEdge, translateRWG !₂[(0 : ℝ), 1, 0] asymBowtieRWG, asymBowtieRWG] m := by
  rw [algo2CounterMesh]

/-- Subdomain `0` edge count of `algo2CounterPart`. -/
theorem algo2CounterPart_numEdges_zero : algo2CounterPart.numEdges 0 = 2 := by
  rw [algo2CounterPart]

/-- Subdomain `1` edge count of `algo2CounterPart`. -/
theorem algo2CounterPart_numEdges_one : algo2CounterPart.numEdges 1 = 1 := by
  rw [algo2CounterPart]

private lemma algo2CounterPart_edgeIdx_zero (a : Fin (algo2CounterPart.numEdges 0)) :
    algo2CounterPart.edgeIdx 0 a = if a.val = 0 then 0 else 1 := by
  rcases a with ⟨va, hva⟩
  have hva' : va < 2 := algo2CounterPart_numEdges_zero ▸ hva
  interval_cases va <;> rfl

private lemma algo2CounterPart_edgeIdx_one (b : Fin (algo2CounterPart.numEdges 1)) :
    algo2CounterPart.edgeIdx 1 b = 2 := by
  rcases b with ⟨vb, hvb⟩
  have hvb' : vb < 1 := algo2CounterPart_numEdges_one ▸ hvb
  interval_cases vb
  rfl

private lemma translateRWG_add''' (d₁ d₂ : Point3) (e : RWGElement) :
    translateRWG d₁ (translateRWG d₂ e) = translateRWG (d₁ + d₂) e := by
  ext i <;> simp [add_assoc]

/-- **Counterexample to Literal Edge-Complement Splitting in Algorithm 2 (`algo:partitioningAlgo`,
lines 481–488)**: on `algo2CounterMesh` and `algo2CounterPart`, edge `0` of subdomain `0` shares
triangle `0` with subdomain `1`, so `ℐ = {0} ⊂neq Fin 2` and `𝒥 = {0} = Fin 1`. At `(a = 1, b = 0)`,
literal edge-complement splitting yields `0`, whereas the true impedance entry is strictly nonzero
(`Im < -1 / 10000`), while `sharedTriPairBlock + regularTriPairBlock` matches `submatrixBlock`
identically. -/
theorem errata_algo2_literal_complement_counterexample :
    let a0 : Fin (algo2CounterPart.numEdges 0) :=
      ⟨0, by rw [algo2CounterPart_numEdges_zero]; decide⟩
    let a1 : Fin (algo2CounterPart.numEdges 0) :=
      ⟨1, by rw [algo2CounterPart_numEdges_zero]; decide⟩
    let b0 : Fin (algo2CounterPart.numEdges 1) :=
      ⟨0, by rw [algo2CounterPart_numEdges_one]; decide⟩
    algo2CounterPart.triSet 0 ∩ algo2CounterPart.triSet 1 = {0} ∧
      literalAlgo2SharedEdges algo2CounterPart 0 1 = {a0} ∧
      literalAlgo2SharedEdges algo2CounterPart 1 0 = {b0} ∧
      (literalAlgo2SharedBlock algo2CounterMesh algo2CounterPart (1 / 10000) 1 0 1 +
          literalAlgo2RegularBlock algo2CounterMesh algo2CounterPart (1 / 10000) 1 0 1) a1 b0 =
        0 ∧
      (algo2CounterPart.submatrixBlock
        (algo2CounterMesh.impedanceMatrix (1 / 10000) 1) 0 1 a1 b0).im < -1 / 10000 ∧
      literalAlgo2SharedBlock algo2CounterMesh algo2CounterPart (1 / 10000) 1 0 1 +
          literalAlgo2RegularBlock algo2CounterMesh algo2CounterPart (1 / 10000) 1 0 1 ≠
        algo2CounterPart.submatrixBlock
          (algo2CounterMesh.impedanceMatrix (1 / 10000) 1) 0 1 ∧
      sharedTriPairBlock algo2CounterMesh algo2CounterPart (1 / 10000) 1 0 1 +
          regularTriPairBlock algo2CounterMesh algo2CounterPart (1 / 10000) 1 0 1 =
        algo2CounterPart.submatrixBlock
          (algo2CounterMesh.impedanceMatrix (1 / 10000) 1) 0 1 := by
  intro a0 a1 b0
  have hshared : algo2CounterPart.triSet 0 ∩ algo2CounterPart.triSet 1 = {0} := by
    ext t
    simp only [Finset.mem_inter, SubdomainPartition.triSet_def,
      SubdomainPartition.plusTriSet_def, SubdomainPartition.minusTriSet_def,
      Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton,
      algo2CounterPart, algo2CounterMesh]
    fin_cases t <;> decide
  have hI : literalAlgo2SharedEdges algo2CounterPart 0 1 = {a0} := by
    ext a
    rw [mem_literalAlgo2SharedEdges, hshared]
    simp only [Finset.mem_singleton, algo2CounterPart_edgeIdx_zero, algo2CounterMesh_plusTri,
      algo2CounterMesh_minusTri, Fin.ext_iff]
    rcases a with ⟨va, hva⟩
    have hva' : va < 2 := algo2CounterPart_numEdges_zero ▸ hva
    interval_cases va <;> simp [a0]
  have hJ : literalAlgo2SharedEdges algo2CounterPart 1 0 = {b0} := by
    ext b
    rw [mem_literalAlgo2SharedEdges, Finset.inter_comm, hshared]
    simp only [Finset.mem_singleton, algo2CounterPart_edgeIdx_one, algo2CounterMesh_plusTri,
      algo2CounterMesh_minusTri, Fin.ext_iff]
    rcases b with ⟨vb, hvb⟩
    have hvb' : vb < 1 := algo2CounterPart_numEdges_one ▸ hvb
    interval_cases vb
    simp [b0]
  have haNot : a1 ∉ literalAlgo2SharedEdges algo2CounterPart 0 1 := by
    rw [hI, Finset.mem_singleton, Fin.ext_iff]
    simp [a1, a0]
  have hbIn : b0 ∈ literalAlgo2SharedEdges algo2CounterPart 1 0 := by
    rw [hJ, Finset.mem_singleton]
  have he01 :
      algo2CounterMesh.edges (algo2CounterPart.edgeIdx 0 a1) =
        translateRWG !₂[(0 : ℝ), 1, 0] asymBowtieRWG := by
    rw [algo2CounterPart_edgeIdx_zero, algo2CounterMesh_edges]
    simp [a1]
  have he10 : algo2CounterMesh.edges (algo2CounterPart.edgeIdx 1 b0) = asymBowtieRWG := by
    rw [algo2CounterPart_edgeIdx_one, algo2CounterMesh_edges]
    rfl
  have him :
      (algo2CounterPart.submatrixBlock
        (algo2CounterMesh.impedanceMatrix (1 / 10000) 1) 0 1 a1 b0).im < -1 / 10000 := by
    simp only [SubdomainPartition.submatrixBlock_apply, RWGMesh.impedanceMatrix_apply, he01, he10]
    have htr : efieImpedance (1 / 10000) 1
        (translateRWG !₂[(0 : ℝ), 1, 0] asymBowtieRWG) asymBowtieRWG =
        efieImpedance (1 / 10000) 1
          (translateRWG !₂[10000, 3 / 2, 0] asymBowtieRWG)
          (translateRWG !₂[10000, 1 / 2, 0] asymBowtieRWG) := by
      have hd : (!₂[(10000 : ℝ), 3 / 2, 0] : Point3) = !₂[10000, 1 / 2, 0] + !₂[0, 1, 0] := by
        ext k; fin_cases k <;> norm_num
      rw [hd, ← translateRWG_add''', efieImpedance_translate]
    rw [htr]
    exact asymBowtie_z9_1_im_lt
  have hne : efieImpedance (1 / 10000) 1
      (algo2CounterMesh.edges (algo2CounterPart.edgeIdx 0 a1))
      (algo2CounterMesh.edges (algo2CounterPart.edgeIdx 1 b0)) ≠ 0 := by
    intro h0
    have him0 : (efieImpedance (1 / 10000) 1
        (algo2CounterMesh.edges (algo2CounterPart.edgeIdx 0 a1))
        (algo2CounterMesh.edges (algo2CounterPart.edgeIdx 1 b0))).im = 0 := by
      rw [h0]; simp
    have him' : (efieImpedance (1 / 10000) 1
        (algo2CounterMesh.edges (algo2CounterPart.edgeIdx 0 a1))
        (algo2CounterMesh.edges (algo2CounterPart.edgeIdx 1 b0))).im < -1 / 10000 := by
      simpa only [SubdomainPartition.submatrixBlock_apply, RWGMesh.impedanceMatrix_apply] using him
    linarith
  obtain ⟨hzero, hneq⟩ :=
    literalAlgo2_missing_cross_entry algo2CounterMesh algo2CounterPart (1 / 10000) 1 0 1
      (Or.inl ⟨haNot, hbIn⟩)
  exact ⟨hshared, hI, hJ, hzero, him, hneq hne,
    sharedTriPairBlock_add_regularTriPairBlock algo2CounterMesh algo2CounterPart (1 / 10000) 1 0 1⟩

/-! ### Joint Intended-Domain Non-Vacuity Theorem -/

private theorem zPart_eq_fromBlocks_bowtie (k η : ℝ) (Nx Ny : ℕ) :
    Matrix.reindex (arrayEdgeSplitEquiv bowtieArrayMesh Nx Ny)
        (arrayEdgeSplitEquiv bowtieArrayMesh Nx Ny)
        (bowtieArrayMesh.ZPart k η Nx Ny) =
      Matrix.fromBlocks (bowtieArrayMesh.blockA k η Nx Ny)
        (bowtieArrayMesh.blockB k η Nx Ny)ᵀ
        (bowtieArrayMesh.blockB k η Nx Ny)
        (bowtieArrayMesh.blockCMatrix k η Nx Ny) :=
  ZPart_eq_fromBlocks bowtieArrayMesh k η Nx Ny

private theorem zPart_eq_fromBlocks_asym (k η : ℝ) (Nx Ny : ℕ) :
    Matrix.reindex (arrayEdgeSplitEquiv asymArrayMesh Nx Ny)
        (arrayEdgeSplitEquiv asymArrayMesh Nx Ny)
        (asymArrayMesh.ZPart k η Nx Ny) =
      Matrix.fromBlocks (asymArrayMesh.blockA k η Nx Ny)
        (asymArrayMesh.blockB k η Nx Ny)ᵀ
        (asymArrayMesh.blockB k η Nx Ny)
        (asymArrayMesh.blockCMatrix k η Nx Ny) :=
  ZPart_eq_fromBlocks asymArrayMesh k η Nx Ny

private theorem blockToeplitz_all (arr : NineComponentArrayMesh) (k η : ℝ) (Nx Ny : ℕ) :
    Matrix.IsBlockToeplitz (arr.blockA k η Nx Ny) ∧
      (∀ r₁ r₂ : Fin Ny, Matrix.IsBlockToeplitz (arr.blockAInner k η Nx Ny r₁ r₂)) ∧
      Matrix.IsBlockToeplitz (arr.blockB1 k η Nx Ny) ∧
      Matrix.IsBlockToeplitz (arr.blockB2 k η Nx Ny) ∧
      (∀ j : Fin Ny, Matrix.IsBlockToeplitz (arr.blockB3Panel k η Nx Ny j)) ∧
      (∀ j : Fin Ny, Matrix.IsBlockToeplitz (arr.blockB4Panel k η Nx Ny j)) ∧
      Matrix.IsBlockToeplitz (arr.blockC k η Nx Ny 0 0) ∧
      Matrix.IsBlockToeplitz (arr.blockC k η Nx Ny 1 0) ∧
      Matrix.IsBlockToeplitz (arr.blockC k η Nx Ny 1 1) ∧
      Matrix.IsBlockToeplitz (arr.blockC k η Nx Ny 2 2) ∧
      Matrix.IsBlockToeplitz (arr.blockC k η Nx Ny 3 2) ∧
      Matrix.IsBlockToeplitz (arr.blockC k η Nx Ny 3 3) :=
  ⟨isBlockToeplitz_blockA arr k η Nx Ny,
   isBlockToeplitz_blockAInner arr k η Nx Ny,
   isBlockToeplitz_blockB1 arr k η Nx Ny,
   isBlockToeplitz_blockB2 arr k η Nx Ny,
   isBlockToeplitz_blockB3Panel arr k η Nx Ny,
   isBlockToeplitz_blockB4Panel arr k η Nx Ny,
   isBlockToeplitz_C11 arr k η Nx Ny, isBlockToeplitz_C21 arr k η Nx Ny,
   isBlockToeplitz_C22 arr k η Nx Ny, isBlockToeplitz_C33 arr k η Nx Ny,
   isBlockToeplitz_C43 arr k η Nx Ny, isBlockToeplitz_C44 arr k η Nx Ny⟩

/-- **Joint Intended-Domain Non-Vacuity Theorem**:
simultaneously verifies on `bowtieArrayMesh` (`2 × 2` and `4 × 6` arrays) and `asymArrayMesh`
(`2 × 2` array) positive component edge counts, `ZPart_eq_fromBlocks`, two-level
`Matrix.IsBlockToeplitz` structure of `blockA`, `Matrix.IsBlockToeplitz` structure of
`blockB1`–`blockB4` and `C_{11}, C_{21}, C_{22}, C_{33}, C_{43}, C_{44}`, and lossless
`SparseADMStorage.ofMesh` reconstruction with `memTotal < memSemiSparse < memFull`. -/
theorem intendedDomain_joint_witness (k η : ℝ) :
    (∀ c : Fin 9, 0 < bowtieArrayMesh.numEdges c) ∧
      totalParts 2 2 = 16 ∧ totalParts 4 6 = 48 ∧
      (Matrix.reindex (arrayEdgeSplitEquiv bowtieArrayMesh 2 2)
          (arrayEdgeSplitEquiv bowtieArrayMesh 2 2) (bowtieArrayMesh.ZPart k η 2 2) =
        Matrix.fromBlocks (bowtieArrayMesh.blockA k η 2 2) (bowtieArrayMesh.blockB k η 2 2)ᵀ
          (bowtieArrayMesh.blockB k η 2 2) (bowtieArrayMesh.blockCMatrix k η 2 2)) ∧
      (Matrix.reindex (arrayEdgeSplitEquiv bowtieArrayMesh 4 6)
          (arrayEdgeSplitEquiv bowtieArrayMesh 4 6) (bowtieArrayMesh.ZPart k η 4 6) =
        Matrix.fromBlocks (bowtieArrayMesh.blockA k η 4 6) (bowtieArrayMesh.blockB k η 4 6)ᵀ
          (bowtieArrayMesh.blockB k η 4 6) (bowtieArrayMesh.blockCMatrix k η 4 6)) ∧
      (Matrix.reindex (arrayEdgeSplitEquiv asymArrayMesh 2 2)
          (arrayEdgeSplitEquiv asymArrayMesh 2 2) (asymArrayMesh.ZPart k η 2 2) =
        Matrix.fromBlocks (asymArrayMesh.blockA k η 2 2) (asymArrayMesh.blockB k η 2 2)ᵀ
          (asymArrayMesh.blockB k η 2 2) (asymArrayMesh.blockCMatrix k η 2 2)) ∧
      (Matrix.IsBlockToeplitz (bowtieArrayMesh.blockA k η 2 2) ∧
        (∀ r₁ r₂ : Fin 2, Matrix.IsBlockToeplitz (bowtieArrayMesh.blockAInner k η 2 2 r₁ r₂)) ∧
        Matrix.IsBlockToeplitz (bowtieArrayMesh.blockB1 k η 2 2) ∧
        Matrix.IsBlockToeplitz (bowtieArrayMesh.blockB2 k η 2 2) ∧
        (∀ j : Fin 2, Matrix.IsBlockToeplitz (bowtieArrayMesh.blockB3Panel k η 2 2 j)) ∧
        (∀ j : Fin 2, Matrix.IsBlockToeplitz (bowtieArrayMesh.blockB4Panel k η 2 2 j)) ∧
        Matrix.IsBlockToeplitz (bowtieArrayMesh.blockC k η 2 2 0 0) ∧
        Matrix.IsBlockToeplitz (bowtieArrayMesh.blockC k η 2 2 1 0) ∧
        Matrix.IsBlockToeplitz (bowtieArrayMesh.blockC k η 2 2 1 1) ∧
        Matrix.IsBlockToeplitz (bowtieArrayMesh.blockC k η 2 2 2 2) ∧
        Matrix.IsBlockToeplitz (bowtieArrayMesh.blockC k η 2 2 3 2) ∧
        Matrix.IsBlockToeplitz (bowtieArrayMesh.blockC k η 2 2 3 3)) ∧
      (Matrix.IsBlockToeplitz (bowtieArrayMesh.blockA k η 4 6) ∧
        (∀ r₁ r₂ : Fin 6, Matrix.IsBlockToeplitz (bowtieArrayMesh.blockAInner k η 4 6 r₁ r₂)) ∧
        Matrix.IsBlockToeplitz (bowtieArrayMesh.blockB1 k η 4 6) ∧
        Matrix.IsBlockToeplitz (bowtieArrayMesh.blockB2 k η 4 6) ∧
        (∀ j : Fin 6, Matrix.IsBlockToeplitz (bowtieArrayMesh.blockB3Panel k η 4 6 j)) ∧
        (∀ j : Fin 6, Matrix.IsBlockToeplitz (bowtieArrayMesh.blockB4Panel k η 4 6 j)) ∧
        Matrix.IsBlockToeplitz (bowtieArrayMesh.blockC k η 4 6 0 0) ∧
        Matrix.IsBlockToeplitz (bowtieArrayMesh.blockC k η 4 6 1 0) ∧
        Matrix.IsBlockToeplitz (bowtieArrayMesh.blockC k η 4 6 1 1) ∧
        Matrix.IsBlockToeplitz (bowtieArrayMesh.blockC k η 4 6 2 2) ∧
        Matrix.IsBlockToeplitz (bowtieArrayMesh.blockC k η 4 6 3 2) ∧
        Matrix.IsBlockToeplitz (bowtieArrayMesh.blockC k η 4 6 3 3)) ∧
      ((SparseADMStorage.ofMesh asymArrayMesh k η 2 2).reconstructZPart =
          asymArrayMesh.ZPart k η 2 2 ∧
        (SparseADMStorage.ofMesh bowtieArrayMesh k η 2 2).reconstructZPart =
          bowtieArrayMesh.ZPart k η 2 2 ∧
        (SparseADMStorage.ofMesh bowtieArrayMesh k η 2 2).entryCount =
          memTotal 2 2 bowtieArrayMesh.numEdges ∧
        memTotal 2 2 bowtieArrayMesh.numEdges < memSemiSparse 2 2 bowtieArrayMesh.numEdges ∧
        memSemiSparse 2 2 bowtieArrayMesh.numEdges < memFull 2 2 bowtieArrayMesh.numEdges ∧
        memTotal 2 2 bowtieArrayMesh.numEdges < memFull 2 2 bowtieArrayMesh.numEdges) ∧
      ((SparseADMStorage.ofMesh bowtieArrayMesh k η 4 6).reconstructZPart =
          bowtieArrayMesh.ZPart k η 4 6 ∧
        (SparseADMStorage.ofMesh bowtieArrayMesh k η 4 6).entryCount =
          memTotal 4 6 bowtieArrayMesh.numEdges ∧ memTotal 4 6 bowtieArrayMesh.numEdges = 531 ∧
        memSemiSparse 4 6 bowtieArrayMesh.numEdges = 1248 ∧
        memFull 4 6 bowtieArrayMesh.numEdges = 2304 ∧
        memTotal 4 6 bowtieArrayMesh.numEdges < memSemiSparse 4 6 bowtieArrayMesh.numEdges ∧
        memSemiSparse 4 6 bowtieArrayMesh.numEdges < memFull 4 6 bowtieArrayMesh.numEdges ∧
        memTotal 4 6 bowtieArrayMesh.numEdges < memFull 4 6 bowtieArrayMesh.numEdges) := by
  have ha22 := asymArrayMesh_reconstructZPart_eq k η 2 2 (by decide) (by decide)
  have h22 := bowtieArrayMesh_reconstructZPart_eq k η 2 2 (by decide) (by decide)
  have h46 := bowtieArrayMesh_reconstructZPart_eq k η 4 6 (by decide) (by decide)
  refine ⟨fun c ↦ by fin_cases c <;> decide, rfl, rfl,
    zPart_eq_fromBlocks_bowtie k η 2 2, zPart_eq_fromBlocks_bowtie k η 4 6,
    zPart_eq_fromBlocks_asym k η 2 2,
    blockToeplitz_all bowtieArrayMesh k η 2 2, blockToeplitz_all bowtieArrayMesh k η 4 6,
    ⟨ha22.1, h22.1, h22.2, by decide, by decide, by decide⟩,
    ⟨h46.1, h46.2, rfl, rfl, rfl, by decide, by decide, by decide⟩⟩

end Papers.arxiv_2506_04710

end
