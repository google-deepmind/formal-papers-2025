module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toshihiro Yada, Ryotaro Suzuki, Yosuke
   Mitsuhashi, Nobuyuki Yoshioka, "Non-Haar random circuits form unitary designs as fast as Haar
   random circuits", arXiv:2504.07390, https://arxiv.org/abs/2504.07390, DOI:
   https://doi.org/10.1103/q172-8cmt. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07390.PatchworkCircuit
public import Papers.arxiv_2504_07390.UniversalGateGap
import Papers.arxiv_2504_07390.BHHBridge
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Concrete Non-Degenerate Witnesses (`arXiv:2504.07390`)

This file constructs concrete, non-degenerate qubit-circuit witnesses (`d = 2`, `t = 1`, system
sizes `N = 2, 3, 4, 6`) jointly inhabiting every headline theorem of the formalization:

* `nonHaarTwoQubitMix` (`1/2`-Haar + `1/2`-identity, gap `1 / 2`) and
  `nonHaarTwoQubitThreeQuarterMix` (`3/4`-Haar + `1/4`-identity, gap `3 / 4`): strictly non-Haar
  two-qubit unitary ensembles on `U(4)`.
* `spectralGap_local1DHaarEnsemble_three_two_one`: exact spectral gap `1 / 2` for the 3-qubit
  1D local Haar random circuit at `t = 1`.
* `spectralGap_brickworkHaarEnsemble_two_two_one`: exact spectral gap `1` for the 4-qubit
  1D brickwork Haar random circuit at `t = 1`.
* Joint non-vacuity witnesses for Lemma 1, Proposition 1, Theorem 1, Proposition 2, Theorem 2,
  Brandão–Harrow–Horodecki Lemma 4 (both relative-error and additive-error/diamond-norm),
  universal gate spectral-gap characterization (`UniversalGateGap`), and time-varying-layer /
  time-varying-block patchwork circuit depth-scaling theorems.
-/

public section

open Matrix MeasureTheory
open scoped MeasureTheory

namespace Papers.arxiv_2504_07390

section NonHaarTwoQubitWitness

private lemma opNormMat_starProjection_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} (hP : IsStarProjection P) (hP0 : P ≠ 0) :
    opNormMat P = 1 := by
  have hsq : opNormMat P ^ 2 = opNormMat P := by
    rw [← opNormMat_conjTranspose_mul_self, ← Matrix.star_eq_conjTranspose,
      hP.isSelfAdjoint.star_eq, hP.isIdempotentElem.eq]
  have hne : opNormMat P ≠ 0 := mt (opNormMat_eq_zero_iff P).mp hP0
  exact mul_right_cancel₀ hne (by linear_combination hsq)

private lemma real_log_two_lt_one : Real.log 2 < 1 := by
  have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  calc
    Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) h2
    _ = 1 := Real.log_exp 1

private lemma neg_log_one_fourth_lt_two : -Real.log (1 / 4 : ℝ) < 2 := by
  have h : -Real.log (1 / 4 : ℝ) = 2 * Real.log 2 := by
    rw [show (1 / 4 : ℝ) = ((2 : ℝ) ^ (2 : ℕ))⁻¹ by norm_num, Real.log_inv, Real.log_pow]
    ring
  linarith [real_log_two_lt_one]

/-- Concrete strictly non-Haar two-qubit gate ensemble on `U(4)`: with probability `1 / 2` draw a
Haar-random two-qubit unitary, and with probability `1 / 2` apply the identity gate. -/
noncomputable def nonHaarTwoQubitMix :
    Measure (Matrix.unitaryGroup (Fin 2 → Fin 2) ℂ) :=
  ENNReal.ofReal (1 / 2) • haarProbUnitary (Fin 2 → Fin 2) +
    ENNReal.ofReal (1 / 2) • Measure.dirac 1

lemma isProbabilityMeasure_nonHaarTwoQubitMix :
    IsProbabilityMeasure nonHaarTwoQubitMix := by
  have hhaar : IsProbabilityMeasure (haarProbUnitary (Fin 2 → Fin 2)) :=
    haarProbUnitary_isProbabilityMeasure
  refine ⟨?_⟩
  simp only [nonHaarTwoQubitMix, add_apply, smul_apply, smul_eq_mul, hhaar.measure_univ,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

lemma momentOp_nonHaarTwoQubitMix_one :
    momentOp nonHaarTwoQubitMix 1 =
      ((1 / 2 : ℝ) : ℂ) • haarMomentOp (Fin 2 → Fin 2) 1 +
        ((1 / 2 : ℝ) : ℂ) • (1 : Matrix _ _ ℂ) := by
  have hhaar : IsProbabilityMeasure (haarProbUnitary (Fin 2 → Fin 2)) :=
    haarProbUnitary_isProbabilityMeasure
  have hfin1 : IsFiniteMeasure (ENNReal.ofReal (1 / 2) • haarProbUnitary (Fin 2 → Fin 2)) :=
    ⟨by simp [hhaar.measure_univ]⟩
  have hfin2 : IsFiniteMeasure
      (ENNReal.ofReal (1 / 2) • Measure.dirac (1 : Matrix.unitaryGroup (Fin 2 → Fin 2) ℂ)) :=
    ⟨by simp [Measure.dirac_apply' _ MeasurableSet.univ]⟩
  rw [nonHaarTwoQubitMix, momentOp_add, momentOp_smul, momentOp_smul,
    ← haarMomentOp_eq_momentOp, momentOp_dirac_one, ENNReal.toReal_ofReal (by norm_num)]

lemma residualOp_nonHaarTwoQubitMix_one :
    residualOp nonHaarTwoQubitMix 1 =
      ((1 / 2 : ℝ) : ℂ) • ((1 : Matrix _ _ ℂ) - haarMomentOp (Fin 2 → Fin 2) 1) := by
  ext p q
  simp only [residualOp_eq, momentOp_nonHaarTwoQubitMix_one, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- The concrete two-qubit mixture `nonHaarTwoQubitMix` has exact `t = 1` spectral gap `1 / 2`. -/
theorem spectralGap_nonHaarTwoQubitMix_one :
    spectralGap nonHaarTwoQubitMix 1 = 1 / 2 := by
  let P := haarMomentOp (Fin 2 → Fin 2) 1
  have hP : IsStarProjection P := haarMomentOp_isStarProjection 1
  have hQ : IsStarProjection ((1 : Matrix _ _ ℂ) - P) := by
    refine ⟨?_, ?_⟩
    · change ((1 : Matrix _ _ ℂ) - P) * ((1 : Matrix _ _ ℂ) - P) = 1 - P
      simp only [mul_sub, sub_mul, one_mul, mul_one, hP.isIdempotentElem.eq]
      abel
    · change ((1 : Matrix _ _ ℂ) - P)ᴴ = 1 - P
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, haarMomentOp_conjTranspose 1]
  have hQ_ne : (1 : Matrix _ _ ℂ) - P ≠ 0 := by
    intro h0
    let a : Fin 1 → Fin 2 → Fin 2 := fun _ _ ↦ 0
    let b : Fin 1 → Fin 2 → Fin 2 := fun _ _ ↦ 1
    have hab : a ≠ b := fun h ↦ by
      have := congrFun (congrFun h 0) 0
      simp [a, b] at this
    have hent := congrFun (congrFun h0 (a, b)) (a, b)
    have hPab : P (a, b) (a, b) = 0 := by
      dsimp only [P]
      rw [haarMomentOp_one_apply]
      simp [hab]
    simp [hPab] at hent
  have hnorm : opNormMat ((1 : Matrix _ _ ℂ) - P) = 1 :=
    opNormMat_starProjection_eq_one hQ hQ_ne
  rw [spectralGap_eq, residualOp_nonHaarTwoQubitMix_one, opNormMat_real_smul, hnorm]
  norm_num

/-- `nonHaarTwoQubitMix` is genuinely non-Haar. -/
theorem nonHaarTwoQubitMix_ne_haar :
    nonHaarTwoQubitMix ≠ haarProbUnitary (Fin 2 → Fin 2) := by
  intro heq
  have h1 := spectralGap_nonHaarTwoQubitMix_one
  rw [heq, spectralGap_haar] at h1
  norm_num at h1

end NonHaarTwoQubitWitness

section ExactCircuitHaarGaps

private lemma depol1_conjTranspose {S : Type*} [Fintype S] [DecidableEq S] (d : ℕ) (A : Finset S) :
    (depol1 d A)ᴴ = depol1 d A := by
  ext ⟨a, b⟩ ⟨c, e⟩
  simp only [Matrix.conjTranspose_apply, depol1_apply]
  have hiff : ((∀ s ∈ A, c 0 s = e 0 s ∧ a 0 s = b 0 s) ∧
      (∀ s ∉ A, c 0 s = a 0 s ∧ e 0 s = b 0 s)) ↔
      ((∀ s ∈ A, a 0 s = b 0 s ∧ c 0 s = e 0 s) ∧
      (∀ s ∉ A, a 0 s = c 0 s ∧ b 0 s = e 0 s)) := by
    constructor <;> rintro ⟨h1, h2⟩
    · exact ⟨fun s hs ↦ ⟨(h1 s hs).2, (h1 s hs).1⟩,
        fun s hs ↦ ⟨(h2 s hs).1.symm, (h2 s hs).2.symm⟩⟩
    · exact ⟨fun s hs ↦ ⟨(h1 s hs).2, (h1 s hs).1⟩,
        fun s hs ↦ ⟨(h2 s hs).1.symm, (h2 s hs).2.symm⟩⟩
  split_ifs
  · simp
  · exact absurd (hiff.mp ‹_›) ‹_›
  · exact absurd (hiff.mpr ‹_›) ‹_›
  · simp

/-- Exact `t = 1` spectral gap of the 3-qubit 1D local Haar random circuit (`\Delta = 1 / 2`). -/
theorem spectralGap_local1DHaarEnsemble_three_two_one :
    spectralGap (local1DHaarEnsemble 3 2) 1 = 1 / 2 := by
  let A0 : Finset (Fin 3) := {0, 1}
  let A1 : Finset (Fin 3) := {1, 2}
  have him0 : Finset.univ.image (twoSiteEmb (N := 3) 0) = A0 := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, A0, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨j, rfl⟩
      fin_cases j
      · left; exact twoSiteEmb_zero (N := 3) 0
      · right; exact twoSiteEmb_one (N := 3) 0
    · rintro (rfl | rfl)
      · exact ⟨0, twoSiteEmb_zero (N := 3) 0⟩
      · exact ⟨1, twoSiteEmb_one (N := 3) 0⟩
  have him1 : Finset.univ.image (twoSiteEmb (N := 3) 1) = A1 := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, A1, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨j, rfl⟩
      fin_cases j
      · left; exact twoSiteEmb_zero (N := 3) 1
      · right; exact twoSiteEmb_one (N := 3) 1
    · rintro (rfl | rfl)
      · exact ⟨0, twoSiteEmb_zero (N := 3) 1⟩
      · exact ⟨1, twoSiteEmb_one (N := 3) 1⟩
  have hmom : momentOp (local1DHaarEnsemble 3 2) 1 =
      ((1 / 2 : ℝ) : ℂ) • depol1 2 A0 + ((1 / 2 : ℝ) : ℂ) • depol1 2 A1 := by
    rw [momentOp_local1DHaarEnsemble 1, Fin.sum_univ_two,
      momentOp_embedMeasure_haar_one (twoSiteEmb (N := 3) 0) (by decide),
      momentOp_embedMeasure_haar_one (twoSiteEmb (N := 3) 1) (by decide), him0, him1]
    norm_num
  set P0 := depol1 2 A0
  set P1 := depol1 2 A1
  set P := depol1 2 (Finset.univ : Finset (Fin 3))
  have hP_eq : haarMomentOp (Fin 3 → Fin 2) 1 = P := (depol1_univ (by decide)).symm
  have hA01 : A0 ∪ A1 = Finset.univ := by decide
  have hA10 : A1 ∪ A0 = Finset.univ := by decide
  have hP00 : P0 * P0 = P0 := by simpa [P0] using depol1_mul (d := 2) (by decide) A0 A0
  have hP11 : P1 * P1 = P1 := by simpa [P1] using depol1_mul (d := 2) (by decide) A1 A1
  have hPP : P * P = P := by
    simpa [P, Finset.union_idempotent] using
      depol1_mul (d := 2) (by decide) (Finset.univ : Finset (Fin 3)) Finset.univ
  have hP01 : P0 * P1 = P := by simpa [P0, P1, P, hA01] using depol1_mul (d := 2) (by decide) A0 A1
  have hP10 : P1 * P0 = P := by simpa [P0, P1, P, hA10] using depol1_mul (d := 2) (by decide) A1 A0
  have hP0P : P0 * P = P := by simpa [P0, P] using depol1_mul (d := 2) (by decide) A0 Finset.univ
  have hPP0 : P * P0 = P := by simpa [P0, P] using depol1_mul (d := 2) (by decide) Finset.univ A0
  have hP1P : P1 * P = P := by simpa [P1, P] using depol1_mul (d := 2) (by decide) A1 Finset.univ
  have hPP1 : P * P1 = P := by simpa [P1, P] using depol1_mul (d := 2) (by decide) Finset.univ A1
  let Q := (P0 - P) + (P1 - P)
  have hres : residualOp (local1DHaarEnsemble 3 2) 1 = ((1 / 2 : ℝ) : ℂ) • Q := by
    ext p q
    simp only [residualOp_eq, hmom, hP_eq, Q, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  have hQ_proj : IsStarProjection Q := by
    refine ⟨?_, ?_⟩
    · change ((P0 - P) + (P1 - P)) * ((P0 - P) + (P1 - P)) = (P0 - P) + (P1 - P)
      have h1 : (P0 - P) * (P0 - P) = P0 - P := by
        rw [mul_sub, sub_mul, sub_mul, hP00, hP0P, hPP0, hPP]; abel
      have h2 : (P0 - P) * (P1 - P) = 0 := by
        rw [mul_sub, sub_mul, sub_mul, hP01, hP0P, hPP1, hPP]; abel
      have h3 : (P1 - P) * (P0 - P) = 0 := by
        rw [mul_sub, sub_mul, sub_mul, hP10, hP1P, hPP0, hPP]; abel
      have h4 : (P1 - P) * (P1 - P) = P1 - P := by
        rw [mul_sub, sub_mul, sub_mul, hP11, hP1P, hPP1, hPP]; abel
      rw [add_mul, mul_add, mul_add, h1, h2, h3, h4, add_zero, zero_add]
    · change ((P0 - P) + (P1 - P))ᴴ = (P0 - P) + (P1 - P)
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_sub,
        depol1_conjTranspose, depol1_conjTranspose, depol1_conjTranspose]
  have hQ_ne : Q ≠ 0 := by
    intro h0
    let a : Fin 1 → Fin 3 → Fin 2 := fun _ _ ↦ 0
    let b : Fin 1 → Fin 3 → Fin 2 := fun _ s ↦ if s = 2 then 1 else 0
    have hent := congrFun (congrFun h0 (a, b)) (a, b)
    have hP0ab : P0 (a, b) (a, b) = ((2 : ℂ) ^ 2)⁻¹ := by
      have hc : (∀ s ∈ A0, a 0 s = b 0 s ∧ a 0 s = b 0 s) ∧
          (∀ s ∉ A0, a 0 s = a 0 s ∧ b 0 s = b 0 s) := by
        refine ⟨fun s hs ↦ ?_, fun s _ ↦ ⟨rfl, rfl⟩⟩
        fin_cases s <;> simp_all [A0, a, b]
      have hcard : A0.card = 2 := by decide
      dsimp only [P0]
      rw [depol1_apply]
      split_ifs with h
      · rw [hcard]; norm_num
      · exact absurd hc h
    have hP1ab : P1 (a, b) (a, b) = 0 := by
      have hnc : ¬((∀ s ∈ A1, a 0 s = b 0 s ∧ a 0 s = b 0 s) ∧
          (∀ s ∉ A1, a 0 s = a 0 s ∧ b 0 s = b 0 s)) := by
        rintro ⟨h1, _⟩
        have h2 := (h1 2 (by decide)).1
        simp [a, b] at h2
      dsimp only [P1]
      rw [depol1_apply]
      split_ifs with h
      · exact absurd h hnc
      · rfl
    have hPab : P (a, b) (a, b) = 0 := by
      have hnc : ¬((∀ s ∈ (Finset.univ : Finset (Fin 3)), a 0 s = b 0 s ∧ a 0 s = b 0 s) ∧
          (∀ s ∉ (Finset.univ : Finset (Fin 3)), a 0 s = a 0 s ∧ b 0 s = b 0 s)) := by
        rintro ⟨h1, _⟩
        have h2 := (h1 2 (Finset.mem_univ _)).1
        simp [a, b] at h2
      dsimp only [P]
      rw [depol1_apply]
      split_ifs with h
      · exact absurd h hnc
      · rfl
    simp only [Q, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply, hP0ab, hP1ab, hPab] at hent
    norm_num at hent
  have hnorm : opNormMat Q = 1 := opNormMat_starProjection_eq_one hQ_proj hQ_ne
  rw [spectralGap_eq, hres, opNormMat_real_smul, hnorm]
  norm_num

/-- Exact `t = 1` spectral gap of the 4-qubit 1D brickwork Haar random circuit (`\Delta = 1`):
a single two-layer Haar brickwork block already achieves an exact unitary `1`-design. -/
theorem spectralGap_brickworkHaarEnsemble_two_two_one :
    spectralGap (brickworkHaarEnsemble 2 2) 1 = 1 := by
  let νH : Fin (2 * 2 - 1) → Measure (Matrix.unitaryGroup (Fin 2 → Fin 2) ℂ) :=
    fun _ ↦ haarProbUnitary (Fin 2 → Fin 2)
  have hmom : momentOp (brickworkHaarEnsemble 2 2) 1 = haarMomentOp (Fin (2 * 2) → Fin 2) 1 := by
    have hprobE : IsProbabilityMeasure (layerHaarMeasure (brickworkEvenLayer νH)) :=
      isProbabilityMeasure_layerHaarMeasure _
    have hprobO : IsProbabilityMeasure (layerHaarMeasure (brickworkOddLayer νH)) :=
      isProbabilityMeasure_layerHaarMeasure _
    rw [← brickworkHaarEnsemble_eq νH, momentOp_mconv, layerHaarMeasure_eq, layerHaarMeasure_eq,
      momentOp_listMconv_haar_one_eq_depol1 (by decide),
      momentOp_listMconv_haar_one_eq_depol1 (by decide), depol1_mul (by decide),
      ← depol1_univ (S := Fin (2 * 2)) (by decide)]
    congr 1
    ext x
    simp only [brickworkEvenLayer_eq, brickworkOddLayer_eq, Finset.mem_univ, iff_true,
      Finset.mem_union]
    right
    rw [show List.finRange 2 = [0, 1] by decide]
    simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Finset.union_empty,
      Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    fin_cases x
    · exact Or.inl ⟨0, oddPairEmb_zero (k := 2) 0⟩
    · exact Or.inl ⟨1, oddPairEmb_one (k := 2) 0⟩
    · exact Or.inr ⟨0, oddPairEmb_zero (k := 2) 1⟩
    · exact Or.inr ⟨1, oddPairEmb_one (k := 2) 1⟩
  rw [spectralGap_eq, residualOp_eq, hmom, sub_self, opNormMat_zero, sub_zero]

end ExactCircuitHaarGaps

section HeadlineWitnesses

/-- Joint non-vacuity witness for **Lemma 1** (`isApproxUnitaryDesign_powMconv_of_gap_le`):
12 convolutions of the strictly non-Haar two-qubit ensemble `nonHaarTwoQubitMix` form a
`1/4`-approximate unitary `1`-design on `U(4)`. -/
theorem witness_lemma1_powMconv :
    IsApproxUnitaryDesign (powMconv nonHaarTwoQubitMix 12) 1 (1 / 4) := by
  let _ : IsProbabilityMeasure nonHaarTwoQubitMix := isProbabilityMeasure_nonHaarTwoQubitMix
  refine isApproxUnitaryDesign_powMconv_of_gap_le nonHaarTwoQubitMix 12 1 (γ := 1 / 2)
    (by norm_num) (by norm_num) (by rw [spectralGap_nonHaarTwoQubitMix_one]) ?_
  have hcard : (Fintype.card (Fin 2 → Fin 2) : ℝ) = 2 ^ (2 : ℕ) := by norm_num
  rw [hcard, Real.log_pow]
  have h1 := real_log_two_lt_one
  have h2 := neg_log_one_fourth_lt_two
  push_cast
  linarith

/-- Joint non-vacuity witness for **Proposition 1** (`local1D_spectralGap_ge`) and **Theorem 1**
(`local1D_depth` / `single_layer_connected_depth`): on `N = 3` qubits (`d = 2`) with the strictly
non-Haar gate `nonHaarTwoQubitMix` on every nearest-neighbor bond, the 1D local random circuit has
spectral gap at least `1 / 8` and forms a `1/4`-approximate unitary `1`-design at depth `L = 64`.
-/
theorem witness_prop1_and_thm1_local1D :
    (1 / 8 : ℝ) ≤ spectralGap
        (local1DEnsemble (N := 3) (d := 2) (fun _ ↦ nonHaarTwoQubitMix)) 1 ∧
      IsApproxUnitaryDesign
        (powMconv (local1DEnsemble (N := 3) (d := 2) (fun _ ↦ nonHaarTwoQubitMix)) 64) 1
        (1 / 4) := by
  let νloc : Fin (3 - 1) → Measure (Matrix.unitaryGroup (Fin 2 → Fin 2) ℂ) :=
    fun _ ↦ nonHaarTwoQubitMix
  have hprob : ∀ i, IsProbabilityMeasure (νloc i) :=
    fun _ ↦ isProbabilityMeasure_nonHaarTwoQubitMix
  have hmin : local1DMinLocalGap νloc 1 = 1 / 2 := by
    rw [local1DMinLocalGap_eq_inf' (by decide)]
    simp [νloc, spectralGap_nonHaarTwoQubitMix_one]
  have hgap : (1 / 8 : ℝ) ≤ spectralGap (local1DEnsemble νloc) 1 := by
    have h := local1D_spectralGap_ge (by decide) νloc hprob 1
    rw [hmin, spectralGap_local1DHaarEnsemble_three_two_one] at h
    linarith
  refine ⟨hgap, ?_⟩
  refine local1D_depth (by decide) (by decide) νloc hprob 64 1 (by norm_num)
    (by rw [hmin]; norm_num)
    (by rw [spectralGap_local1DHaarEnsemble_three_two_one]; norm_num) ?_
  rw [hmin, spectralGap_local1DHaarEnsemble_three_two_one, singleLayerHaarDepth_eq_div]
  have h1 := real_log_two_lt_one
  have h2 := neg_log_one_fourth_lt_two
  push_cast
  linarith

/-- Joint non-vacuity witness for **Proposition 2** (`brickwork_spectralGap_ge`),
**Theorem 2** (`multilayer_connected_depth`), and `brickwork_depth`: on `N = 4` qubits (`k = 2`,
`d = 2`) with the strictly non-Haar gate `nonHaarTwoQubitMix`, the 2-layer brickwork block has
spectral gap at least `1 / 4`, and `K = 40` blocks (total depth `80`) form a `1/4`-approximate
unitary `1`-design. -/
theorem witness_prop2_and_thm2_brickwork :
    (1 / 4 : ℝ) ≤ spectralGap
        (brickworkEnsemble (k := 2) (d := 2) (fun _ ↦ nonHaarTwoQubitMix)) 1 ∧
      IsApproxUnitaryDesign
        (powMconv (brickworkEnsemble (k := 2) (d := 2) (fun _ ↦ nonHaarTwoQubitMix)) 40) 1
        (1 / 4) := by
  let νloc : Fin (2 * 2 - 1) → Measure (Matrix.unitaryGroup (Fin 2 → Fin 2) ℂ) :=
    fun _ ↦ nonHaarTwoQubitMix
  have hprob : ∀ i, IsProbabilityMeasure (νloc i) :=
    fun _ ↦ isProbabilityMeasure_nonHaarTwoQubitMix
  have hmin : brickworkMinLocalGap νloc 1 = 1 / 2 := by
    rw [brickworkMinLocalGap_eq_inf' (by decide)]
    simp [νloc, spectralGap_nonHaarTwoQubitMix_one]
  have hgap : (1 / 4 : ℝ) ≤ spectralGap (brickworkEnsemble νloc) 1 := by
    have h := brickwork_spectralGap_ge νloc hprob 1
    rw [hmin, spectralGap_brickworkHaarEnsemble_two_two_one] at h
    linarith
  refine ⟨hgap, ?_⟩
  refine brickwork_depth (by decide) νloc hprob 40 1 (by norm_num)
    (by rw [hmin]; norm_num)
    (by rw [spectralGap_brickworkHaarEnsemble_two_two_one]; norm_num) ?_
  rw [hmin, spectralGap_brickworkHaarEnsemble_two_two_one, multilayerHaarDepth_eq_div]
  have h1 := real_log_two_lt_one
  have h2 := neg_log_one_fourth_lt_two
  push_cast
  linarith

/-- Direct joint non-vacuity witness for **Theorem 2** (`multilayer_connected_depth`) via the
generic `l = 2`-layer `architectureBlockEnsemble` interface on `N = 4` qubits. -/
theorem witness_thm2_generic_multilayer :
    let νloc : Fin (2 * 2 - 1) → Measure (Matrix.unitaryGroup (Fin 2 → Fin 2) ℂ) :=
      fun _ ↦ nonHaarTwoQubitMix
    let layers : Fin 2 → List (PlacedEnsemble (Fin 4) 2 2) :=
      ![brickworkEvenLayer νloc, brickworkOddLayer νloc]
    IsApproxUnitaryDesign (powMconv (architectureBlockEnsemble layers) 40) 1 (1 / 4) := by
  intro νloc layers
  have hprob_loc : ∀ i, IsProbabilityMeasure (νloc i) :=
    fun _ ↦ isProbabilityMeasure_nonHaarTwoQubitMix
  have hpw : ∀ j : Fin 2, PairwiseDisjointLayer (layers j) := by
    intro j
    fin_cases j
    · exact brickworkEvenLayer_pairwiseDisjoint νloc
    · exact brickworkOddLayer_pairwiseDisjoint νloc
  have hprob : ∀ j : Fin 2, IsProbLayer (layers j) := by
    intro j
    fin_cases j
    · exact brickworkEvenLayer_isProb νloc hprob_loc
    · exact brickworkOddLayer_isProb νloc hprob_loc
  have hhaar_eq : architectureHaarBlockEnsemble layers = brickworkHaarEnsemble 2 2 := by
    rw [architectureHaarBlockEnsemble_two]
    exact brickworkHaarEnsemble_eq νloc
  have hmin : architectureMinLocalGap layers 1 = 1 / 2 := by
    have h1 : layerMinLocalGap (brickworkEvenLayer νloc) 1 = 1 / 2 := by
      rw [brickworkEvenLayer_eq, show List.finRange (2 - 1) = [0] by decide]
      simp [layerMinLocalGap_cons, layerMinLocalGap_nil, νloc, spectralGap_nonHaarTwoQubitMix_one]
      norm_num
    have h2 : layerMinLocalGap (brickworkOddLayer νloc) 1 = 1 / 2 := by
      rw [brickworkOddLayer_eq, show List.finRange 2 = [0, 1] by decide]
      simp [layerMinLocalGap_cons, layerMinLocalGap_nil, νloc, spectralGap_nonHaarTwoQubitMix_one]
      norm_num
    have hall : ∀ j : Fin 2, layerMinLocalGap (layers j) 1 = 1 / 2 := by
      intro j
      fin_cases j
      · simpa [layers] using h1
      · simpa [layers] using h2
    rw [architectureMinLocalGap_eq_inf' (by decide)]
    apply le_antisymm
    · exact le_trans (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 2))) (le_of_eq (hall 0))
    · exact (Finset.le_inf'_iff _ _).mpr fun j _ ↦ le_of_eq (hall j).symm
  refine multilayer_connected_depth (by decide) (by decide) layers hpw hprob 40 1 (LB := 1)
    (by norm_num) (by norm_num)
    (by rw [hhaar_eq, spectralGap_brickworkHaarEnsemble_two_two_one])
    (by rw [hmin]; norm_num) ?_
  rw [hmin, multilayerHaarDepth_eq_div]
  have h1 := real_log_two_lt_one
  have h2 := neg_log_one_fourth_lt_two
  push_cast
  linarith

/-- Joint non-vacuity witness for **Brandão–Harrow–Horodecki (2016) Lemma 4**
(`IsApproxUnitaryDesign.isRelativeApproxUnitaryDesign`) and **Patchwork non-Haar depth scaling**
(`patchwork_brickwork_depth` & `patchwork_one_design_unconditional`): on `N = 6` qubits
(`m = 3`, `\xi = 2`, two overlapping 4-qubit patches), instantiating each patch with `K = 40`
non-Haar 1D brickwork blocks yields a relative-error `9 / 16`-approximate unitary `1`-design
unconditionally under standard Lean axioms. -/
theorem witness_bhh_and_patchwork_brickwork :
    let νloc : Fin (2 * 2 - 1) → Measure (Matrix.unitaryGroup (Fin 2 → Fin 2) ℂ) :=
      fun _ ↦ nonHaarTwoQubitMix
    IsRelativeApproxUnitaryDesign (powMconv nonHaarTwoQubitMix 12) 1 (1 / 4) ∧
      IsRelativeApproxUnitaryDesign
        (patchworkEnsemble (m := 3) (ξ := 2) (d := 2)
          (fun _ ↦ powMconv (brickworkEnsemble νloc) 40)) 1 (9 / 16) := by
  intro νloc
  have hprob_mix : IsProbabilityMeasure nonHaarTwoQubitMix :=
    isProbabilityMeasure_nonHaarTwoQubitMix
  have hprob_12 : IsProbabilityMeasure (powMconv nonHaarTwoQubitMix 12) :=
    isProbabilityMeasure_powMconv nonHaarTwoQubitMix 12
  refine ⟨witness_lemma1_powMconv.isRelativeApproxUnitaryDesign, ?_⟩
  have hprob_loc : ∀ (_ : Fin (3 - 1)) (_ : Fin (2 * 2 - 1)),
      IsProbabilityMeasure nonHaarTwoQubitMix := fun _ _ ↦ hprob_mix
  have hmin : brickworkMinLocalGap νloc 1 = 1 / 2 := by
    rw [brickworkMinLocalGap_eq_inf' (by decide)]
    simp [νloc, spectralGap_nonHaarTwoQubitMix_one]
  have hpw := patchwork_brickwork_depth (m := 3) (ξ := 2) (d := 2) (by decide) (by decide)
    (fun _ ↦ νloc) hprob_loc 40 1 (ε₀ := 0) (δ := 1 / 4) (by norm_num) (by norm_num)
    (fun _ ↦ by rw [hmin]; norm_num)
    (by rw [spectralGap_brickworkHaarEnsemble_two_two_one]; norm_num)
    (fun _ ↦ by
      rw [hmin, spectralGap_brickworkHaarEnsemble_two_two_one, multilayerHaarDepth_eq_div]
      have h1 := real_log_two_lt_one
      have h2 := neg_log_one_fourth_lt_two
      push_cast
      linarith)
    (patchworkHaarEnsemble_exact_one_design (by decide) (by decide) (by decide))
  exact hpw.mono (by norm_num)

/-- Second strictly non-Haar two-qubit ensemble on `U(4)`: `3 / 4` Haar + `1 / 4` identity,
used with `nonHaarTwoQubitMix` to form genuinely time-varying non-Haar circuit ensembles. -/
noncomputable def nonHaarTwoQubitThreeQuarterMix :
    Measure (Matrix.unitaryGroup (Fin 2 → Fin 2) ℂ) :=
  ENNReal.ofReal (3 / 4) • haarProbUnitary (Fin 2 → Fin 2) +
    ENNReal.ofReal (1 / 4) • Measure.dirac 1

lemma isProbabilityMeasure_nonHaarTwoQubitThreeQuarterMix :
    IsProbabilityMeasure nonHaarTwoQubitThreeQuarterMix := by
  have hhaar : IsProbabilityMeasure (haarProbUnitary (Fin 2 → Fin 2)) :=
    haarProbUnitary_isProbabilityMeasure
  refine ⟨?_⟩
  simp only [nonHaarTwoQubitThreeQuarterMix, add_apply, smul_apply, smul_eq_mul,
    hhaar.measure_univ, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- Exact `t = 1` spectral gap `3 / 4` for `nonHaarTwoQubitThreeQuarterMix`. -/
theorem spectralGap_nonHaarTwoQubitThreeQuarterMix_one :
    spectralGap nonHaarTwoQubitThreeQuarterMix 1 = 3 / 4 := by
  have hhaar : IsProbabilityMeasure (haarProbUnitary (Fin 2 → Fin 2)) :=
    haarProbUnitary_isProbabilityMeasure
  have hfin1 : IsFiniteMeasure (ENNReal.ofReal (3 / 4) • haarProbUnitary (Fin 2 → Fin 2)) :=
    ⟨by simp [hhaar.measure_univ]⟩
  have hfin2 : IsFiniteMeasure
      (ENNReal.ofReal (1 / 4) • Measure.dirac (1 : Matrix.unitaryGroup (Fin 2 → Fin 2) ℂ)) :=
    ⟨by simp [Measure.dirac_apply' _ MeasurableSet.univ]⟩
  have hmom : momentOp nonHaarTwoQubitThreeQuarterMix 1 =
      ((3 / 4 : ℝ) : ℂ) • haarMomentOp (Fin 2 → Fin 2) 1 +
        ((1 / 4 : ℝ) : ℂ) • (1 : Matrix _ _ ℂ) := by
    rw [nonHaarTwoQubitThreeQuarterMix, momentOp_add, momentOp_smul, momentOp_smul,
      ← haarMomentOp_eq_momentOp, momentOp_dirac_one, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by norm_num)]
  let P := haarMomentOp (Fin 2 → Fin 2) 1
  have hP : IsStarProjection P := haarMomentOp_isStarProjection 1
  have hres : residualOp nonHaarTwoQubitThreeQuarterMix 1 =
      ((1 / 4 : ℝ) : ℂ) • ((1 : Matrix _ _ ℂ) - P) := by
    ext p q
    simp only [residualOp_eq, hmom, P, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    push_cast
    ring
  have hQ : IsStarProjection ((1 : Matrix _ _ ℂ) - P) := by
    refine ⟨?_, ?_⟩
    · change ((1 : Matrix _ _ ℂ) - P) * ((1 : Matrix _ _ ℂ) - P) = 1 - P
      simp only [mul_sub, sub_mul, one_mul, mul_one, hP.isIdempotentElem.eq]
      abel
    · change ((1 : Matrix _ _ ℂ) - P)ᴴ = 1 - P
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, haarMomentOp_conjTranspose 1]
  have hQ_ne : (1 : Matrix _ _ ℂ) - P ≠ 0 := by
    intro h0
    let a : Fin 1 → Fin 2 → Fin 2 := fun _ _ ↦ 0
    let b : Fin 1 → Fin 2 → Fin 2 := fun _ _ ↦ 1
    have hab : a ≠ b := fun h ↦ by
      have := congrFun (congrFun h 0) 0
      simp [a, b] at this
    have hent := congrFun (congrFun h0 (a, b)) (a, b)
    have hPab : P (a, b) (a, b) = 0 := by
      dsimp only [P]
      rw [haarMomentOp_one_apply]
      simp [hab]
    simp [hPab] at hent
  have hnorm : opNormMat ((1 : Matrix _ _ ℂ) - P) = 1 :=
    opNormMat_starProjection_eq_one hQ hQ_ne
  rw [spectralGap_eq, hres, opNormMat_real_smul, hnorm]
  norm_num

/-- Joint non-vacuity witness for **UniversalGateGap**: `nonHaarTwoQubitMix` has full support
containing `1` (hence `\Delta^{(t)} > 0` for all `t : \mathbb{N}`), while omitting `1` in
`Measure.dirac pauliXUnitary` yields `\Delta^{(1)} = 0`. -/
theorem witness_universalGateGap :
    (∀ t : ℕ, 0 < spectralGap nonHaarTwoQubitMix t) ∧
      spectralGap (Measure.dirac pauliXUnitary) 1 = 0 := by
  refine ⟨fun t ↦ ?_, spectralGap_dirac_pauliX_eq_zero⟩
  let _ : IsProbabilityMeasure nonHaarTwoQubitMix := isProbabilityMeasure_nonHaarTwoQubitMix
  let _ : (haarProbUnitary (Fin 2 → Fin 2)).IsHaarMeasure := haarProbUnitary_isHaarMeasure
  have hsupp : Measure.support nonHaarTwoQubitMix = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun U ↦ ?_
    rw [Measure.mem_support_iff, Filter.Frequently]
    intro hev
    rw [Filter.eventually_smallSets] at hev
    obtain ⟨s, hs, hle⟩ := hev
    obtain ⟨u, hus, hu_open, hUu⟩ := mem_nhds_iff.mp hs
    have hhaar_pos : 0 < haarProbUnitary (Fin 2 → Fin 2) u := hu_open.measure_pos _ ⟨U, hUu⟩
    have hpos : 0 < nonHaarTwoQubitMix u := by
      simp only [nonHaarTwoQubitMix, add_apply, smul_apply, smul_eq_mul]
      exact lt_of_lt_of_le (ENNReal.mul_pos (by norm_num) hhaar_pos.ne') le_self_add
    exact (hle u hus) hpos
  refine spectralGap_pos_of_one_mem_support_of_dense nonHaarTwoQubitMix t ?_ ?_
  · rw [hsupp]
    exact Set.mem_univ 1
  · rw [hsupp]
    refine dense_iff_closure_eq.mpr ?_
    have htop : (Subgroup.closure (Set.univ : Set (Matrix.unitaryGroup (Fin 2 → Fin 2) ℂ)) :
        Set (Matrix.unitaryGroup (Fin 2 → Fin 2) ℂ)) = Set.univ :=
      Set.eq_univ_of_forall fun x ↦ Subgroup.subset_closure (Set.mem_univ x)
    rw [htop, closure_univ]

/-- Sharp drop-identity non-vacuity witness for **UniversalGateGap**: `hsCosetMix` omits `1` from
its support and satisfies the invariant-subspace fixed-vector condition at `t = 1`, yet has zero
spectral gap (`spectralGap hsCosetMix 1 = 0`). -/
theorem witness_universalGateGap_coset :
    (1 : Matrix.unitaryGroup (Fin 2) ℂ) ∉ hsCosetMix.support ∧
      (∀ v : EuclideanSpace ℂ ((Fin 1 → Fin 2) × (Fin 1 → Fin 2)),
        (∀ U ∈ hsCosetMix.support,
          Matrix.toEuclideanCLM (𝕜 := ℂ) (momentKernel (U : Matrix (Fin 2) (Fin 2) ℂ) 1) v = v) →
        v ∈ momentInvariantSubspace (Fin 2) 1) ∧
      spectralGap hsCosetMix 1 = 0 :=
  ⟨one_notMem_support_hsCosetMix, hsCosetMix_fixed_subset_invariant, spectralGap_hsCosetMix_eq_zero⟩

/-- Joint non-vacuity witness for **Brandão–Harrow–Horodecki Lemma 4 (diamond-norm / additive-error
clause)** and the ancilla trace-distance bound (`BHHBridge`). -/
theorem witness_bhh_additive_and_traceNorm :
    IsAdditiveApproxUnitaryDesign (powMconv nonHaarTwoQubitMix 12) 1 (1 / 4) ∧
      (twirlChannelAncilla (powMconv nonHaarTwoQubitMix 12) 1
          (1 : Matrix ((Fin 1 → Fin 2 → Fin 2) × Fin 1)
            ((Fin 1 → Fin 2 → Fin 2) × Fin 1) ℂ) -
        twirlChannelAncilla (haarProbUnitary (Fin 2 → Fin 2)) 1
          (1 : Matrix ((Fin 1 → Fin 2 → Fin 2) × Fin 1)
            ((Fin 1 → Fin 2 → Fin 2) × Fin 1) ℂ)).traceNorm ≤
        (1 / 4) *
          (1 : Matrix ((Fin 1 → Fin 2 → Fin 2) × Fin 1)
            ((Fin 1 → Fin 2 → Fin 2) × Fin 1) ℂ).trace.re := by
  let _ : IsProbabilityMeasure nonHaarTwoQubitMix := isProbabilityMeasure_nonHaarTwoQubitMix
  let _ : IsProbabilityMeasure (powMconv nonHaarTwoQubitMix 12) :=
    isProbabilityMeasure_powMconv nonHaarTwoQubitMix 12
  exact ⟨witness_lemma1_powMconv.isAdditiveApproxUnitaryDesign,
    witness_lemma1_powMconv.traceNorm_twirlChannelAncilla_sub_le_of_posSemidef
      (1 : Matrix _ _ ℂ) (open scoped ComplexOrder in Matrix.PosSemidef.one)⟩

/-- Genuinely time-varying alternating two-qubit gate distribution (`1/2`-Haar vs `3/4`-Haar). -/
noncomputable def altTwoQubitMix (n : ℕ) (r : Fin n) :
    Measure (Matrix.unitaryGroup (Fin 2 → Fin 2) ℂ) :=
  if r.1 % 2 = 0 then nonHaarTwoQubitMix else nonHaarTwoQubitThreeQuarterMix

lemma isProbabilityMeasure_altTwoQubitMix (n : ℕ) (r : Fin n) :
    IsProbabilityMeasure (altTwoQubitMix n r) := by
  dsimp [altTwoQubitMix]
  split_ifs
  · exact isProbabilityMeasure_nonHaarTwoQubitMix
  · exact isProbabilityMeasure_nonHaarTwoQubitThreeQuarterMix

lemma spectralGap_altTwoQubitMix_ge (n : ℕ) (r : Fin n) :
    (1 / 2 : ℝ) ≤ spectralGap (altTwoQubitMix n r) 1 := by
  dsimp [altTwoQubitMix]
  split_ifs
  · rw [spectralGap_nonHaarTwoQubitMix_one]
  · rw [spectralGap_nonHaarTwoQubitThreeQuarterMix_one]; norm_num

lemma altTwoQubitMix_zero_ne_one {n : ℕ} (hn : 2 ≤ n) :
    altTwoQubitMix n ⟨0, by omega⟩ ≠ altTwoQubitMix n ⟨1, by omega⟩ := by
  intro heq
  have hgap := congrArg (fun μ ↦ spectralGap μ 1) heq
  simp only [altTwoQubitMix, Nat.zero_mod, ↓reduceIte, Nat.one_mod, one_ne_zero] at hgap
  rw [spectralGap_nonHaarTwoQubitMix_one, spectralGap_nonHaarTwoQubitThreeQuarterMix_one] at hgap
  norm_num at hgap

/-- Joint non-vacuity witness for the **time-varying generalizations** of Theorem 1
(`timeVarying_local1D_depth`), Theorem 2 (`timeVarying_brickwork_depth`), and patchwork depth
scaling (`timeVarying_patchwork_brickwork_depth`), using the genuinely time-dependent alternating
ensemble `altTwoQubitMix`. -/
theorem witness_timeVarying_circuits :
    (altTwoQubitMix 64 ⟨0, by decide⟩ ≠ altTwoQubitMix 64 ⟨1, by decide⟩) ∧
      IsApproxUnitaryDesign
        (listMconv (List.ofFn fun r : Fin 64 ↦
          local1DEnsemble (N := 3) (d := 2) (fun _ ↦ altTwoQubitMix 64 r))) 1 (1 / 4) ∧
      IsApproxUnitaryDesign
        (listMconv (List.ofFn fun b : Fin 40 ↦
          brickworkEnsemble (k := 2) (d := 2) (fun _ ↦ altTwoQubitMix 40 b))) 1 (1 / 4) ∧
      IsRelativeApproxUnitaryDesign
        (patchworkEnsemble (m := 3) (ξ := 2) (d := 2) (fun _ ↦
          listMconv (List.ofFn fun b : Fin 40 ↦
            brickworkEnsemble (k := 2) (d := 2) (fun _ ↦ altTwoQubitMix 40 b)))) 1 (9 / 16) := by
  have hprob64 : ∀ (r : Fin 64) (_ : Fin (3 - 1)), IsProbabilityMeasure (altTwoQubitMix 64 r) :=
    fun r _ ↦ isProbabilityMeasure_altTwoQubitMix 64 r
  have hprob40 : ∀ (b : Fin 40) (_ : Fin (2 * 2 - 1)), IsProbabilityMeasure (altTwoQubitMix 40 b) :=
    fun b _ ↦ isProbabilityMeasure_altTwoQubitMix 40 b
  have havg1D : (1 / 2 : ℝ) ≤ timeVaryingLocal1DAvgGap (N := 3) (d := 2) (L := 64)
      (fun r _ ↦ altTwoQubitMix 64 r) 1 := by
    have hterm : ∀ r : Fin 64,
        (1 / 2 : ℝ) ≤ local1DMinLocalGap (fun _ : Fin (3 - 1) ↦ altTwoQubitMix 64 r) 1 := by
      intro r
      rw [local1DMinLocalGap_eq_inf' (by decide)]
      exact (Finset.le_inf'_iff _ _).mpr fun _ _ ↦ spectralGap_altTwoQubitMix_ge 64 r
    rw [timeVaryingLocal1DAvgGap_eq_div, le_div_iff₀ (by norm_num)]
    calc
      (1 / 2 : ℝ) * (64 : ℝ) = ∑ _r : Fin 64, (1 / 2 : ℝ) := by simp; ring
      _ ≤ ∑ r : Fin 64, local1DMinLocalGap (fun _ : Fin (3 - 1) ↦ altTwoQubitMix 64 r) 1 :=
          Finset.sum_le_sum fun r _ ↦ hterm r
  have havgBW : (1 / 2 : ℝ) ≤ timeVaryingBrickworkAvgGap (k := 2) (d := 2) (K := 40)
      (fun b _ ↦ altTwoQubitMix 40 b) 1 := by
    have hterm : ∀ b : Fin 40,
        (1 / 2 : ℝ) ≤ brickworkMinLocalGap (fun _ : Fin (2 * 2 - 1) ↦ altTwoQubitMix 40 b) 1 := by
      intro b
      rw [brickworkMinLocalGap_eq_inf' (by decide)]
      exact (Finset.le_inf'_iff _ _).mpr fun _ _ ↦ spectralGap_altTwoQubitMix_ge 40 b
    rw [timeVaryingBrickworkAvgGap_eq_div, le_div_iff₀ (by norm_num)]
    calc
      (1 / 2 : ℝ) * (40 : ℝ) = ∑ _b : Fin 40, (1 / 2 : ℝ) := by simp; ring
      _ ≤ ∑ b : Fin 40, brickworkMinLocalGap (fun _ : Fin (2 * 2 - 1) ↦ altTwoQubitMix 40 b) 1 :=
          Finset.sum_le_sum fun b _ ↦ hterm b
  have h1D_pos : 0 < timeVaryingLocal1DAvgGap (N := 3) (d := 2) (L := 64)
      (fun r _ ↦ altTwoQubitMix 64 r) 1 := lt_of_lt_of_le (by norm_num) havg1D
  have hBW_pos : 0 < timeVaryingBrickworkAvgGap (k := 2) (d := 2) (K := 40)
      (fun b _ ↦ altTwoQubitMix 40 b) 1 := lt_of_lt_of_le (by norm_num) havgBW
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4_nonpos : Real.log (1 / 4 : ℝ) ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
  have hL_bound : 2 * (timeVaryingLocal1DAvgGap (N := 3) (d := 2) (L := 64)
      (fun r _ ↦ altTwoQubitMix 64 r) 1)⁻¹ *
      singleLayerHaarDepth 3 2 1 (spectralGap (local1DHaarEnsemble 3 2) 1) (1 / 4) ≤ (64 : ℝ) := by
    rw [spectralGap_local1DHaarEnsemble_three_two_one, singleLayerHaarDepth_eq_div]
    have h1 := real_log_two_lt_one
    have h2 := neg_log_one_fourth_lt_two
    have hinv : (timeVaryingLocal1DAvgGap (N := 3) (d := 2) (L := 64)
        (fun r _ ↦ altTwoQubitMix 64 r) 1)⁻¹ ≤ 2 := by
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) havg1D
      norm_num at this
      exact this
    have hnum_pos : 0 ≤ (2 * (3 : ℝ) * 1 * Real.log (2 : ℝ) - Real.log (1 / 4 : ℝ)) / (1 / 2) :=
      div_nonneg (by linarith) (by norm_num)
    have hstep := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℝ) ≤ 2)) hnum_pos
    push_cast
    linarith
  have hK_bound : ((timeVaryingBrickworkAvgGap (k := 2) (d := 2) (K := 40)
      (fun b _ ↦ altTwoQubitMix 40 b) 1) ^ 2)⁻¹ *
      multilayerHaarDepth (2 * 2) 2 2 1 (spectralGap (brickworkHaarEnsemble 2 2) 1) (1 / 4) ≤
      ((40 * 2 : ℕ) : ℝ) := by
    rw [spectralGap_brickworkHaarEnsemble_two_two_one, multilayerHaarDepth_eq_div]
    have h1 := real_log_two_lt_one
    have h2 := neg_log_one_fourth_lt_two
    have hsq : (1 / 4 : ℝ) ≤ (timeVaryingBrickworkAvgGap (k := 2) (d := 2) (K := 40)
        (fun b _ ↦ altTwoQubitMix 40 b) 1) ^ 2 := by nlinarith
    have hinv : ((timeVaryingBrickworkAvgGap (k := 2) (d := 2) (K := 40)
        (fun b _ ↦ altTwoQubitMix 40 b) 1) ^ 2)⁻¹ ≤ 4 := by
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 4) hsq
      norm_num at this
      exact this
    have hnum_pos : 0 ≤ ((2 : ℝ) * ((2 * 2 : ℕ) : ℝ) * 1 * Real.log 2 -
        Real.log (1 / 4 : ℝ)) / 1 := by
      push_cast; linarith
    have hstep := mul_le_mul_of_nonneg_right hinv hnum_pos
    push_cast
    linarith
  refine ⟨altTwoQubitMix_zero_ne_one (by decide), ?_, ?_, ?_⟩
  · exact timeVarying_local1D_depth (by decide) (by decide) _ hprob64 1 (by norm_num)
      h1D_pos (by rw [spectralGap_local1DHaarEnsemble_three_two_one]; norm_num) hL_bound
  · exact timeVarying_brickwork_depth (by decide) _ hprob40 1 (by norm_num)
      hBW_pos (by rw [spectralGap_brickworkHaarEnsemble_two_two_one]; norm_num) hK_bound
  · exact (timeVarying_patchwork_brickwork_depth (m := 3) (ξ := 2) (d := 2) (K := 40)
      (by decide) (by decide) (fun _ ↦ fun b _ ↦ altTwoQubitMix 40 b) (fun _ ↦ hprob40)
      1 (ε₀ := 0) (δ := 1 / 4) (by norm_num) (by norm_num)
      (fun _ ↦ hBW_pos) (by rw [spectralGap_brickworkHaarEnsemble_two_two_one]; norm_num)
      (fun _ ↦ hK_bound)
      (patchworkHaarEnsemble_exact_one_design (by decide) (by decide) (by decide))).mono
      (by norm_num)

end HeadlineWitnesses

end Papers.arxiv_2504_07390
