module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Savostianov, Michael T. Schaub,
   Nicola Guglielmi, Francesco Tudisco, "Efficient Sparsification of Simplicial Complexes via
   Local Densities of States", arXiv:2502.07558 (v2), https://arxiv.org/abs/2502.07558. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2502_07558.Defs
public import Papers.arxiv_2502_07558.ErrorBounds
public import Papers.arxiv_2502_07558.KID
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Integration

/-!
# KID Error Propagation, Repaired Theorem 4.5, and Simplicial Shadow Complexity

Formalization of Section 4.4 (`ex_article.tex`, lines 515–576) of `arXiv:2502.07558v2`
(Savostianov, Schaub, Guglielmi, Tudisco, *Efficient Sparsification of Simplicial Complexes via
Local Densities of States*) under standard Lean axioms: Rademacher Hutchinson variance & Eq.
`(4.16)` (`expected_abs_sub_kidHistogramEst_le`, `expected_abs_sub_kidHistogramEst_monotone_le`,
`symmetrizedLDoSMollified`, `expected_abs_sub_kidHistogramEst_mollified_le`), `alg2RepairedRun`
bridge (`kidKPMDiagEst_eq_alg2WeightedSum`), odd Lipschitz ramp `gerRamp`, repaired Theorem 4.5
(`thm_error_fixed_denom`, `thm_error_gerRamp_fixed_denom`, `selfNormalizedProbError_le`,
`thm_error_self_normalized`, `thm_error_kid_self_normalized_prob`), complexity bounds
(`kid_complexity_bound`, `kid_complexity_bound_self_normalized`), discrete Loomis–Whitney
(`loomis_whitney_discrete`), and worst-case shadow complexity (`faceCount_succ_le_rpow`,
`worst_case_kid_complexity`, `worst_case_kid_complexity_self_normalized`).
Source correspondence: `ex_article.tex`, Section 4.4.
Statement notes: Theorem 4.5 writes `8` for `64` in `N_z` and omits `(m_{k+1} + 1)` in naive
self-normalization; `O(m_{k+1})` vs dense `m_{k+1}²` matvec costs are both proved.
-/

public section
noncomputable section

open Finset Matrix MeasureTheory Polynomial ProbabilityTheory
open scoped BigOperators ENNReal InnerProductSpace MatrixOrder

universe u
namespace Papers.arxiv_2502_07558
attribute [local instance] instFintypeRealizationCell

section HutchinsonAndEq416

private lemma cfc_diag_eq_sum {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℝ}
    (hH : H.IsHermitian) (f : ℝ → ℝ) (j : n) : (cfc f H) j j =
      ∑ i : n, (hH.eigenvectorUnitary : Matrix n n ℝ) j i ^ 2 * f (hH.eigenvalues i) := by
  rw [hH.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_apply, RCLike.star_def,
    conj_trivial, Function.comp_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, RCLike.ofReal_real_eq_id, id_eq]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma row_eigenvectorUnitary_sq_sum {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.IsHermitian) (j : n) :
    ∑ i : n, (hH.eigenvectorUnitary : Matrix n n ℝ) j i ^ 2 = 1 := by
  simpa [Matrix.mul_apply, Matrix.star_apply, RCLike.star_def, conj_trivial, sq] using
    congrFun (congrFun (Unitary.coe_mul_star_self hH.eigenvectorUnitary) j) j

/-- Eigenvalues of `H` (`0 ≤ H ≤ 1`) lie in `[0, 1]`. -/
theorem eigenvalues_mem_Icc_zero_one {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℝ}
    (hH : H.PosSemidef) (hH1 : H ≤ 1) (i : n) :
    hH.isHermitian.eigenvalues i ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨hH.eigenvalues_nonneg i, ?_⟩
  set U : Matrix n n ℝ := ↑hH.isHermitian.eigenvectorUnitary
  set lam : n → ℝ := hH.isHermitian.eigenvalues; set x : n → ℝ := fun j ↦ U j i
  have hUtU : star U * U = 1 := Unitary.coe_star_mul_self hH.isHermitian.eigenvectorUnitary
  have hx_norm : x ⬝ᵥ x = 1 := by
    simpa [x, dotProduct, Matrix.mul_apply, Matrix.star_apply, RCLike.star_def, conj_trivial]
      using congrFun (congrFun hUtU i) i
  have hH_cfc : H = U * Matrix.diagonal (RCLike.ofReal ∘ lam) * star U := by
    rw [← cfc_id ℝ H, hH.isHermitian.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]; rfl
  have hUt_x : star U *ᵥ x = Pi.single i 1 := by
    ext k; simpa [x, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply,
      Pi.single_apply, eq_comm] using congrFun (congrFun hUtU k) i
  have hHx : H *ᵥ x = lam i • x := by
    rw [hH_cfc, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUt_x]
    ext j; simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Pi.single_apply, x, mul_comm]
  have hle := (Matrix.le_iff.mp hH1).dotProduct_mulVec_nonneg x
  rwa [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, sub_nonneg,
    hHx, dotProduct_smul, smul_eq_mul, hx_norm, mul_one] at hle

/-- Off-diagonal row sum-of-squares bound for `P(H)` when `0 ≤ H ≤ 1` and `-a ≤ P ≤ b`. -/
theorem row_sum_sq_aeval_le {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℝ}
    (hH : H.PosSemidef) (hH1 : H ≤ 1) (P : ℝ[X]) {a b : ℝ}
    (hP : ∀ x ∈ Set.Icc (0 : ℝ) 1, -a ≤ P.eval x ∧ P.eval x ≤ b) (j : n) :
    ∑ k ∈ Finset.univ.erase j, ((Polynomial.aeval H P) j k) ^ 2 ≤ ((a + b) / 2) ^ 2 := by
  let c : ℝ := (b - a) / 2; let B : ℝ := (a + b) / 2; let Q : ℝ[X] := P - Polynomial.C c
  set X' : Matrix n n ℝ := Polynomial.aeval H Q
  have hX'_eq : X' = Polynomial.aeval H P - c • (1 : Matrix n n ℝ) := by
    simp [X', Q, map_sub, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
  have hX'_cfc : X' = cfc (fun x : ℝ ↦ Q.eval x) H :=
    (cfc_polynomial_eval_eq_aeval hH.isHermitian Q).symm
  have hX'_sq : X' * X' = cfc (fun x : ℝ ↦ (Q.eval x) ^ 2) H := by
    rw [hX'_cfc, ← cfc_mul (fun x : ℝ ↦ Q.eval x) (fun x : ℝ ↦ Q.eval x) H
      (H.finite_real_spectrum.continuousOn _) (H.finite_real_spectrum.continuousOn _)]
    exact cfc_congr fun _ _ ↦ by ring
  have hX'_symm : X'ᵀ = X' := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hX'_cfc]
    exact (IsSelfAdjoint.cfc (f := fun x : ℝ ↦ Q.eval x) (a := H) : IsSelfAdjoint _)
  have hXX_le : (X' * X') j j ≤ B ^ 2 := by
    rw [hX'_sq, cfc_diag_eq_sum hH.isHermitian]
    refine (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)).trans_eq
      (by rw [← Finset.sum_mul, row_eigenvectorUnitary_sq_sum hH.isHermitian j, one_mul])
    obtain ⟨hlo, hhi⟩ := hP _ (eigenvalues_mem_Icc_zero_one hH hH1 i)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by
      simpa [Q, Polynomial.eval_sub, Polynomial.eval_C, c, B] using
        abs_le.mpr ⟨by linarith, by linarith⟩) 2
  have hsum_sq : ∑ k ∈ Finset.univ.erase j, ((Polynomial.aeval H P) j k) ^ 2 ≤
      ∑ k : n, (X' j k) ^ 2 :=
    (Finset.sum_congr rfl fun k hk ↦ by simp [hX'_eq, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply_ne (Finset.ne_of_mem_erase hk).symm]).trans_le
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ sq_nonneg _)
  have hrow_sq : ∑ k : n, (X' j k) ^ 2 = (X' * X') j j := by
    rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show X' k j = X' j k from congrFun (congrFun hX'_symm j) k, sq]
  exact hsum_sq.trans (hrow_sq ▸ hXX_le)

/-- Centered `L¹` bound: `𝔼[U] = 0` and `Var(U) ≤ B²` (`0 ≤ B`) imply `𝔼[|U|] ≤ B`. -/
private lemma integral_abs_le_of_variance_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U : Ω → ℝ} {B : ℝ} (hB : 0 ≤ B) (hL2 : MemLp U 2 μ)
    (hmean : ∫ ω, U ω ∂μ = 0) (hvar : ProbabilityTheory.variance U μ ≤ B ^ 2) :
    ∫ ω, |U ω| ∂μ ≤ B := by
  have hint_sq : Integrable (fun ω ↦ (U ω) ^ 2) μ := hL2.integrable_sq
  have hint_abs : Integrable (fun ω ↦ |U ω|) μ := (hL2.integrable one_le_two).abs
  rcases eq_or_lt_of_le hB with rfl | hBpos
  · have hvar0 := le_antisymm (by simpa using hvar) (ProbabilityTheory.variance_nonneg _ _)
    have hae : (fun ω ↦ |U ω|) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
      filter_upwards [ProbabilityTheory.ae_eq_integral_of_variance_eq_zero hL2 hvar0] with ω hω
      simp [hω, hmean]
    rw [integral_congr_ae hae, integral_zero]
  · have hpt : ∀ ω : Ω, |U ω| ≤ (1 / (2 * B)) * (U ω) ^ 2 + B / 2 := fun ω ↦ by
      have hlin : |U ω| * (2 * B) ≤ (U ω) ^ 2 + B ^ 2 := by
        nlinarith [sq_nonneg (|U ω| - B), sq_abs (U ω)]
      exact ((le_div_iff₀ (by positivity)).mpr hlin).trans_eq (by field_simp [hBpos.ne'])
    calc ∫ ω, |U ω| ∂μ ≤ ∫ ω, ((1 / (2 * B)) * (U ω) ^ 2 + B / 2) ∂μ :=
          integral_mono hint_abs ((hint_sq.const_mul _).add (integrable_const _)) hpt
      _ = (1 / (2 * B)) * ProbabilityTheory.variance U μ + B / 2 := by
          rw [integral_add (hint_sq.const_mul _) (integrable_const _), integral_const_mul,
            integral_const, probReal_univ, one_smul,
            (ProbabilityTheory.variance_of_integral_eq_zero hL2.aemeasurable hmean).symm]
      _ ≤ (1 / (2 * B)) * B ^ 2 + B / 2 := by gcongr
      _ = B := by field_simp [hBpos.ne']; ring

/-- Canonical product Rademacher probability space for an `n × Fin Nz` random sign matrix. -/
theorem exists_rademacher_matrix_space {n : Type u} [Finite n] (Nz : ℕ) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (Z : Ω → Matrix n (Fin Nz) ℝ),
      IsProbabilityMeasure P ∧ iIndepFun (fun p : n × Fin Nz ↦ fun ω ↦ Z ω p.1 p.2) P ∧
      (∀ j s, Measurable fun ω ↦ Z ω j s) ∧ (∀ j s, ∫ ω, Z ω j s ∂P = 0) ∧
      (∀ j s, ∀ᵐ ω ∂P, (Z ω j s) ^ 2 = 1) := by
  let _ : Fintype n := Fintype.ofFinite n
  let μ0 : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let Z : ((n × Fin Nz) → ℝ) → Matrix n (Fin Nz) ℝ := fun ω ↦ Matrix.of fun j s ↦ ω (j, s)
  refine ⟨(n × Fin Nz) → ℝ, inferInstance, Measure.pi fun _ ↦ μ0, Z, inferInstance,
    ProbabilityTheory.iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable),
    fun j s ↦ measurable_pi_apply (j, s), fun j s ↦ ?_, fun j s ↦ ?_⟩
  · have hmp := MeasureTheory.measurePreserving_eval (fun _ : n × Fin Nz ↦ μ0) (j, s)
    have h := MeasureTheory.integral_map_of_stronglyMeasurable
      (μ := Measure.pi fun _ : n × Fin Nz ↦ μ0) (measurable_pi_apply (j, s))
      (f := fun x : ℝ ↦ x) stronglyMeasurable_id
    change (∫ x : n × Fin Nz → ℝ, x (j, s) ∂Measure.pi fun _ ↦ μ0) = 0
    rw [← h, hmp.map_eq, TauCeti.Probability.integral_id_rademacherMeasure]
  · have hmp := MeasureTheory.measurePreserving_eval (fun _ : n × Fin Nz ↦ μ0) (j, s)
    filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      hmp.map_eq] with ω hω
    rcases hω with h1 | h1 <;> simp [Z, h1]

private lemma measurable_hutchinsonDiagMatrixEst {n Ω : Type*} [Fintype n] [MeasurableSpace Ω]
    (X : Matrix n n ℝ) {Nz : ℕ} {Z : Ω → Matrix n (Fin Nz) ℝ}
    (hmeas : ∀ j s, Measurable fun ω ↦ Z ω j s) (j : n) :
    Measurable fun ω ↦ hutchinsonDiagMatrixEst X (Z ω) j := by
  rw [show (fun ω ↦ hutchinsonDiagMatrixEst X (Z ω) j) = fun ω ↦ (Nz : ℝ)⁻¹ *
      ∑ s : Fin Nz, Z ω j s * ∑ k : n, X j k * Z ω k s by
    funext ω; simp [hutchinsonDiagMatrixEst_apply, hutchinsonDiagSample_def, Matrix.mulVec,
      dotProduct]]
  exact measurable_const.mul (Finset.measurable_sum _ fun s _ ↦
    (hmeas j s).mul (Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (hmeas k s)))

private lemma ae_abs_hutchinsonDiagMatrixEst_le {n Ω : Type*} [Fintype n] [MeasurableSpace Ω]
    {P : Measure Ω} (X : Matrix n n ℝ) {Nz : ℕ} (hNz : 0 < Nz) {Z : Ω → Matrix n (Fin Nz) ℝ}
    (hrad : ∀ j s, ∀ᵐ ω ∂P, (Z ω j s) ^ 2 = 1) (j : n) :
    ∀ᵐ ω ∂P, |hutchinsonDiagMatrixEst X (Z ω) j| ≤ ∑ k : n, |X j k| := by
  have hall : ∀ᵐ ω ∂P, ∀ k s, |Z ω k s| = 1 := ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun s ↦ by
    filter_upwards [hrad k s] with ω hω
    exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs, hω, one_pow])
  have hNz_pos : (0 : ℝ) < (Nz : ℝ) := by exact_mod_cast hNz
  filter_upwards [hall] with ω hω
  rw [hutchinsonDiagMatrixEst_apply, abs_mul, abs_of_nonneg (inv_nonneg.mpr hNz_pos.le)]
  calc (Nz : ℝ)⁻¹ * |∑ s : Fin Nz, hutchinsonDiagSample X (fun k ↦ Z ω k s) j|
      ≤ (Nz : ℝ)⁻¹ * ∑ s : Fin Nz, |hutchinsonDiagSample X (fun k ↦ Z ω k s) j| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hNz_pos.le)
    _ ≤ (Nz : ℝ)⁻¹ * ∑ _s : Fin Nz, ∑ k : n, |X j k| := by
        gcongr with s _; simp only [hutchinsonDiagSample_def, Matrix.mulVec, dotProduct, abs_mul,
          hω j s, one_mul]
        exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
          (Finset.sum_congr rfl fun k _ ↦ by rw [abs_mul, hω k s, mul_one])
    _ = ∑ k : n, |X j k| := by simp [Finset.sum_const, nsmul_eq_mul, hNz_pos.ne']

/-- Variance bound `Var([hutchinsonDiagMatrixEst X Z]_j) ≤ B² / N_z` for `∑_{k ≠ j} X_{jk}² ≤ B²`.
-/
theorem variance_hutchinsonDiagMatrixEst_rademacher_le {n Ω : Type*} [Fintype n] [DecidableEq n]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (X : Matrix n n ℝ) {Nz : ℕ}
    (hNz : 0 < Nz) {Z : Ω → Matrix n (Fin Nz) ℝ}
    (hindep : iIndepFun (fun p : n × Fin Nz ↦ fun ω ↦ Z ω p.1 p.2) P)
    (hmeas : ∀ j s, Measurable fun ω ↦ Z ω j s) (hmean : ∀ j s, ∫ ω, Z ω j s ∂P = 0)
    (hrad : ∀ j s, ∀ᵐ ω ∂P, (Z ω j s) ^ 2 = 1) {j : n} {B : ℝ}
    (hB : ∑ k ∈ Finset.univ.erase j, (X j k) ^ 2 ≤ B ^ 2) :
    ProbabilityTheory.variance (fun ω ↦ hutchinsonDiagMatrixEst X (Z ω) j) P ≤
      B ^ 2 / (Nz : ℝ) := by
  set S : Fin Nz → Ω → ℝ := fun s ω ↦ hutchinsonDiagSample X (fun k ↦ Z ω k s) j
  have hS_meas : ∀ s : Fin Nz, Measurable (S s) := fun s ↦ by
    rw [show S s = fun ω ↦ Z ω j s * ∑ k : n, X j k * Z ω k s by
      funext ω; simp [S, hutchinsonDiagSample_def, Matrix.mulVec, dotProduct]]
    exact (hmeas j s).mul (Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (hmeas k s))
  have hS_L2 : ∀ s : Fin Nz, MemLp (S s) 2 P := fun s ↦ by
    have hZ_abs : ∀ k, ∀ᵐ ω ∂P, |Z ω k s| = 1 := fun k ↦ by
      filter_upwards [hrad k s] with ω hω
      exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs, hω, one_pow])
    refine memLp_of_bounded (a := -(∑ k : n, |X j k|)) (b := ∑ k : n, |X j k|) ?_
      (hS_meas s).aestronglyMeasurable 2
    filter_upwards [ae_all_iff.mpr hZ_abs] with ω hω; refine abs_le.mp ?_
    simp only [S, hutchinsonDiagSample_def, Matrix.mulVec, dotProduct, abs_mul, hω j, one_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
      (Finset.sum_congr rfl fun k _ ↦ by rw [abs_mul, hω k, mul_one])
  have hpair : Pairwise fun s₁ s₂ : Fin Nz ↦ IndepFun (S s₁) (S s₂) P := fun s₁ s₂ hs ↦ by
    let fcol (s : Fin Nz) : n ↪ n × Fin Nz := ⟨fun k ↦ (k, s), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩
    have hdisj : Disjoint (Finset.univ.map (fcol s₁)) (Finset.univ.map (fcol s₂)) := by
      rw [Finset.disjoint_left]; rintro ⟨k, s⟩ hp₁ hp₂
      rcases Finset.mem_map.mp hp₁ with ⟨_, _, h1⟩; rcases Finset.mem_map.mp hp₂ with ⟨_, _, h2⟩
      exact hs ((Prod.ext_iff.mp h1).2.trans (Prod.ext_iff.mp h2).2.symm)
    let φ (s : Fin Nz) (v : (Finset.univ.map (fcol s)) → ℝ) : ℝ :=
      v ⟨(j, s), Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩ *
        ∑ k : n, X j k * v ⟨(k, s), Finset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩⟩
    have hφ_m : ∀ s, Measurable (φ s) := fun s ↦ (measurable_pi_apply _).mul
      (Finset.measurable_sum _ fun _ _ ↦ measurable_const.mul (measurable_pi_apply _))
    have hS_eq : ∀ s, S s = φ s ∘ fun ω (p : Finset.univ.map (fcol s)) ↦ Z ω p.1.1 p.1.2 :=
      fun s ↦ by funext ω; simp [S, φ, hutchinsonDiagSample_def, Matrix.mulVec, dotProduct]
    change IndepFun (S s₁) (S s₂) P; rw [hS_eq s₁, hS_eq s₂]
    exact (hindep.indepFun_finset _ _ hdisj (fun p ↦ hmeas p.1 p.2)).comp (hφ_m s₁) (hφ_m s₂)
  have hS_var : ∀ s : Fin Nz, ProbabilityTheory.variance (S s) P ≤ B ^ 2 := fun s ↦
    (variance_hutchinsonDiagSample_rademacher X
      (hindep.precomp (g := fun k : n ↦ (k, s)) fun _ _ h ↦ (Prod.ext_iff.mp h).1)
      (fun k ↦ hmeas k s) (fun k ↦ hmean k s) (fun k ↦ hrad k s) j).le.trans hB
  rw [show (fun ω ↦ hutchinsonDiagMatrixEst X (Z ω) j) = fun ω ↦ (Nz : ℝ)⁻¹ * (∑ s, S s) ω
      by funext ω; simp [hutchinsonDiagMatrixEst_apply, S],
    ProbabilityTheory.variance_const_mul,
    ProbabilityTheory.IndepFun.variance_sum (fun s _ ↦ hS_L2 s) (fun _ _ _ _ hne ↦ hpair hne)]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ hS_var s)
    (sq_nonneg _)).trans_eq ?_
  simp [Finset.sum_const, nsmul_eq_mul]; field_simp [Nat.cast_ne_zero.mpr hNz.ne']

private lemma memLp_hutchinsonDiagMatrixEst_and_eq_diag {n Ω : Type*} [Fintype n]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (X : Matrix n n ℝ) {Nz : ℕ}
    (hNz : 0 < Nz) {Z : Ω → Matrix n (Fin Nz) ℝ}
    (hindep : iIndepFun (fun p : n × Fin Nz ↦ fun ω ↦ Z ω p.1 p.2) P)
    (hmeas : ∀ j s, Measurable fun ω ↦ Z ω j s) (hmean : ∀ j s, ∫ ω, Z ω j s ∂P = 0)
    (hrad : ∀ j s, ∀ᵐ ω ∂P, (Z ω j s) ^ 2 = 1) (j : n) :
    MemLp (fun ω ↦ hutchinsonDiagMatrixEst X (Z ω) j) 2 P ∧
      ∫ ω, hutchinsonDiagMatrixEst X (Z ω) j ∂P = X j j := by
  have hZ_L2 : ∀ s k, MemLp (fun ω ↦ Z ω k s) 2 P := fun s k ↦ by
    refine memLp_of_bounded (a := -1) (b := 1) ?_ (hmeas k s).aestronglyMeasurable 2
    filter_upwards [hrad k s] with ω hω
    exact abs_le.mp ((sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs, hω, one_pow])).le
  have hZ_var : ∀ s k, ∫ ω, (Z ω k s) ^ 2 ∂P = 1 := fun s k ↦ by
    rw [integral_congr_ae (hrad k s), integral_const, probReal_univ, one_smul]
  have hZ_uncorr : ∀ (s : Fin Nz) (a b : n), a ≠ b → ∫ ω, Z ω a s * Z ω b s ∂P = 0 :=
    fun s a b hab ↦ by
      have hint := (ProbabilityTheory.iIndepFun.indepFun hindep (show (a, s) ≠ (b, s) from
        fun h ↦ hab (Prod.ext_iff.mp h).1)).integral_mul_eq_mul_integral
        (hZ_L2 s a).aestronglyMeasurable (hZ_L2 s b).aestronglyMeasurable
      change ∫ ω, ((fun ω ↦ Z ω a s) * (fun ω ↦ Z ω b s)) ω ∂P = 0; rw [hint, hmean a s, zero_mul]
  refine ⟨memLp_of_bounded (a := -(∑ k : n, |X j k|)) (b := ∑ k : n, |X j k|) ?_
      (measurable_hutchinsonDiagMatrixEst X hmeas j).aestronglyMeasurable 2,
    integral_hutchinsonDiagMatrixEst_eq_diag X hNz hZ_L2 hZ_var hZ_uncorr j⟩
  filter_upwards [ae_abs_hutchinsonDiagMatrixEst_le X hNz hrad j] with ω hω; exact abs_le.mp hω

/-- Expected `L¹` Hutchinson diagonal error bound `≤ B / √N_z`. -/
theorem expected_abs_sub_hutchinsonDiagMatrixEst_le {n Ω : Type*} [Fintype n] [DecidableEq n]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (X : Matrix n n ℝ) {Nz : ℕ}
    (hNz : 0 < Nz) {Z : Ω → Matrix n (Fin Nz) ℝ}
    (hindep : iIndepFun (fun p : n × Fin Nz ↦ fun ω ↦ Z ω p.1 p.2) P)
    (hmeas : ∀ j s, Measurable fun ω ↦ Z ω j s) (hmean : ∀ j s, ∫ ω, Z ω j s ∂P = 0)
    (hrad : ∀ j s, ∀ᵐ ω ∂P, (Z ω j s) ^ 2 = 1) {j : n} {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∑ k ∈ Finset.univ.erase j, (X j k) ^ 2 ≤ B ^ 2) :
    ∫ ω, |hutchinsonDiagMatrixEst X (Z ω) j - X j j| ∂P ≤ B / Real.sqrt (Nz : ℝ) := by
  obtain ⟨hEst_L2, hdiag⟩ :=
    memLp_hutchinsonDiagMatrixEst_and_eq_diag X hNz hindep hmeas hmean hrad j
  have hU_mean : ∫ ω, (hutchinsonDiagMatrixEst X (Z ω) j - X j j) ∂P = 0 := by
    rw [integral_sub (hEst_L2.integrable one_le_two) (integrable_const _), hdiag,
      integral_const, probReal_univ, one_smul, sub_self]
  have hU_var : ProbabilityTheory.variance (fun ω ↦ hutchinsonDiagMatrixEst X (Z ω) j - X j j) P ≤
      (B / Real.sqrt (Nz : ℝ)) ^ 2 := by
    rw [ProbabilityTheory.variance_sub_const hEst_L2.aestronglyMeasurable, div_pow,
      Real.sq_sqrt (Nat.cast_nonneg Nz)]
    exact variance_hutchinsonDiagMatrixEst_rademacher_le X hNz hindep hmeas hmean hrad hB
  exact integral_abs_le_of_variance_le (div_nonneg hB0 (Real.sqrt_nonneg _))
    (hEst_L2.sub (memLp_const _)) hU_mean hU_var

/-- KID KPM diagonal estimator `[P_M(H)]_{jj}` via `N_z`-sample Hutchinson estimation. -/
def kidKPMDiagEst {n : Type*} [Fintype n] [DecidableEq n] (g : ℝ → ℝ) (M Nz : ℕ)
    (H : Matrix n n ℝ) (Z : Matrix n (Fin Nz) ℝ) (j : n) : ℝ :=
  hutchinsonDiagMatrixEst (Polynomial.aeval H (korovkinChebyshevPoly M g)) Z j

/-- Definitional formula for `kidKPMDiagEst`. -/
theorem kidKPMDiagEst_def {n : Type*} [Fintype n] [DecidableEq n] (g : ℝ → ℝ) (M Nz : ℕ)
    (H : Matrix n n ℝ) (Z : Matrix n (Fin Nz) ℝ) (j : n) : kidKPMDiagEst g M Nz H Z j =
      hutchinsonDiagMatrixEst (Polynomial.aeval H (korovkinChebyshevPoly M g)) Z j := by rfl

/-- KID histogram estimator `(1 / Δh) * kidKPMDiagEst g M Nz H Z j` (Eq. `(4.16)`). -/
def kidHistogramEst {n : Type*} [Fintype n] [DecidableEq n] (Δh : ℝ) (g : ℝ → ℝ) (M Nz : ℕ)
    (H : Matrix n n ℝ) (Z : Matrix n (Fin Nz) ℝ) (j : n) : ℝ :=
  (1 / Δh) * kidKPMDiagEst g M Nz H Z j

/-- Definitional formula for `kidHistogramEst`. -/
theorem kidHistogramEst_def {n : Type*} [Fintype n] [DecidableEq n] (Δh : ℝ) (g : ℝ → ℝ)
    (M Nz : ℕ) (H : Matrix n n ℝ) (Z : Matrix n (Fin Nz) ℝ) (j : n) :
    kidHistogramEst Δh g M Nz H Z j = (1 / Δh) * kidKPMDiagEst g M Nz H Z j := by rfl

private lemma hutchinsonDiagMatrixEst_sum_smul {n : Type*} [Fintype n] {Nz : ℕ} {ι' : Type*}
    (s : Finset ι') (c : ι' → ℝ) (X : ι' → Matrix n n ℝ) (Z : Matrix n (Fin Nz) ℝ) (j : n) :
    hutchinsonDiagMatrixEst (∑ m ∈ s, c m • X m) Z j =
      ∑ m ∈ s, c m * hutchinsonDiagMatrixEst (X m) Z j := by
  have h1 : ∀ a : Fin Nz, hutchinsonDiagSample (∑ m ∈ s, c m • X m) (fun k ↦ Z k a) j =
      ∑ m ∈ s, c m * hutchinsonDiagSample (X m) (fun k ↦ Z k a) j := fun a ↦ by
    simp only [hutchinsonDiagSample_def, Matrix.sum_mulVec, Matrix.smul_mulVec, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hutchinsonDiagMatrixEst_apply]; simp_rw [h1]; rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [hutchinsonDiagMatrixEst_apply, ← Finset.mul_sum]; ring

/-- Odd-Chebyshev moment expansion of `kidKPMDiagEst` when `g` is odd on `[-1, 1]`. -/
theorem kidKPMDiagEst_eq_chebyshevMoments {n : Type*} [Fintype n] [DecidableEq n] {g : ℝ → ℝ}
    (hg_odd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, g (-x) = -g x) (M Nz : ℕ) (H : Matrix n n ℝ)
    (Z : Matrix n (Fin Nz) ℝ) (j : n) : kidKPMDiagEst g M Nz H Z j =
      ∑ m ∈ (Finset.Icc 1 M).filter Odd, korovkinCoeff M m * chebyshevCoeff g m *
        hutchinsonDiagMatrixEst (Polynomial.aeval H (Polynomial.Chebyshev.T ℝ m)) Z j := by
  rw [kidKPMDiagEst_def, korovkinChebyshevPoly_def,
    chebyshevCoeff_even_eq_zero_of_odd hg_odd Even.zero]
  have hsum : Polynomial.aeval H (∑ m ∈ Finset.Icc 1 M,
        Polynomial.C (korovkinCoeff M m * chebyshevCoeff g m) * Polynomial.Chebyshev.T ℝ m) =
      ∑ m ∈ Finset.Icc 1 M, (korovkinCoeff M m * chebyshevCoeff g m) •
        Polynomial.aeval H (Polynomial.Chebyshev.T ℝ m) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
      Matrix.one_mul]
  simp only [mul_zero, map_zero, zero_add, hsum]
  rw [hutchinsonDiagMatrixEst_sum_smul,
    ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 M) Odd]
  have hzero : ∑ m ∈ (Finset.Icc 1 M).filter (fun m ↦ ¬ Odd m), korovkinCoeff M m *
      chebyshevCoeff g m *
        hutchinsonDiagMatrixEst (Polynomial.aeval H (Polynomial.Chebyshev.T ℝ m)) Z j = 0 :=
    Finset.sum_eq_zero fun m hm ↦ by
      rw [chebyshevCoeff_even_eq_zero_of_odd hg_odd
        (Nat.not_odd_iff_even.mp (Finset.mem_filter.mp hm).2), mul_zero, zero_mul]
  rw [hzero, add_zero]

/-- Equivalence between `kidKPMDiagEst` and `alg2WeightedSum` on `(alg2RepairedRun H Z M).D`
when `g` is odd on `[-1, 1]`. -/
theorem kidKPMDiagEst_eq_alg2WeightedSum {n : Type*} [Fintype n] [DecidableEq n] {g : ℝ → ℝ}
    (hg_odd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, g (-x) = -g x) (M Nz : ℕ) (H : Matrix n n ℝ)
    (Z : Matrix n (Fin Nz) ℝ) (j : n) :
    kidKPMDiagEst g M Nz H Z j =
      alg2WeightedSum (fun m ↦ (1 / 2 : ℝ) * (korovkinCoeff M m * chebyshevCoeff g m)) M
        (alg2RepairedRun H Z M).D j := by
  rw [kidKPMDiagEst_eq_chebyshevMoments hg_odd M Nz H Z j,
    hutchinsonDiagMatrixEst_oddChebyshevSum_eq_alg2WeightedSum]

private lemma abs_aeval_korovkin_diag_sub_integral_le {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.PosSemidef) (hH1 : H ≤ 1) {g : ℝ → ℝ}
    (hg_odd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, g (-x) = -g x) {L : ℝ} (hL : 0 ≤ L)
    (hg_lip : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1, |g x - g y| ≤ L * |x - y|)
    {M : ℕ} (hM : 1 ≤ M) (j : n) :
    |(Polynomial.aeval H (korovkinChebyshevPoly M g)) j j -
        ∫ x in Set.Ioi (0 : ℝ), g x ∂(localDensityOfStates H j)| ≤ 6 * L / (M : ℝ) := by
  set Q : ℝ[X] := korovkinChebyshevPoly M g
  have hQ0 : Q.eval 0 = 0 := by
    rw [show Q = korovkinChebyshevPoly M g from rfl, korovkinChebyshevPoly_def,
      chebyshevCoeff_even_eq_zero_of_odd hg_odd Even.zero, Polynomial.eval_add,
      Polynomial.eval_C, mul_zero, zero_add, ← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C]
    by_cases hm : Even m
    · rw [chebyshevCoeff_even_eq_zero_of_odd hg_odd hm, mul_zero, zero_mul]
    · obtain ⟨r, rfl⟩ := Nat.not_even_iff_odd.mp hm
      rw [Polynomial.Chebyshev.T_eval_zero_of_odd (R := ℝ) ⟨r, by push_cast; ring⟩, mul_zero]
  rw [← cfc_polynomial_eval_eq_aeval hH.isHermitian Q, cfc_diag_eq_sum hH.isHermitian,
    ← MeasureTheory.integral_indicator measurableSet_Ioi,
    integral_localDensityOfStates hH.isHermitian j, cfc_diag_eq_sum hH.isHermitian,
    ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
    (by rw [← Finset.sum_mul, row_eigenvectorUnitary_sq_sum hH.isHermitian j, one_mul]))
  rw [abs_mul, abs_of_nonneg (sq_nonneg _)]; refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have hmem := eigenvalues_mem_Icc_zero_one hH hH1 i
  rcases eq_or_lt_of_le hmem.1 with h0 | hpos
  · rw [← h0, hQ0, Set.indicator_of_notMem (Set.notMem_Ioi.mpr le_rfl), sub_zero, abs_zero]
    positivity
  · rw [Set.indicator_of_mem hpos, abs_sub_comm]
    exact abs_sub_korovkinChebyshevPoly_eval_le hL hg_lip hM ⟨by linarith [hmem.1], hmem.2⟩

private lemma expected_abs_sub_kidHistogramEst_of_poly_range {n Ω : Type*} [Fintype n]
    [DecidableEq n] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {H : Matrix n n ℝ} (hH : H.PosSemidef) (hH1 : H ≤ 1) {Δh : ℝ} (hΔh : 0 < Δh) {g : ℝ → ℝ}
    (hg_odd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, g (-x) = -g x) {L : ℝ} (hL : 0 ≤ L)
    (hg_lip : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1, |g x - g y| ≤ L * |x - y|)
    {M Nz : ℕ} (hM : 1 ≤ M) (hNz : 0 < Nz) {a b : ℝ} (hab : 0 ≤ a + b)
    (hQ_range : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      -a ≤ (korovkinChebyshevPoly M g).eval x ∧ (korovkinChebyshevPoly M g).eval x ≤ b)
    {Z : Ω → Matrix n (Fin Nz) ℝ}
    (hindep : iIndepFun (fun p : n × Fin Nz ↦ fun ω ↦ Z ω p.1 p.2) P)
    (hmeas : ∀ j s, Measurable fun ω ↦ Z ω j s) (hmean : ∀ j s, ∫ ω, Z ω j s ∂P = 0)
    (hrad : ∀ j s, ∀ᵐ ω ∂P, (Z ω j s) ^ 2 = 1) (j : n) :
    ∫ ω, |kidHistogramEst Δh g M Nz H (Z ω) j -
        (1 / Δh) * ∫ x in Set.Ioi 0, g x ∂(localDensityOfStates H j)| ∂P ≤
      (1 / Δh) * (6 * L / (M : ℝ) + ((a + b) / 2) / Real.sqrt (Nz : ℝ)) := by
  set Q : ℝ[X] := korovkinChebyshevPoly M g; set X : Matrix n n ℝ := Polynomial.aeval H Q
  set I_g : ℝ := ∫ x in Set.Ioi 0, g x ∂(localDensityOfStates H j)
  have hvar_bd := expected_abs_sub_hutchinsonDiagMatrixEst_le X hNz hindep hmeas hmean hrad
    (div_nonneg hab zero_le_two) (row_sum_sq_aeval_le hH hH1 Q hQ_range j)
  have hbias_bd : |X j j - I_g| ≤ 6 * L / (M : ℝ) :=
    abs_aeval_korovkin_diag_sub_integral_le hH hH1 hg_odd hL hg_lip hM j
  have hint_est : Integrable (fun ω ↦ |hutchinsonDiagMatrixEst X (Z ω) j - X j j|) P := by
    refine Integrable.of_bound ((continuous_abs.measurable.comp
      ((measurable_hutchinsonDiagMatrixEst X hmeas j).sub_const _)).aestronglyMeasurable)
      ((∑ k : n, |X j k|) + |X j j|) ?_
    filter_upwards [ae_abs_hutchinsonDiagMatrixEst_le X hNz hrad j] with ω hω
    rw [Real.norm_eq_abs, abs_abs]; exact (abs_sub _ _).trans (add_le_add_left hω _)
  have hint_lhs : Integrable
      (fun ω ↦ |kidHistogramEst Δh g M Nz H (Z ω) j - (1 / Δh) * I_g|) P := by
    refine Integrable.of_bound ((continuous_abs.measurable.comp ((measurable_const.mul
      (measurable_hutchinsonDiagMatrixEst X hmeas j)).sub_const _)).aestronglyMeasurable)
      ((1 / Δh) * ((∑ k : n, |X j k|) + |I_g|)) ?_
    filter_upwards [ae_abs_hutchinsonDiagMatrixEst_le X hNz hrad j] with ω hω
    rw [Real.norm_eq_abs, abs_abs, kidHistogramEst_def, kidKPMDiagEst_def, ← mul_sub, abs_mul,
      abs_of_nonneg (one_div_nonneg.mpr hΔh.le)]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hω le_rfl))
      (one_div_nonneg.mpr hΔh.le)
  calc ∫ ω, |kidHistogramEst Δh g M Nz H (Z ω) j - (1 / Δh) * I_g| ∂P
      ≤ ∫ ω, (1 / Δh) * (|hutchinsonDiagMatrixEst X (Z ω) j - X j j| + |X j j - I_g|) ∂P :=
        integral_mono hint_lhs ((hint_est.add (integrable_const _)).const_mul _) fun ω ↦ by
          rw [kidHistogramEst_def, kidKPMDiagEst_def, ← mul_sub, abs_mul,
            abs_of_nonneg (one_div_nonneg.mpr hΔh.le)]
          exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (one_div_nonneg.mpr hΔh.le)
    _ = (1 / Δh) * (∫ ω, |hutchinsonDiagMatrixEst X (Z ω) j - X j j| ∂P + |X j j - I_g|) := by
        rw [integral_const_mul, integral_add hint_est (integrable_const _), integral_const,
          probReal_univ, one_smul]
    _ ≤ (1 / Δh) * (((a + b) / 2) / Real.sqrt (Nz : ℝ) + 6 * L / (M : ℝ)) := by gcongr
    _ = (1 / Δh) * (6 * L / (M : ℝ) + ((a + b) / 2) / Real.sqrt (Nz : ℝ)) := by ring

/-- **Eq. `(4.16)` (`\eqref{eq:err1}`, `ex_article.tex`, line 524)**: expected error bound for the
KID KPM histogram estimator on `(0, ∞)` when `0 ≤ H ≤ 1` and `g` is odd, Lipschitz, and bounded
on `[-1, 1]` (no monotonicity assumption required). -/
theorem expected_abs_sub_kidHistogramEst_le {n Ω : Type*} [Fintype n] [DecidableEq n]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {H : Matrix n n ℝ}
    (hH : H.PosSemidef) (hH1 : H ≤ 1) {Δh : ℝ} (hΔh : 0 < Δh) {g : ℝ → ℝ}
    (hg_odd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, g (-x) = -g x) {L : ℝ} (hL : 0 ≤ L)
    (hg_lip : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1, |g x - g y| ≤ L * |x - y|)
    {K_inf : ℝ} (hK : 0 ≤ K_inf) (hg_bd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |g x| ≤ K_inf) {M Nz : ℕ}
    (hM : 1 ≤ M) (hNz : 0 < Nz) {Z : Ω → Matrix n (Fin Nz) ℝ}
    (hindep : iIndepFun (fun p : n × Fin Nz ↦ fun ω ↦ Z ω p.1 p.2) P)
    (hmeas : ∀ j s, Measurable fun ω ↦ Z ω j s) (hmean : ∀ j s, ∫ ω, Z ω j s ∂P = 0)
    (hrad : ∀ j s, ∀ᵐ ω ∂P, (Z ω j s) ^ 2 = 1) (j : n) :
    ∫ ω, |kidHistogramEst Δh g M Nz H (Z ω) j -
        (1 / Δh) * ∫ x in Set.Ioi 0, g x ∂(localDensityOfStates H j)| ∂P ≤
      (1 / Δh) * (6 * L / (M : ℝ) + K_inf / Real.sqrt (Nz : ℝ)) := by
  have hQ_range : ∀ x ∈ Set.Icc (0 : ℝ) 1, -K_inf ≤ (korovkinChebyshevPoly M g).eval x ∧
      (korovkinChebyshevPoly M g).eval x ≤ K_inf := fun x hx ↦
    abs_le.mp (abs_korovkinChebyshevPoly_eval_le (continuousOn_of_lipschitz_Icc hL hg_lip) hg_bd M
      ⟨by linarith [hx.1], hx.2⟩)
  exact (expected_abs_sub_kidHistogramEst_of_poly_range hH hH1 hΔh hg_odd hL hg_lip hM hNz
    (add_nonneg hK hK) hQ_range hindep hmeas hmean hrad j).trans_eq (by ring)

/-- Sharper **Eq. `(4.16)`** for odd Lipschitz functions that are additionally monotone on
`[0, 1]`, improving the variance numerator from `K_inf` to `2 * K_inf / π`. -/
theorem expected_abs_sub_kidHistogramEst_monotone_le {n Ω : Type*} [Fintype n] [DecidableEq n]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {H : Matrix n n ℝ}
    (hH : H.PosSemidef) (hH1 : H ≤ 1) {Δh : ℝ} (hΔh : 0 < Δh) {g : ℝ → ℝ}
    (hg_odd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, g (-x) = -g x)
    (hg_mono : MonotoneOn g (Set.Icc (0 : ℝ) 1)) {L : ℝ} (hL : 0 ≤ L)
    (hg_lip : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1, |g x - g y| ≤ L * |x - y|)
    {K_inf : ℝ} (hK : 0 ≤ K_inf) (hg_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, g x ≤ K_inf) {M Nz : ℕ}
    (hM : 1 ≤ M) (hNz : 0 < Nz) {Z : Ω → Matrix n (Fin Nz) ℝ}
    (hindep : iIndepFun (fun p : n × Fin Nz ↦ fun ω ↦ Z ω p.1 p.2) P)
    (hmeas : ∀ j s, Measurable fun ω ↦ Z ω j s) (hmean : ∀ j s, ∫ ω, Z ω j s ∂P = 0)
    (hrad : ∀ j s, ∀ᵐ ω ∂P, (Z ω j s) ^ 2 = 1) (j : n) :
    ∫ ω, |kidHistogramEst Δh g M Nz H (Z ω) j -
        (1 / Δh) * ∫ x in Set.Ioi 0, g x ∂(localDensityOfStates H j)| ∂P ≤
      (1 / Δh) * (6 * L / (M : ℝ) + 2 * K_inf / (Real.pi * Real.sqrt (Nz : ℝ))) := by
  have hg_cont : ContinuousOn g (Set.Icc (-1 : ℝ) 1) := continuousOn_of_lipschitz_Icc hL hg_lip
  have hg0 : g 0 = 0 := by have h := hg_odd 0 ⟨by norm_num, by norm_num⟩; simp at h; linarith
  have hg_le_all : ∀ x ∈ Set.Icc (-1 : ℝ) 1, g x ≤ K_inf := fun x hx ↦ by
    rcases le_or_gt 0 x with hx0 | hx0
    · exact hg_bd x ⟨hx0, hx.2⟩
    · have hmem_nx : -x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hx.1]⟩
      have hnn : g 0 ≤ g (-x) := hg_mono ⟨le_rfl, zero_le_one⟩ hmem_nx hmem_nx.1
      rw [hg0, hg_odd x hx] at hnn; linarith
  have hQ_range : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      -((4 / Real.pi - 1) * K_inf) ≤ (korovkinChebyshevPoly M g).eval x ∧
        (korovkinChebyshevPoly M g).eval x ≤ K_inf := fun x hx ↦
    ⟨by simpa only [neg_mul] using
        korovkinChebyshevPoly_eval_ge_neg_margin hK hg_cont hg_odd hg_mono hg_bd hM hx,
      korovkinChebyshevPoly_eval_le hg_cont hg_le_all M ⟨by linarith [hx.1], hx.2⟩⟩
  have hab : 0 ≤ (4 / Real.pi - 1) * K_inf + K_inf :=
    (mul_nonneg (div_nonneg zero_le_four Real.pi_pos.le) hK).trans_eq (by ring)
  exact (expected_abs_sub_kidHistogramEst_of_poly_range hH hH1 hΔh hg_odd hL hg_lip hM hNz
    hab hQ_range hindep hmeas hmean hrad j).trans_eq
    (by rw [show ((4 / Real.pi - 1) * K_inf + K_inf) / 2 = 2 * K_inf / Real.pi by ring, div_div])

/-- Mollified symmetrized local density of states `(1 / Δh) ∫ K_moll((μ - x) / Δh) dμ̃_j(x | H)`
(`ex_article.tex`, Eq. `(4.16)`). -/
def symmetrizedLDoSMollified {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℝ) (j : n)
    (K_moll : ℝ → ℝ) (Δh μ : ℝ) : ℝ :=
  (1 / Δh) * ((∫ x, K_moll ((μ - x) / Δh) ∂(symmetrizedLDoSPos H j)) -
    (∫ x, K_moll ((μ - x) / Δh) ∂(symmetrizedLDoSNeg H j)))

/-- Definitional formula for `symmetrizedLDoSMollified`. -/
theorem symmetrizedLDoSMollified_def {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℝ)
    (j : n) (K_moll : ℝ → ℝ) (Δh μ : ℝ) :
    symmetrizedLDoSMollified H j K_moll Δh μ =
      (1 / Δh) * ((∫ x, K_moll ((μ - x) / Δh) ∂(symmetrizedLDoSPos H j)) -
        (∫ x, K_moll ((μ - x) / Δh) ∂(symmetrizedLDoSNeg H j))) := by rfl

/-- Reduction of `symmetrizedLDoSMollified` to the odd difference kernel
`K_moll((μ - x) / Δh) - K_moll((μ + x) / Δh)` integrated over `(0, ∞)` against
`localDensityOfStates H j`. -/
theorem symmetrizedLDoSMollified_eq_integral_Ioi {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℝ) (j : n) (K_moll : ℝ → ℝ) (Δh μ : ℝ) :
    symmetrizedLDoSMollified H j K_moll Δh μ =
      (1 / Δh) * ∫ x in Set.Ioi 0,
        (K_moll ((μ - x) / Δh) - K_moll ((μ + x) / Δh)) ∂(localDensityOfStates H j) := by
  rw [symmetrizedLDoSMollified_def, integral_symmetrizedLDoS]; simp_rw [sub_neg_eq_add]

/-- **Eq. `(4.16)` (mollified LDoS)**: expected error of `kidHistogramEst` against
`symmetrizedLDoSMollified` for any nonnegative bounded Lipschitz mollifier `K_moll` (without
assuming monotonicity of `x ↦ K_moll((μ - x)/Δh) - K_moll((μ + x)/Δh)`). -/
theorem expected_abs_sub_kidHistogramEst_mollified_le {n Ω : Type*} [Fintype n] [DecidableEq n]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {H : Matrix n n ℝ}
    (hH : H.PosSemidef) (hH1 : H ≤ 1) {K_moll : ℝ → ℝ} {Δh μ K_inf L_K : ℝ} (hΔh : 0 < Δh)
    (hK : 0 ≤ K_inf) (hK_bd : ∀ u : ℝ, 0 ≤ K_moll u ∧ K_moll u ≤ K_inf) (hLK : 0 ≤ L_K)
    (hK_lip : ∀ u v : ℝ, |K_moll u - K_moll v| ≤ L_K * |u - v|) {M Nz : ℕ} (hM : 1 ≤ M)
    (hNz : 0 < Nz) {Z : Ω → Matrix n (Fin Nz) ℝ}
    (hindep : iIndepFun (fun p : n × Fin Nz ↦ fun ω ↦ Z ω p.1 p.2) P)
    (hmeas : ∀ j s, Measurable fun ω ↦ Z ω j s) (hmean : ∀ j s, ∫ ω, Z ω j s ∂P = 0)
    (hrad : ∀ j s, ∀ᵐ ω ∂P, (Z ω j s) ^ 2 = 1) (j : n) :
    ∫ ω, |kidHistogramEst Δh
        (fun x ↦ K_moll ((μ - x) / Δh) - K_moll ((μ + x) / Δh)) M Nz H (Z ω) j -
        symmetrizedLDoSMollified H j K_moll Δh μ| ∂P ≤
      (1 / Δh) * (6 * (2 * L_K / Δh) / (M : ℝ) + K_inf / Real.sqrt (Nz : ℝ)) := by
  let g : ℝ → ℝ := fun x ↦ K_moll ((μ - x) / Δh) - K_moll ((μ + x) / Δh)
  have hg_odd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, g (-x) = -g x := fun x _ ↦ by
    dsimp only [g]; rw [sub_neg_eq_add, ← sub_eq_add_neg]; ring
  have hg_lip : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      |g x - g y| ≤ (2 * L_K / Δh) * |x - y| := fun x _ y _ ↦ by
    have h1 := (hK_lip ((μ - x) / Δh) ((μ - y) / Δh)).trans_eq (by
      rw [← sub_div, abs_div, abs_of_pos hΔh, show μ - x - (μ - y) = -(x - y) by ring, abs_neg])
    have h2 := (hK_lip ((μ + x) / Δh) ((μ + y) / Δh)).trans_eq (by
      rw [← sub_div, abs_div, abs_of_pos hΔh, show μ + x - (μ + y) = x - y by ring])
    have hdiff : g x - g y = (K_moll ((μ - x) / Δh) - K_moll ((μ - y) / Δh)) -
        (K_moll ((μ + x) / Δh) - K_moll ((μ + y) / Δh)) := by simp only [g]; ring
    exact hdiff ▸ (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  have hg_bd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |g x| ≤ K_inf := fun x _ ↦
    abs_le.mpr ⟨by linarith [(hK_bd ((μ - x) / Δh)).1, (hK_bd ((μ + x) / Δh)).2],
      by linarith [(hK_bd ((μ - x) / Δh)).2, (hK_bd ((μ + x) / Δh)).1]⟩
  rw [symmetrizedLDoSMollified_eq_integral_Ioi]
  exact expected_abs_sub_kidHistogramEst_le hH hH1 hΔh hg_odd (by positivity) hg_lip hK hg_bd hM
    hNz hindep hmeas hmean hrad j

end HutchinsonAndEq416

section GERApproximationAndTheorem45

/-- Odd piecewise-linear ramp function `gerRamp δ_gap` clamping `x / δ_gap` to `[-1, 1]`. -/
def gerRamp (δ_gap x : ℝ) : ℝ :=
  if x ≤ -δ_gap then -1 else if x ≤ δ_gap then x / δ_gap else 1

/-- Definitional formula for `gerRamp`. -/
theorem gerRamp_def (δ_gap x : ℝ) :
    gerRamp δ_gap x = if x ≤ -δ_gap then -1 else if x ≤ δ_gap then x / δ_gap else 1 := by rfl

private lemma gerRamp_eq_max_min {δ_gap : ℝ} (hδ : 0 < δ_gap) (x : ℝ) :
    gerRamp δ_gap x = max (-1 : ℝ) (min 1 (x / δ_gap)) := by
  rw [gerRamp_def]; split_ifs with h1 h2
  · rw [min_eq_right (by linarith [(div_le_iff₀ hδ).mpr (by linarith : x ≤ -1 * δ_gap)]),
      max_eq_left ((div_le_iff₀ hδ).mpr (by linarith))]
  · rw [min_eq_right ((div_le_iff₀ hδ).mpr (by linarith)),
      max_eq_right ((le_div_iff₀ hδ).mpr (by linarith))]
  · rw [min_eq_left ((le_div_iff₀ hδ).mpr (by linarith)), max_eq_right (by norm_num)]

/-- `gerRamp δ_gap` is an odd function on `ℝ` for `0 < δ_gap`. -/
theorem gerRamp_neg {δ_gap : ℝ} (hδ : 0 < δ_gap) (x : ℝ) :
    gerRamp δ_gap (-x) = -gerRamp δ_gap x := by
  rw [gerRamp_eq_max_min hδ, gerRamp_eq_max_min hδ, neg_div]
  simp only [max_def, min_def]; split_ifs <;> linarith

/-- `gerRamp δ_gap` is monotone on `ℝ` for `0 < δ_gap`. -/
theorem gerRamp_monotone {δ_gap : ℝ} (hδ : 0 < δ_gap) : Monotone (gerRamp δ_gap) := by
  intro _ _ hxy; rw [gerRamp_eq_max_min hδ, gerRamp_eq_max_min hδ]
  exact max_le_max_left (-1) (min_le_min_left 1 (div_le_div_of_nonneg_right hxy hδ.le))

/-- `gerRamp δ_gap x ≥ 0` for `0 ≤ x` and `0 < δ_gap`. -/
theorem gerRamp_nonneg {δ_gap x : ℝ} (hδ : 0 < δ_gap) (hx : 0 ≤ x) : 0 ≤ gerRamp δ_gap x := by
  rw [gerRamp_def]; split_ifs <;> [linarith; exact div_nonneg hx hδ.le; exact zero_le_one]

/-- `gerRamp δ_gap x ≤ 1` for all `x` and `0 < δ_gap`. -/
theorem gerRamp_le_one {δ_gap : ℝ} (hδ : 0 < δ_gap) (x : ℝ) : gerRamp δ_gap x ≤ 1 := by
  rw [gerRamp_eq_max_min hδ]; exact max_le (by norm_num) (min_le_left _ _)

/-- `gerRamp δ_gap x = 1` whenever `δ_gap ≤ x` (`0 < δ_gap`). -/
theorem gerRamp_eq_one {δ_gap x : ℝ} (hδ : 0 < δ_gap) (hx : δ_gap ≤ x) : gerRamp δ_gap x = 1 := by
  rw [gerRamp_eq_max_min hδ, min_eq_left ((le_div_iff₀ hδ).mpr (by linarith)),
    max_eq_right (by norm_num)]

/-- `gerRamp δ_gap` is `(1 / δ_gap)`-Lipschitz on `ℝ`. -/
theorem gerRamp_lipschitz {δ_gap : ℝ} (hδ : 0 < δ_gap) (x y : ℝ) :
    |gerRamp δ_gap x - gerRamp δ_gap y| ≤ (1 / δ_gap) * |x - y| := by
  rw [gerRamp_eq_max_min hδ, gerRamp_eq_max_min hδ, max_comm (-1), max_comm (-1)]
  have hmin : ∀ b u v : ℝ, |min b u - min b v| ≤ |u - v| := fun b u v ↦ by
    simp only [min_def]; split_ifs <;> exact abs_le.mpr
      ⟨by linarith [neg_le_abs (u - v), abs_nonneg (u - v)],
       by linarith [le_abs_self (u - v), abs_nonneg (u - v)]⟩
  exact (abs_max_sub_max_le_abs _ _ _).trans ((hmin _ _ _).trans_eq
    (by rw [← sub_div, abs_div, abs_of_pos hδ]; ring))

/-- Restriction of `gerRamp_lipschitz` to `[-1, 1]`. -/
theorem gerRamp_lipschitzOn_Icc {δ_gap : ℝ} (hδ : 0 < δ_gap) :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      |gerRamp δ_gap x - gerRamp δ_gap y| ≤ (1 / δ_gap) * |x - y| :=
  fun x _ y _ ↦ gerRamp_lipschitz hδ x y

/-- `kidScaledOperator (weightedDownLaplacian K w (k + 1)) lamMax` is positive semidefinite. -/
theorem posSemidef_kidScaledOperator_down {ι : Type*} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    (w : SimplexWeight K) (k : ℕ) {lamMax : ℝ} (hlam : 0 ≤ lamMax) :
    (kidScaledOperator (weightedDownLaplacian K w (k + 1)) lamMax).PosSemidef :=
  posSemidef_kidScaledOperator (posSemidef_weightedDownLaplacian K w (k + 1)) hlam

/-- If `L_down ≤ lamMax • 1` (`0 < lamMax`), then `kidScaledOperator L_down lamMax ≤ 1`. -/
theorem kidScaledOperator_le_one {n : Type*} [DecidableEq n] {L_down : Matrix n n ℝ}
    {lamMax : ℝ} (hlam : 0 < lamMax) (hle : L_down ≤ lamMax • (1 : Matrix n n ℝ)) :
    kidScaledOperator L_down lamMax ≤ 1 := by
  rw [kidScaledOperator_def, Matrix.le_iff]
  have hsm := (Matrix.le_iff.mp hle).smul (inv_nonneg.mpr hlam.le)
  rwa [smul_sub, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul] at hsm

/-- Scaling law for the matrix Moore–Penrose pseudoinverse: `(c • M).pinv = c⁻¹ • M.pinv`. -/
theorem pinv_smul {m n : Type*} [Fintype m] [Fintype n] (c : ℝ) (M : Matrix m n ℝ) :
    (c • M).pinv = c⁻¹ • M.pinv := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [zero_smul, _root_.inv_zero, Matrix.pinv_zero]
  · symm; refine Matrix.eq_pinv_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
    · simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_pinv_mul_self]
      rw [show c * (c⁻¹ * c) = c by field_simp [hc]]
    · simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.pinv_mul_self_mul_pinv]
      rw [show c⁻¹ * (c * c⁻¹) = c⁻¹ by field_simp [hc]]
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]
      exact Matrix.isHermitian_mul_pinv M
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]
      exact Matrix.isHermitian_pinv_mul M

/-- Spectral-gap representation of `weightedGER` via `gerRamp` on `kidScaledOperator`. -/
theorem integral_gerRamp_localDensityOfStates_eq_weightedGER {ι : Type*} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)] (w : SimplexWeight K)
    (k : ℕ) {lamMax δ_gap : ℝ} (hlam : 0 < lamMax) (hδ : 0 < δ_gap)
    (hgap : ∀ i : K.RealizationCell (k + 1),
      (posSemidef_kidScaledOperator_down K w k hlam.le).isHermitian.eigenvalues i ≠ 0 →
      δ_gap ≤ (posSemidef_kidScaledOperator_down K w k hlam.le).isHermitian.eigenvalues i)
    (σ : K.RealizationCell (k + 1)) :
    ∫ x in Set.Ioi (0 : ℝ), gerRamp δ_gap x
        ∂(localDensityOfStates (kidScaledOperator (weightedDownLaplacian K w (k + 1)) lamMax) σ) =
      weightedGER K w k σ := by
  set D := weightedDownLaplacian K w (k + 1); set H := kidScaledOperator D lamMax
  have hH_psd : H.PosSemidef := posSemidef_kidScaledOperator_down K w k hlam.le
  have hH_herm : H.IsHermitian := hH_psd.isHermitian
  have hD_herm : D.IsHermitian := (posSemidef_weightedDownLaplacian K w (k + 1)).isHermitian
  set φ : ℝ → ℝ := Set.indicator ({0}ᶜ : Set ℝ) (1 : ℝ → ℝ)
  have hcfc_ramp :
      (cfc (Set.indicator (Set.Ioi (0 : ℝ)) (gerRamp δ_gap)) H) σ σ = (cfc φ H) σ σ := by
    rw [cfc_diag_eq_sum hH_herm, cfc_diag_eq_sum hH_herm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : hH_herm.eigenvalues i = 0
    · simp [hi, φ]
    · rw [Set.indicator_of_mem (lt_of_le_of_ne (hH_psd.eigenvalues_nonneg i) (Ne.symm hi)),
        gerRamp_eq_one hδ (hgap i hi)]
      dsimp only [φ]; rw [Set.indicator_of_mem (Set.mem_compl_singleton_iff.mpr hi)]; rfl
  have hH_eq_cfc : H = cfc (fun x : ℝ ↦ lamMax⁻¹ * x) D := by
    rw [show H = kidScaledOperator D lamMax from rfl, kidScaledOperator_def,
      cfc_const_mul lamMax⁻¹ (fun x : ℝ ↦ x) D (D.finite_real_spectrum.continuousOn _),
      cfc_id' ℝ D]
  have hcfc_scale : cfc φ H = cfc φ D := by
    have hcomp := @cfc_comp ℝ _ IsSelfAdjoint _ _ _ _ _ _ _ _ _ _ _ φ (fun x : ℝ ↦ lamMax⁻¹ * x) D
      hD_herm ((D.finite_real_spectrum.image _).continuousOn _)
      (D.finite_real_spectrum.continuousOn _)
    rw [← hH_eq_cfc] at hcomp; rw [← hcomp]; refine cfc_congr fun x _ ↦ ?_
    by_cases hx : x = 0 <;> simp [φ, hx, hlam.ne']
  rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
    integral_localDensityOfStates hH_herm σ, hcfc_ramp, hcfc_scale,
    ← integral_localDensityOfStates hD_herm σ,
    MeasureTheory.integral_indicator (measurableSet_singleton (0 : ℝ)).compl]
  simp only [Pi.one_apply]; exact (weightedGER_eq_integral_localDensityOfStates K w k σ).symm

private lemma thm_error_fixed_denom_of_est {ι Ω : Type*} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)] (w : SimplexWeight K)
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ)
    (hdense : signedSimplexCount K ((k : ℤ) - 1) + (K.bettiNumber ℝ k : ℝ) ≤
      (K.faceCount k : ℝ) / 2)
    (hm_k : 0 < K.faceCount k) (hm_k1 : 0 < K.faceCount (k + 1))
    {H : Matrix (K.RealizationCell (k + 1)) (K.RealizationCell (k + 1)) ℝ}
    {g : ℝ → ℝ} {L C_var : ℝ} (σ : K.RealizationCell (k + 1))
    (hg_eq : ∫ x in Set.Ioi (0 : ℝ), g x ∂(localDensityOfStates H σ) = weightedGER K w k σ)
    {δ : ℝ} (hδ : 0 < δ) {M Nz : ℕ} (hM1 : 1 ≤ M)
    (hM : 24 * L * ((K.faceCount (k + 1) : ℝ) / (δ * (K.faceCount k : ℝ))) ≤ (M : ℝ))
    (hNz1 : 0 < Nz) (hNz : (16 * C_var ^ 2) *
      ((K.faceCount (k + 1) : ℝ) ^ 2 / (δ ^ 2 * (K.faceCount k : ℝ) ^ 2)) ≤ (Nz : ℝ))
    [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → Matrix (K.RealizationCell (k + 1)) (Fin Nz) ℝ}
    (hest : ∫ ω, |kidHistogramEst 1 g M Nz H (Z ω) σ -
        (1 / 1) * ∫ x in Set.Ioi (0 : ℝ), g x ∂(localDensityOfStates H σ)| ∂P ≤
      (1 / 1) * (6 * L / (M : ℝ) + C_var / Real.sqrt (Nz : ℝ))) :
    let pHat := fun ω ↦
      kidKPMDiagEst g M Nz H (Z ω) σ / ∑ τ : K.RealizationCell (k + 1), weightedGER K w k τ
    ∫ ω, |pHat ω - gerSamplingProb K w k σ| ∂P ≤ δ / (K.faceCount (k + 1) : ℝ) := by
  intro pHat
  set S : ℝ := ∑ τ : K.RealizationCell (k + 1), weightedGER K w k τ
  set mk : ℝ := (K.faceCount k : ℝ); set mk1 : ℝ := (K.faceCount (k + 1) : ℝ)
  have hmk : 0 < mk := Nat.cast_pos.mpr hm_k; have hmk1 : 0 < mk1 := Nat.cast_pos.mpr hm_k1
  have hS_ge : mk / 2 ≤ S := half_faceCount_le_sum_weightedGER_of_dense K hw k hdense
  have hS_pos : 0 < S := lt_of_lt_of_le (half_pos hmk) hS_ge
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hM1
  have hNz_pos : (0 : ℝ) < (Nz : ℝ) := by exact_mod_cast hNz1
  have hbias : 6 * L / (M : ℝ) ≤ (δ / (2 * mk1)) * (mk / 2) := by
    rw [div_le_iff₀ hM_pos]
    have hmul := mul_le_mul_of_nonneg_left hM (show 0 ≤ δ * mk / (4 * mk1) by positivity)
    rw [show δ * mk / (4 * mk1) * (24 * L * (mk1 / (δ * mk))) = 6 * L by
      field_simp [hδ.ne', hmk.ne', hmk1.ne']; ring] at hmul
    exact hmul.trans_eq (by ring)
  have hvar : C_var / Real.sqrt (Nz : ℝ) ≤ (δ / (2 * mk1)) * (mk / 2) := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    rw [div_pow, Real.sq_sqrt hNz_pos.le, div_le_iff₀ hNz_pos]
    have hmul := mul_le_mul_of_nonneg_left hNz
      (show 0 ≤ δ ^ 2 * mk ^ 2 / (16 * mk1 ^ 2) by positivity)
    rw [show (δ ^ 2 * mk ^ 2 / (16 * mk1 ^ 2)) *
        ((16 * C_var ^ 2) * (mk1 ^ 2 / (δ ^ 2 * mk ^ 2))) = C_var ^ 2 by
      field_simp [hδ.ne', hmk.ne', hmk1.ne']] at hmul
    exact hmul.trans_eq (by ring)
  rw [show (fun ω ↦ |pHat ω - gerSamplingProb K w k σ|) = fun ω ↦ S⁻¹ *
      |kidHistogramEst 1 g M Nz H (Z ω) σ -
        (1 / 1) * ∫ x in Set.Ioi (0 : ℝ), g x ∂(localDensityOfStates H σ)| by
    funext ω; rw [show pHat ω = kidKPMDiagEst g M Nz H (Z ω) σ / S from rfl, gerSamplingProb_def,
      ← sub_div, abs_div, abs_of_pos hS_pos, kidHistogramEst_def, one_div_one, one_mul, one_mul,
      hg_eq, div_eq_inv_mul], integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (hest.trans (show _ ≤ (δ / mk1) * (mk / 2) by
    rw [one_div_one, one_mul]; exact (add_le_add hbias hvar).trans_eq (by ring)))
    (inv_nonneg.mpr hS_pos.le)).trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hS_ge (by positivity)) (inv_nonneg.mpr hS_pos.le)).trans_eq ?_)
  rw [← mul_assoc, mul_comm S⁻¹ (δ / mk1), mul_assoc, inv_mul_cancel₀ hS_pos.ne', mul_one]

/-- **Repaired Theorem 4.5 (`\label{thm:error}`, fixed-denominator expectation bound)**:
under density `m_{k-1} + β_k ≤ m_k / 2`, `M ≥ 24 L m_{k+1} / (δ m_k)`, and
`N_z ≥ 16 K_inf² m_{k+1}² / (δ² m_k²)`, `𝔼[|p̂_σ - p_σ|] ≤ δ / m_{k+1}` for odd Lipschitz `g`. -/
theorem thm_error_fixed_denom {ι Ω : Type*} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (w : SimplexWeight K)
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ)
    (hdense : signedSimplexCount K ((k : ℤ) - 1) + (K.bettiNumber ℝ k : ℝ) ≤
      (K.faceCount k : ℝ) / 2)
    (hm_k : 0 < K.faceCount k) (hm_k1 : 0 < K.faceCount (k + 1))
    {H : Matrix (K.RealizationCell (k + 1)) (K.RealizationCell (k + 1)) ℝ}
    (hH : H.PosSemidef) (hH1 : H ≤ 1) {g : ℝ → ℝ}
    (hg_odd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, g (-x) = -g x) {L : ℝ} (hL : 0 ≤ L)
    (hg_lip : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1, |g x - g y| ≤ L * |x - y|)
    {K_inf : ℝ} (hK : 0 ≤ K_inf) (hg_bd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |g x| ≤ K_inf)
    (σ : K.RealizationCell (k + 1))
    (hg_eq : ∫ x in Set.Ioi (0 : ℝ), g x ∂(localDensityOfStates H σ) = weightedGER K w k σ)
    {δ : ℝ} (hδ : 0 < δ) {M Nz : ℕ} (hM1 : 1 ≤ M)
    (hM : 24 * L * ((K.faceCount (k + 1) : ℝ) / (δ * (K.faceCount k : ℝ))) ≤ (M : ℝ))
    (hNz1 : 0 < Nz) (hNz : (16 * K_inf ^ 2) *
      ((K.faceCount (k + 1) : ℝ) ^ 2 / (δ ^ 2 * (K.faceCount k : ℝ) ^ 2)) ≤ (Nz : ℝ))
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → Matrix (K.RealizationCell (k + 1)) (Fin Nz) ℝ}
    (hindep : iIndepFun (fun p : K.RealizationCell (k + 1) × Fin Nz ↦ fun ω ↦ Z ω p.1 p.2) P)
    (hmeas : ∀ j s, Measurable fun ω ↦ Z ω j s) (hmean : ∀ j s, ∫ ω, Z ω j s ∂P = 0)
    (hrad : ∀ j s, ∀ᵐ ω ∂P, (Z ω j s) ^ 2 = 1) :
    let pHat := fun ω ↦
      kidKPMDiagEst g M Nz H (Z ω) σ / ∑ τ : K.RealizationCell (k + 1), weightedGER K w k τ
    ∫ ω, |pHat ω - gerSamplingProb K w k σ| ∂P ≤ δ / (K.faceCount (k + 1) : ℝ) :=
  thm_error_fixed_denom_of_est K w hw k hdense hm_k hm_k1 σ hg_eq hδ hM1 hM hNz1 hNz
    (expected_abs_sub_kidHistogramEst_le hH hH1 one_pos hg_odd hL hg_lip hK hg_bd hM1 hNz1
      hindep hmeas hmean hrad σ)

/-- Specialization of fixed-denominator Theorem 4.5 to `g = gerRamp δ_gap` and
`kidScaledOperator` (using `expected_abs_sub_kidHistogramEst_monotone_le` with `64 / π²`). -/
theorem thm_error_gerRamp_fixed_denom {ι Ω : Type*} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)] (w : SimplexWeight K)
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ)
    (hdense : signedSimplexCount K ((k : ℤ) - 1) + (K.bettiNumber ℝ k : ℝ) ≤
      (K.faceCount k : ℝ) / 2)
    (hm_k : 0 < K.faceCount k) (hm_k1 : 0 < K.faceCount (k + 1))
    {lamMax δ_gap : ℝ} (hlam : 0 < lamMax)
    (hle : weightedDownLaplacian K w (k + 1) ≤ lamMax • 1) (hδ_gap : 0 < δ_gap)
    (hgap : ∀ i : K.RealizationCell (k + 1),
      (posSemidef_kidScaledOperator_down K w k hlam.le).isHermitian.eigenvalues i ≠ 0 →
      δ_gap ≤ (posSemidef_kidScaledOperator_down K w k hlam.le).isHermitian.eigenvalues i)
    (σ : K.RealizationCell (k + 1)) {δ : ℝ} (hδ : 0 < δ) {M Nz : ℕ} (hM1 : 1 ≤ M)
    (hM : 24 * (1 / δ_gap) * ((K.faceCount (k + 1) : ℝ) / (δ * (K.faceCount k : ℝ))) ≤
      (M : ℝ))
    (hNz1 : 0 < Nz) (hNz : (64 / Real.pi ^ 2) *
      ((K.faceCount (k + 1) : ℝ) ^ 2 / (δ ^ 2 * (K.faceCount k : ℝ) ^ 2)) ≤ (Nz : ℝ))
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → Matrix (K.RealizationCell (k + 1)) (Fin Nz) ℝ}
    (hindep : iIndepFun (fun p : K.RealizationCell (k + 1) × Fin Nz ↦ fun ω ↦ Z ω p.1 p.2) P)
    (hmeas : ∀ j s, Measurable fun ω ↦ Z ω j s) (hmean : ∀ j s, ∫ ω, Z ω j s ∂P = 0)
    (hrad : ∀ j s, ∀ᵐ ω ∂P, (Z ω j s) ^ 2 = 1) :
    let H := kidScaledOperator (weightedDownLaplacian K w (k + 1)) lamMax
    let pHat := fun ω ↦ kidKPMDiagEst (gerRamp δ_gap) M Nz H (Z ω) σ /
      ∑ τ : K.RealizationCell (k + 1), weightedGER K w k τ
    ∫ ω, |pHat ω - gerSamplingProb K w k σ| ∂P ≤ δ / (K.faceCount (k + 1) : ℝ) :=
  thm_error_fixed_denom_of_est K w hw k hdense hm_k hm_k1 (C_var := 2 * (1 : ℝ) / Real.pi) σ
    (integral_gerRamp_localDensityOfStates_eq_weightedGER K w k hlam hδ_gap hgap σ)
    hδ hM1 hM hNz1 (by convert hNz using 2; ring)
    ((expected_abs_sub_kidHistogramEst_monotone_le
      (posSemidef_kidScaledOperator_down K w k hlam.le) (kidScaledOperator_le_one hlam hle)
      one_pos (fun x _ ↦ gerRamp_neg hδ_gap x) ((gerRamp_monotone hδ_gap).monotoneOn _)
      (one_div_nonneg.mpr hδ_gap.le) (gerRamp_lipschitzOn_Icc hδ_gap) zero_le_one
      (fun x _ ↦ gerRamp_le_one hδ_gap x) hM1 hNz1 hindep hmeas hmean hrad σ).trans_eq
      (by ring))

/-- Sharp self-normalized probability error bound: `|r̂_τ - r_τ| ≤ ε₀ ‖r‖₁` for all `τ` implies
`|r̂_σ / ‖r̂‖₁ - p_σ| ≤ (m_{k+1} + 1) ε₀`. -/
theorem selfNormalizedProbError_le {ι : Type*} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (w : SimplexWeight K) (k : ℕ)
    (rHat : K.RealizationCell (k + 1) → ℝ) (hrHat_nn : ∀ τ, 0 ≤ rHat τ)
    (hShat_pos : 0 < ∑ τ, rHat τ) (hS_pos : 0 < ∑ τ, weightedGER K w k τ) {ε₀ : ℝ}
    (herr : ∀ τ, |rHat τ - weightedGER K w k τ| ≤
      ε₀ * ∑ ρ : K.RealizationCell (k + 1), weightedGER K w k ρ)
    (σ : K.RealizationCell (k + 1)) :
    |rHat σ / (∑ τ, rHat τ) - gerSamplingProb K w k σ| ≤
      ((K.faceCount (k + 1) : ℝ) + 1) * ε₀ := by
  set Shat : ℝ := ∑ τ, rHat τ; set S : ℝ := ∑ τ, weightedGER K w k τ; set r := weightedGER K w k
  have hid : rHat σ / Shat - gerSamplingProb K w k σ =
      ((rHat σ - r σ) + (rHat σ / Shat) * (S - Shat)) / S := by
    rw [gerSamplingProb_def]; change rHat σ / Shat - r σ / S = _
    field_simp [hShat_pos.ne', hS_pos.ne']; ring
  have hratio_le : |rHat σ / Shat| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg (hrHat_nn σ) hShat_pos.le)]
    exact (div_le_one hShat_pos).mpr (Finset.single_le_sum (fun τ _ ↦ hrHat_nn τ) (mem_univ σ))
  have hSdiff : |S - Shat| ≤ (K.faceCount (k + 1) : ℝ) * ε₀ * S := by
    rw [show S - Shat = ∑ τ : K.RealizationCell (k + 1), (r τ - rHat τ) by
      simp [S, Shat, r, Finset.sum_sub_distrib]]
    refine ((Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_congr rfl fun _ _ ↦
      abs_sub_comm _ _).trans_le (Finset.sum_le_sum fun τ _ ↦ herr τ))).trans_eq ?_
    simp [← card_realizationCell_eq_faceCount, Finset.sum_const, nsmul_eq_mul]; ring
  rw [hid, abs_div, abs_of_pos hS_pos, div_le_iff₀ hS_pos]
  refine ((abs_add_le _ _).trans_eq (by rw [abs_mul])).trans ?_
  exact (add_le_add (herr σ) (mul_le_mul hratio_le hSdiff (abs_nonneg _) zero_le_one)).trans_eq
    (by ring)

/-- Self-normalized Theorem 4.5 corollary for `ε₀ = δ / (m_{k+1} * (m_{k+1} + 1))`. -/
theorem thm_error_self_normalized {ι : Type*} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (w : SimplexWeight K) (k : ℕ)
    (rHat : K.RealizationCell (k + 1) → ℝ) (hrHat_nn : ∀ τ, 0 ≤ rHat τ)
    (hShat_pos : 0 < ∑ τ, rHat τ) (hS_pos : 0 < ∑ τ, weightedGER K w k τ) (δ : ℝ)
    (herr : ∀ τ, |rHat τ - weightedGER K w k τ| ≤
      (δ / ((K.faceCount (k + 1) : ℝ) * ((K.faceCount (k + 1) : ℝ) + 1))) *
        ∑ ρ : K.RealizationCell (k + 1), weightedGER K w k ρ)
    (σ : K.RealizationCell (k + 1)) :
    |rHat σ / (∑ τ, rHat τ) - gerSamplingProb K w k σ| ≤ δ / (K.faceCount (k + 1) : ℝ) := by
  have hm_pos : (0 : ℝ) < (K.faceCount (k + 1) : ℝ) := by
    rw [← card_realizationCell_eq_faceCount, Nat.cast_pos]; exact Fintype.card_pos_iff.mpr ⟨σ⟩
  refine (selfNormalizedProbError_le K w k rHat hrHat_nn hShat_pos hS_pos herr σ).trans_eq ?_
  field_simp [hm_pos.ne', (by positivity : (K.faceCount (k + 1) : ℝ) + 1 ≠ 0)]

/-- **End-to-end probabilistic self-normalized Theorem 4.5**: under density
`m_{k-1} + β_k ≤ m_k / 2`, `0 < δ ≤ 1`, failure budget `0 < η`,
`M ≥ 24 δ_gap⁻¹ m_{k+1} (m_{k+1} + 1) / (δ m_k)`, and
`N_z ≥ (64 / (π² η)) m_{k+1}³ (m_{k+1} + 1)² / (δ² m_k²)`, the clipped self-normalized estimator
`p̂_σ = r̂_σ / ∑_τ r̂_τ` (`r̂_τ = max 0 (kidKPMDiagEst ...)`) satisfies `0 < ∑_τ r̂_τ` and
`∀ σ, |p̂_σ - p_σ| ≤ δ / m_{k+1}` with probability at least `1 - η`. -/
theorem thm_error_kid_self_normalized_prob {ι Ω : Type*} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)] (w : SimplexWeight K)
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ)
    (hdense : signedSimplexCount K ((k : ℤ) - 1) + (K.bettiNumber ℝ k : ℝ) ≤
      (K.faceCount k : ℝ) / 2)
    (hm_k : 0 < K.faceCount k) (hm_k1 : 0 < K.faceCount (k + 1))
    {lamMax δ_gap : ℝ} (hlam : 0 < lamMax)
    (hle : weightedDownLaplacian K w (k + 1) ≤ lamMax • 1) (hδ_gap : 0 < δ_gap)
    (hgap : ∀ i : K.RealizationCell (k + 1),
      (posSemidef_kidScaledOperator_down K w k hlam.le).isHermitian.eigenvalues i ≠ 0 →
      δ_gap ≤ (posSemidef_kidScaledOperator_down K w k hlam.le).isHermitian.eigenvalues i)
    {δ η : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hη0 : 0 < η) {M Nz : ℕ} (hM1 : 1 ≤ M)
    (hM : 24 * (1 / δ_gap) * ((K.faceCount (k + 1) : ℝ) * ((K.faceCount (k + 1) : ℝ) + 1) /
      (δ * (K.faceCount k : ℝ))) ≤ (M : ℝ))
    (hNz1 : 0 < Nz) (hNz : (64 / (Real.pi ^ 2 * η)) * ((K.faceCount (k + 1) : ℝ) ^ 3 *
      ((K.faceCount (k + 1) : ℝ) + 1) ^ 2 / (δ ^ 2 * (K.faceCount k : ℝ) ^ 2)) ≤ (Nz : ℝ))
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → Matrix (K.RealizationCell (k + 1)) (Fin Nz) ℝ}
    (hindep : iIndepFun (fun p : K.RealizationCell (k + 1) × Fin Nz ↦ fun ω ↦ Z ω p.1 p.2) P)
    (hmeas : ∀ j s, Measurable fun ω ↦ Z ω j s) (hmean : ∀ j s, ∫ ω, Z ω j s ∂P = 0)
    (hrad : ∀ j s, ∀ᵐ ω ∂P, (Z ω j s) ^ 2 = 1) :
    let H := kidScaledOperator (weightedDownLaplacian K w (k + 1)) lamMax
    let rHat := fun ω τ ↦ max 0 (kidKPMDiagEst (gerRamp δ_gap) M Nz H (Z ω) τ)
    let pHat := fun ω σ ↦ rHat ω σ / ∑ τ : K.RealizationCell (k + 1), rHat ω τ
    1 - η ≤ P.real {ω | 0 < ∑ τ, rHat ω τ ∧
      ∀ σ, |pHat ω σ - gerSamplingProb K w k σ| ≤ δ / (K.faceCount (k + 1) : ℝ)} := by
  intro H rHat pHat
  set mk : ℝ := (K.faceCount k : ℝ); set mk1 : ℝ := (K.faceCount (k + 1) : ℝ)
  have hmk : 0 < mk := Nat.cast_pos.mpr hm_k; have hmk1 : 0 < mk1 := Nat.cast_pos.mpr hm_k1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hM1
  have hNz_pos : (0 : ℝ) < (Nz : ℝ) := by exact_mod_cast hNz1
  set S : ℝ := ∑ τ : K.RealizationCell (k + 1), weightedGER K w k τ
  have hS_ge : mk / 2 ≤ S := half_faceCount_le_sum_weightedGER_of_dense K hw k hdense
  have hS_pos : 0 < S := lt_of_lt_of_le (half_pos hmk) hS_ge
  set ε₀ : ℝ := δ / (mk1 * (mk1 + 1))
  have hc_pos : 0 < (ε₀ * S) / 2 := by positivity
  have hH_psd : H.PosSemidef := posSemidef_kidScaledOperator_down K w k hlam.le
  have hH1 : H ≤ 1 := kidScaledOperator_le_one hlam hle
  set Q : ℝ[X] := korovkinChebyshevPoly M (gerRamp δ_gap); set X := Polynomial.aeval H Q
  have hg_odd (x : ℝ) (_ : x ∈ Set.Icc (-1 : ℝ) 1) := gerRamp_neg hδ_gap x
  have hg_lip := gerRamp_lipschitzOn_Icc hδ_gap
  have hQ_range : ∀ x ∈ Set.Icc (0 : ℝ) 1, -(4 / Real.pi - 1) ≤ Q.eval x ∧ Q.eval x ≤ 1 := by
    intro x hx
    have hg_cont := continuousOn_of_lipschitz_Icc (one_div_nonneg.mpr hδ_gap.le) hg_lip
    have hlo := korovkinChebyshevPoly_eval_ge_neg_margin zero_le_one hg_cont hg_odd
      ((gerRamp_monotone hδ_gap).monotoneOn _) (fun y _ ↦ gerRamp_le_one hδ_gap y) hM1 hx
    exact ⟨by linarith, korovkinChebyshevPoly_eval_le hg_cont
      (fun y _ ↦ gerRamp_le_one hδ_gap y) M ⟨by linarith [hx.1], hx.2⟩⟩
  have hbias_le : ∀ τ : K.RealizationCell (k + 1), |X τ τ - weightedGER K w k τ| ≤ (ε₀ * S) / 2 :=
    fun τ ↦ by
      have h1 := abs_aeval_korovkin_diag_sub_integral_le hH_psd hH1 hg_odd
        (one_div_nonneg.mpr hδ_gap.le) hg_lip hM1 τ
      rw [integral_gerRamp_localDensityOfStates_eq_weightedGER K w k hlam hδ_gap hgap τ] at h1
      have h2 : 6 * (1 / δ_gap) / (M : ℝ) ≤ (ε₀ * (mk / 2)) / 2 := by
        rw [div_le_iff₀ hM_pos]
        refine le_trans (le_of_eq ?_)
          (mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ (ε₀ * (mk / 2)) / 2))
        simp only [ε₀]
        field_simp [hδ0.ne', hmk.ne', hmk1.ne', (by positivity : mk1 + 1 ≠ 0)]; ring
      exact h1.trans (h2.trans (by gcongr))
  let bad : K.RealizationCell (k + 1) → Set Ω :=
    fun τ ↦ {ω | (ε₀ * S) / 2 ≤ |kidKPMDiagEst (gerRamp δ_gap) M Nz H (Z ω) τ - X τ τ|}
  have hbad_meas : ∀ τ, MeasurableSet (bad τ) := fun τ ↦ measurableSet_Ici.preimage
    (continuous_abs.measurable.comp ((measurable_hutchinsonDiagMatrixEst X hmeas τ).sub_const _))
  have hbad_le : ∀ τ, P.real (bad τ) ≤ η / mk1 := fun τ ↦ by
    obtain ⟨hL2, hdiag⟩ :=
      memLp_hutchinsonDiagMatrixEst_and_eq_diag X hNz1 hindep hmeas hmean hrad τ
    have hvar := variance_hutchinsonDiagMatrixEst_rademacher_le (B := 2 / Real.pi) X hNz1 hindep
      hmeas hmean hrad ((row_sum_sq_aeval_le hH_psd hH1 Q hQ_range τ).trans_eq (by ring))
    have htail := ProbabilityTheory.meas_ge_le_variance_div_sq hL2 hc_pos; rw [hdiag] at htail
    have hpre : P.real (bad τ) ≤
        ProbabilityTheory.variance (fun ω ↦ hutchinsonDiagMatrixEst X (Z ω) τ) P /
          ((ε₀ * S) / 2) ^ 2 := by
      rw [measureReal_def]; exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top htail).trans_eq
        (ENNReal.toReal_ofReal
          (div_nonneg (ProbabilityTheory.variance_nonneg _ _) (sq_nonneg _)))
    have hdiv_le : ((2 / Real.pi) ^ 2 / (Nz : ℝ)) / ((ε₀ * (mk / 2)) / 2) ^ 2 ≤ η / mk1 := by
      rw [show ((2 / Real.pi) ^ 2 / (Nz : ℝ)) / ((ε₀ * (mk / 2)) / 2) ^ 2 =
          ((64 * mk1 ^ 2 * (mk1 + 1) ^ 2) / (Real.pi ^ 2 * δ ^ 2 * mk ^ 2)) / (Nz : ℝ) by
        simp only [ε₀]; field_simp [Real.pi_ne_zero, hNz_pos.ne', hδ0.ne', hmk.ne',
          hmk1.ne', (by positivity : mk1 + 1 ≠ 0)]; ring, div_le_iff₀ hNz_pos]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hNz (by positivity))
      field_simp [Real.pi_ne_zero, hη0.ne', hδ0.ne', hmk.ne', hmk1.ne',
        (by positivity : mk1 + 1 ≠ 0)]
    exact hpre.trans ((div_le_div₀ (by positivity) hvar (by positivity)
      (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hS_ge (by positivity)) zero_le_two) 2)).trans hdiv_le)
  have hunion : P.real (⋃ τ, bad τ) ≤ η := by
    refine (MeasureTheory.measureReal_iUnion_fintype_le bad).trans
      ((Finset.sum_le_sum fun τ _ ↦ hbad_le τ).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, card_realizationCell_eq_faceCount, nsmul_eq_mul,
      mul_div_cancel₀ _ hmk1.ne']
  have hcompl : 1 - η ≤ P.real (⋃ τ, bad τ)ᶜ := by
    rw [MeasureTheory.measureReal_compl (MeasurableSet.iUnion hbad_meas), probReal_univ]; linarith
  refine hcompl.trans (MeasureTheory.measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists, Set.mem_ofPred_eq, bad] at hω ⊢
  have hr_err : ∀ τ : K.RealizationCell (k + 1), |rHat ω τ - weightedGER K w k τ| ≤ ε₀ * S :=
    fun τ ↦ by
      have htri : |kidKPMDiagEst (gerRamp δ_gap) M Nz H (Z ω) τ - weightedGER K w k τ| ≤ ε₀ * S :=
        (abs_sub_le _ (X τ τ) _).trans (by linarith [hbias_le τ, lt_of_not_ge (hω τ)])
      rcases le_or_gt 0 (kidKPMDiagEst (gerRamp δ_gap) M Nz H (Z ω) τ) with hy | hy
      · simpa only [rHat, max_eq_right hy] using htri
      · rw [show rHat ω τ = 0 from max_eq_left hy.le, zero_sub, abs_neg,
          abs_of_nonneg (weightedGER_nonneg K w k τ)]
        exact (le_trans (by linarith) (neg_le_abs _)).trans htri
  have hShat_pos : 0 < ∑ τ, rHat ω τ := by
    have hdiff : S - ∑ τ, rHat ω τ ≤ mk1 * ε₀ * S := by
      rw [show S - ∑ τ, rHat ω τ = ∑ τ, (weightedGER K w k τ - rHat ω τ) by
        simp [S, Finset.sum_sub_distrib]]
      refine (le_abs_self _).trans (((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun τ _ ↦ (abs_sub_comm _ _).trans_le (hr_err τ))).trans_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, card_realizationCell_eq_faceCount, nsmul_eq_mul]
      exact (mul_assoc _ _ _).symm
    have hhalf : mk1 * ε₀ ≤ 1 / 2 := by
      rw [show mk1 * ε₀ = δ / (mk1 + 1) by simp only [ε₀]; field_simp [hmk1.ne'],
        div_le_div_iff₀ (by positivity) zero_lt_two]
      nlinarith [(Nat.one_le_cast.mpr hm_k1 : (1 : ℝ) ≤ mk1)]
    linarith [hdiff.trans (mul_le_mul_of_nonneg_right hhalf hS_pos.le)]
  exact ⟨hShat_pos, fun σ ↦ thm_error_self_normalized K w k (rHat ω)
    (fun _ ↦ le_max_left 0 _) hShat_pos hS_pos δ hr_err σ⟩

private lemma kid_MNz_bound {δ L K_inf mk mk1 : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hL : 1 ≤ L)
    (hK : 1 ≤ K_inf) (hmk0 : 0 < mk) (hmk_le : mk ≤ mk1) :
    (Nat.ceil (24 * L * mk1 / (δ * mk)) : ℝ) *
        (Nat.ceil ((64 * K_inf ^ 2 / Real.pi ^ 2) * mk1 ^ 2 / (δ ^ 2 * mk ^ 2)) : ℝ) ≤
      (25 * L * (65 * K_inf ^ 2 / Real.pi ^ 2 + 1)) * δ⁻¹ ^ 3 * mk1 ^ 3 * mk⁻¹ ^ 3 := by
  have hprod_ge : 1 ≤ δ⁻¹ * (mk1 / mk) := by
    nlinarith [(one_le_div hmk0).mpr hmk_le, (one_le_inv₀ hδ0).mpr hδ1]
  have hx1_ge : 24 ≤ 24 * L * mk1 / (δ * mk) :=
    (show (24 : ℝ) ≤ 24 * (L * (δ⁻¹ * (mk1 / mk))) by nlinarith).trans_eq
      (by field_simp [hδ0.ne', hmk0.ne'])
  have hM_le : (Nat.ceil (24 * L * mk1 / (δ * mk)) : ℝ) ≤ 25 * L * δ⁻¹ * mk1 * mk⁻¹ :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ 24 * L * mk1 / (δ * mk))).le.trans ((by linarith :
      _ ≤ 24 * L * mk1 / (δ * mk) + (24 * L * mk1 / (δ * mk)) / 24).trans_eq
      (by field_simp [hδ0.ne', hmk0.ne']; ring))
  have hNz_le : (Nat.ceil ((64 * K_inf ^ 2 / Real.pi ^ 2) * mk1 ^ 2 / (δ ^ 2 * mk ^ 2)) : ℝ) ≤
      (65 * K_inf ^ 2 / Real.pi ^ 2 + 1) * δ⁻¹ ^ 2 * mk1 ^ 2 * mk⁻¹ ^ 2 := by
    set T := δ⁻¹ ^ 2 * mk1 ^ 2 * mk⁻¹ ^ 2
    have hT : 1 ≤ T := (one_le_pow₀ hprod_ge (n := 2)).trans_eq (by ring)
    have hlt := Nat.ceil_lt_add_one
      (by positivity : 0 ≤ (64 * K_inf ^ 2 / Real.pi ^ 2) * mk1 ^ 2 / (δ ^ 2 * mk ^ 2))
    have h64 : (64 * K_inf ^ 2 / Real.pi ^ 2) * mk1 ^ 2 / (δ ^ 2 * mk ^ 2) ≤
        (65 * K_inf ^ 2 / Real.pi ^ 2) * T := by
      rw [show (64 * K_inf ^ 2 / Real.pi ^ 2) * mk1 ^ 2 / (δ ^ 2 * mk ^ 2) =
          (64 * K_inf ^ 2 / Real.pi ^ 2) * T by
        simp only [T]; field_simp [hδ0.ne', hmk0.ne', Real.pi_ne_zero]]
      exact mul_le_mul_of_nonneg_right (by gcongr; norm_num) (by positivity)
    exact (by linarith [hlt.le] : _ ≤ (65 * K_inf ^ 2 / Real.pi ^ 2) * T + T).trans_eq
      (by simp only [T]; ring)
  exact (mul_le_mul hM_le hNz_le (Nat.cast_nonneg _)
    (by have := lt_of_lt_of_le hmk0 hmk_le; positivity)).trans_eq (by ring)

/-- Complexity bound for KID on `K` matching fixed-denominator `thm_error_gerRamp_fixed_denom`
with `O(m_{k+1})` matvec cost (`ex_article.tex`, line 552). -/
theorem kid_complexity_bound {ι : Type*} (K : AbstractSimplicialComplex ι) (k : ℕ)
    (hm_k : 0 < K.faceCount k) (hm_le : K.faceCount k ≤ K.faceCount (k + 1)) {δ L K_inf : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hL : 1 ≤ L) (hK : 1 ≤ K_inf) :
    let mk : ℝ := (K.faceCount k : ℝ); let mk1 : ℝ := (K.faceCount (k + 1) : ℝ)
    let M : ℕ := Nat.ceil (24 * L * mk1 / (δ * mk))
    let Nz : ℕ := Nat.ceil ((64 * K_inf ^ 2 / Real.pi ^ 2) * mk1 ^ 2 / (δ ^ 2 * mk ^ 2))
    (M : ℝ) * (Nz : ℝ) * mk1 ≤
      (25 * L * (65 * K_inf ^ 2 / Real.pi ^ 2 + 1)) * δ⁻¹ ^ 3 * mk1 ^ 4 * mk⁻¹ ^ 3 := by
  intro mk mk1 M Nz; have hmk0 : 0 < mk := Nat.cast_pos.mpr hm_k
  exact (mul_le_mul_of_nonneg_right (kid_MNz_bound hδ0 hδ1 hL hK hmk0 (Nat.cast_le.mpr hm_le))
    (lt_of_lt_of_le hmk0 (Nat.cast_le.mpr hm_le)).le).trans_eq (by ring)

/-- Dense-matvec complexity bound matching `thm_error_gerRamp_fixed_denom` (`nnz(H) ≤ m_{k+1}²`).
-/
theorem kid_complexity_bound_sq {ι : Type*} (K : AbstractSimplicialComplex ι) (k : ℕ)
    (hm_k : 0 < K.faceCount k) (hm_le : K.faceCount k ≤ K.faceCount (k + 1)) {δ L K_inf : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hL : 1 ≤ L) (hK : 1 ≤ K_inf) :
    let mk : ℝ := (K.faceCount k : ℝ); let mk1 : ℝ := (K.faceCount (k + 1) : ℝ)
    let M : ℕ := Nat.ceil (24 * L * mk1 / (δ * mk))
    let Nz : ℕ := Nat.ceil ((64 * K_inf ^ 2 / Real.pi ^ 2) * mk1 ^ 2 / (δ ^ 2 * mk ^ 2))
    (M : ℝ) * (Nz : ℝ) * mk1 ^ 2 ≤
      (25 * L * (65 * K_inf ^ 2 / Real.pi ^ 2 + 1)) * δ⁻¹ ^ 3 * mk1 ^ 5 * mk⁻¹ ^ 3 := by
  intro mk mk1 M Nz
  exact (mul_le_mul_of_nonneg_right (kid_MNz_bound hδ0 hδ1 hL hK (Nat.cast_pos.mpr hm_k)
    (Nat.cast_le.mpr hm_le)) (sq_nonneg mk1)).trans_eq (by ring)

private lemma kid_MNz_self_normalized_bound {δ η L K_inf mk mk1 : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hL : 1 ≤ L) (hK : 1 ≤ K_inf) (hmk0 : 0 < mk)
    (hmk_le : mk ≤ mk1) (hmk1_ge1 : 1 ≤ mk1) :
    (Nat.ceil (24 * L * mk1 * (mk1 + 1) / (δ * mk)) : ℝ) *
        (Nat.ceil ((64 * K_inf ^ 2 / (Real.pi ^ 2 * η)) *
          mk1 ^ 3 * (mk1 + 1) ^ 2 / (δ ^ 2 * mk ^ 2)) : ℝ) ≤
      (49 * L * (256 * K_inf ^ 2 / Real.pi ^ 2 + 1)) * η⁻¹ * δ⁻¹ ^ 3 * mk1 ^ 7 * mk⁻¹ ^ 3 := by
  have hprod_ge : 1 ≤ δ⁻¹ * (mk1 / mk) := by
    nlinarith [(one_le_div hmk0).mpr hmk_le, (one_le_inv₀ hδ0).mpr hδ1]
  have hsum_le : mk1 + 1 ≤ 2 * mk1 := by linarith
  have hM_le : (Nat.ceil (24 * L * mk1 * (mk1 + 1) / (δ * mk)) : ℝ) ≤
      49 * L * δ⁻¹ * mk1 ^ 2 * mk⁻¹ := by
    set S1 := L * δ⁻¹ * mk1 ^ 2 * mk⁻¹
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ 24 * L * mk1 * (mk1 + 1) / (δ * mk))
    have h48 : 24 * L * mk1 * (mk1 + 1) / (δ * mk) ≤ 48 * S1 := by
      rw [show 24 * L * mk1 * (mk1 + 1) / (δ * mk) = (24 * L * δ⁻¹ * mk1 * mk⁻¹) * (mk1 + 1) by
        field_simp [hδ0.ne', hmk0.ne']]
      exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by simp only [S1]; ring)
    have h1 : 1 ≤ S1 := (one_le_mul_of_one_le_of_one_le hL
      (one_le_mul_of_one_le_of_one_le hprod_ge hmk1_ge1)).trans_eq
      (by simp only [S1]; field_simp [hmk0.ne'])
    exact (by linarith [hlt.le] : _ ≤ 49 * S1).trans_eq (by simp only [S1]; ring)
  have hNz_le : (Nat.ceil ((64 * K_inf ^ 2 / (Real.pi ^ 2 * η)) *
        mk1 ^ 3 * (mk1 + 1) ^ 2 / (δ ^ 2 * mk ^ 2)) : ℝ) ≤
      (256 * K_inf ^ 2 / Real.pi ^ 2 + 1) * η⁻¹ * δ⁻¹ ^ 2 * mk1 ^ 5 * mk⁻¹ ^ 2 := by
    set S2 := η⁻¹ * δ⁻¹ ^ 2 * mk1 ^ 5 * mk⁻¹ ^ 2
    have hlt := Nat.ceil_lt_add_one (by positivity :
      0 ≤ (64 * K_inf ^ 2 / (Real.pi ^ 2 * η)) * mk1 ^ 3 * (mk1 + 1) ^ 2 / (δ ^ 2 * mk ^ 2))
    have hsq_le : (mk1 + 1) ^ 2 ≤ 4 * mk1 ^ 2 :=
      (pow_le_pow_left₀ (by positivity) hsum_le 2).trans_eq (by ring)
    have h256 : (64 * K_inf ^ 2 / (Real.pi ^ 2 * η)) *
        mk1 ^ 3 * (mk1 + 1) ^ 2 / (δ ^ 2 * mk ^ 2) ≤ (256 * K_inf ^ 2 / Real.pi ^ 2) * S2 := by
      rw [show (64 * K_inf ^ 2 / (Real.pi ^ 2 * η)) *
            mk1 ^ 3 * (mk1 + 1) ^ 2 / (δ ^ 2 * mk ^ 2) =
          ((64 * K_inf ^ 2 / Real.pi ^ 2) * η⁻¹ * δ⁻¹ ^ 2 * mk1 ^ 3 * mk⁻¹ ^ 2) *
            (mk1 + 1) ^ 2 by field_simp [Real.pi_ne_zero, hη0.ne', hδ0.ne', hmk0.ne']]
      exact (mul_le_mul_of_nonneg_left hsq_le (by positivity)).trans_eq (by simp only [S2]; ring)
    have h1 : 1 ≤ S2 := (one_le_mul_of_one_le_of_one_le ((one_le_inv₀ hη0).mpr hη1)
      (one_le_mul_of_one_le_of_one_le
        (one_le_pow₀ hprod_ge (n := 2)) (one_le_pow₀ hmk1_ge1 (n := 3)))).trans_eq
      (by simp only [S2]; field_simp [hmk0.ne'])
    exact (by linarith [hlt.le] : _ ≤ (256 * K_inf ^ 2 / Real.pi ^ 2) * S2 + S2).trans_eq
      (by simp only [S2]; ring)
  exact (mul_le_mul hM_le hNz_le (Nat.cast_nonneg _)
    (by have := lt_of_lt_of_le hmk0 hmk_le; positivity)).trans_eq (by ring)

/-- Complexity bound matching the self-normalized high-probability theorem
`thm_error_kid_self_normalized_prob` (`O(m_{k+1})` matvec cost). -/
theorem kid_complexity_bound_self_normalized {ι : Type*} (K : AbstractSimplicialComplex ι) (k : ℕ)
    (hm_k : 0 < K.faceCount k) (hm_le : K.faceCount k ≤ K.faceCount (k + 1)) {δ η L K_inf : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hη0 : 0 < η) (hη1 : η ≤ 1) (hL : 1 ≤ L) (hK : 1 ≤ K_inf) :
    let mk : ℝ := (K.faceCount k : ℝ); let mk1 : ℝ := (K.faceCount (k + 1) : ℝ)
    let M : ℕ := Nat.ceil (24 * L * mk1 * (mk1 + 1) / (δ * mk))
    let Nz : ℕ := Nat.ceil ((64 * K_inf ^ 2 / (Real.pi ^ 2 * η)) *
      mk1 ^ 3 * (mk1 + 1) ^ 2 / (δ ^ 2 * mk ^ 2))
    (M : ℝ) * (Nz : ℝ) * mk1 ≤
      (49 * L * (256 * K_inf ^ 2 / Real.pi ^ 2 + 1)) * η⁻¹ * δ⁻¹ ^ 3 * mk1 ^ 8 * mk⁻¹ ^ 3 := by
  intro mk mk1 M Nz
  have hmk0 : 0 < mk := Nat.cast_pos.mpr hm_k; have hmk_le : mk ≤ mk1 := Nat.cast_le.mpr hm_le
  exact (mul_le_mul_of_nonneg_right (kid_MNz_self_normalized_bound hδ0 hδ1 hη0 hη1 hL hK hmk0
    hmk_le (Nat.one_le_cast.mpr (lt_of_lt_of_le hm_k hm_le)))
    (lt_of_lt_of_le hmk0 hmk_le).le).trans_eq (by ring)

end GERApproximationAndTheorem45

section LoomisWhitneyAndShadowComplexity

/-- Coordinate omission map projecting `Fin (d + 1) → α` to `Fin d → α` by deleting `j`. -/
def omitCoord {α : Type*} {d : ℕ} (j : Fin (d + 1)) (f : Fin (d + 1) → α) : Fin d → α :=
  fun i ↦ f (j.succAbove i)

/-- Definitional formula for `omitCoord`. -/
theorem omitCoord_def {α : Type*} {d : ℕ} (j : Fin (d + 1)) (f : Fin (d + 1) → α) :
    omitCoord j f = fun i ↦ f (j.succAbove i) := by rfl

/-- Coordinate evaluation of `omitCoord`. -/
@[simp, grind =]
theorem omitCoord_apply {α : Type*} {d : ℕ} (j : Fin (d + 1)) (f : Fin (d + 1) → α) (i : Fin d) :
    omitCoord j f i = f (j.succAbove i) := by rfl

/-- **Discrete Loomis–Whitney inequality**: for every `d ≥ 1` and finite set `S ⊆ α^{d+1}`,
`|S|^d ≤ ∏_{j=0}^d |π_j(S)|`. -/
theorem loomis_whitney_discrete {α : Type*} [DecidableEq α] :
    ∀ {d : ℕ}, 1 ≤ d → ∀ (S : Finset (Fin (d + 1) → α)),
      (S.card : ℝ) ^ d ≤ ∏ j : Fin (d + 1), ((S.image (omitCoord j)).card : ℝ)
  | 0, hd, _ => absurd hd (by omega)
  | 1, _, S => by
    rw [pow_one, Fin.prod_univ_two]
    let ψ : (Fin 2 → α) → (Fin 1 → α) × (Fin 1 → α) := fun f ↦ (omitCoord 0 f, omitCoord 1 f)
    have hψ_inj : Function.Injective ψ := fun f g hfg ↦ by
      ext i; fin_cases i
      · exact congrFun (Prod.ext_iff.mp hfg).2 0
      · exact congrFun (Prod.ext_iff.mp hfg).1 0
    have hsub : S.image ψ ⊆ (S.image (omitCoord 0)) ×ˢ (S.image (omitCoord 1)) := by
      rintro ⟨u, v⟩ huv; rcases Finset.mem_image.mp huv with ⟨f, hfS, hfuv⟩; rw [← hfuv]
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hfS, Finset.mem_image_of_mem _ hfS⟩
    exact_mod_cast (Finset.card_image_of_injective S hψ_inj).symm.trans_le
      ((Finset.card_le_card hsub).trans_eq (Finset.card_product _ _))
  | d + 2, _, S => by
    have hd : 1 ≤ d + 1 := Nat.le_add_left 1 d
    by_cases hSe : S = ∅
    · subst hSe; rw [card_empty, Nat.cast_zero, zero_pow (Nat.succ_ne_zero _)]
      exact Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
    · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSe
      set A : Finset α := S.image (fun f ↦ f 0); set Q := S.image (omitCoord 0)
      set P : Fin (d + 2) → Finset (Fin (d + 2) → α) := fun j ↦ S.image (omitCoord j.succ)
      have hP_pos : ∀ j, (0 : ℝ) < ((P j).card : ℝ) :=
        fun j ↦ by exact_mod_cast (hSne.image (omitCoord j.succ)).card_pos
      let Sa : α → Finset (Fin (d + 3) → α) := fun a ↦ S.filter (fun f ↦ f 0 = a)
      let Ta : α → Finset (Fin (d + 2) → α) := fun a ↦ (Sa a).image (omitCoord 0)
      let Pa : Fin (d + 2) → α → Finset (Fin (d + 2) → α) :=
        fun j a ↦ (P j).filter (fun g ↦ g 0 = a)
      have hTa_card : ∀ a, (Ta a).card = (Sa a).card := fun a ↦
        Finset.card_image_of_injOn fun f hf g hg hfg ↦ by
          ext i; induction i using Fin.cases with
          | zero => exact ((Finset.mem_filter.mp hf).2).trans ((Finset.mem_filter.mp hg).2).symm
          | succ r => simpa [omitCoord_apply, Fin.succAbove_zero] using congrFun hfg r
      have hsum_Ta : ∑ a ∈ A, ((Ta a).card : ℝ) = (S.card : ℝ) := by
        exact_mod_cast (by simpa only [hTa_card] using (Finset.card_eq_sum_card_fiberwise
          (f := fun f : Fin (d + 3) → α ↦ f 0) (fun _ hf ↦ Finset.mem_image_of_mem _ hf)).symm)
      have hTa_le_Q : ∀ a, ((Ta a).card : ℝ) ≤ (Q.card : ℝ) := fun a ↦ by
        exact_mod_cast Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))
      have hTa_proj_le : ∀ a (j : Fin (d + 2)),
          ((Ta a).image (omitCoord j)).card ≤ (Pa j a).card := fun a j ↦ by
        let fcons : (Fin (d + 1) → α) → (Fin (d + 2) → α) := Fin.cons (α := fun _ ↦ α) a
        refine Finset.card_le_card_of_injOn fcons (fun h hh ↦ ?_) fun _ _ _ _ huv ↦ ?_
        · rcases Finset.mem_image.mp hh with ⟨t, ht, rfl⟩
          rcases Finset.mem_image.mp ht with ⟨f, hfSa, rfl⟩
          have hf0 : f 0 = a := (Finset.mem_filter.mp hfSa).2
          have hcons : fcons (omitCoord j (omitCoord 0 f)) = omitCoord j.succ f := by
            ext i; induction i using Fin.cases with
            | zero => simp [fcons, omitCoord_apply, hf0]
            | succ r => simp [fcons, omitCoord_apply, Fin.succ_succAbove_succ]
          rw [hcons]; exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _
            (Finset.mem_filter.mp hfSa).1, by simp [omitCoord_apply, hf0]⟩
        · ext r; simpa [fcons] using congrFun huv r.succ
      have hPa_sum_le : ∀ j, ∑ a ∈ A, ((Pa j a).card : ℝ) ≤ ((P j).card : ℝ) := fun j ↦ by
        rw [← Nat.cast_sum, Nat.cast_le, ← Finset.card_biUnion fun a _ b _ hab ↦
          Finset.disjoint_left.mpr fun g h1 h2 ↦
            hab (((Finset.mem_filter.mp h1).2).symm.trans (Finset.mem_filter.mp h2).2)]
        exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _)
      set N : ℝ := ((d + 2 : ℕ) : ℝ); set r : ℝ := 1 / N
      have hN_pos : 0 < N := Nat.cast_pos.mpr (Nat.succ_pos _)
      have hr_nn : 0 ≤ r := div_nonneg zero_le_one hN_pos.le
      have hr_sum : ∑ _j : Fin (d + 2), r = 1 := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; exact mul_one_div_cancel hN_pos.ne'
      have hQP_nn : 0 ≤ (Q.card : ℝ) ^ r * ∏ j : Fin (d + 2), ((P j).card : ℝ) ^ r :=
        mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
      have hTa_bd : ∀ a : α, ((Ta a).card : ℝ) ≤ (Q.card : ℝ) ^ r *
          (∏ j : Fin (d + 2), ((P j).card : ℝ) ^ r) *
            ∑ j : Fin (d + 2), r * (((Pa j a).card : ℝ) / ((P j).card : ℝ)) := fun a ↦ by
        have hprod_proj : (∏ j : Fin (d + 2), (((Ta a).image (omitCoord j)).card : ℝ)) ≤
            ∏ j : Fin (d + 2), ((Pa j a).card : ℝ) := by
          exact_mod_cast Finset.prod_le_prod fun j _ ↦ hTa_proj_le a j
        have hpow : ((Ta a).card : ℝ) ^ (d + 2) ≤
            (Q.card : ℝ) * ∏ j : Fin (d + 2), ((Pa j a).card : ℝ) := by
          rw [pow_succ']
          exact (mul_le_mul (hTa_le_Q a) (loomis_whitney_discrete hd (Ta a))
            (pow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)).trans
            (mul_le_mul_of_nonneg_left hprod_proj (Nat.cast_nonneg _))
        have hrpow := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg _) _) hpow hr_nn
        have hlhs : (((Ta a).card : ℝ) ^ (d + 2)) ^ r = ((Ta a).card : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
            show ((d + 2 : ℕ) : ℝ) * r = 1 from mul_one_div_cancel hN_pos.ne', Real.rpow_one]
        rw [hlhs, Real.mul_rpow (Nat.cast_nonneg _)
            (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _),
          ← Real.finsetProd_rpow _ _ (fun _ _ ↦ Nat.cast_nonneg _) r] at hrpow
        have hprod_split : ∏ j : Fin (d + 2), ((Pa j a).card : ℝ) ^ r =
            (∏ j : Fin (d + 2), ((P j).card : ℝ) ^ r) *
              ∏ j : Fin (d + 2), (((Pa j a).card : ℝ) / ((P j).card : ℝ)) ^ r := by
          rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [← Real.mul_rpow (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _)
            (Nat.cast_nonneg _)), mul_div_cancel₀ _ (hP_pos j).ne']
        have hAMGM := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ : Fin (d + 2) ↦ r)
          (fun j : Fin (d + 2) ↦ ((Pa j a).card : ℝ) / ((P j).card : ℝ))
          (fun _ _ ↦ hr_nn) hr_sum (fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        rw [hprod_split, ← mul_assoc] at hrpow
        exact hrpow.trans (mul_le_mul_of_nonneg_left hAMGM hQP_nn)
      have hS_rpow : (S.card : ℝ) ≤
          (Q.card : ℝ) ^ r * ∏ j : Fin (d + 2), ((P j).card : ℝ) ^ r := by
        rw [← hsum_Ta]; refine (Finset.sum_le_sum fun a _ ↦ hTa_bd a).trans ?_
        rw [← Finset.mul_sum, show ∑ x ∈ A, ∑ j : Fin (d + 2),
            r * (((Pa j x).card : ℝ) / ((P j).card : ℝ)) =
          ∑ j : Fin (d + 2), r * ((∑ a ∈ A, ((Pa j a).card : ℝ)) / ((P j).card : ℝ)) by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by
              simp_rw [← Finset.mul_sum, ← Finset.sum_div]]
        refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
          (mul_le_mul_of_nonneg_left ((div_le_one (hP_pos j)).mpr (hPa_sum_le j)) hr_nn).trans_eq
            (mul_one r)) hQP_nn).trans_eq ?_
        rw [hr_sum, mul_one]
      have hpow_final := pow_le_pow_left₀ (Nat.cast_nonneg S.card) hS_rpow (d + 2)
      have hr_back : ∀ x : ℝ, 0 ≤ x → (x ^ r) ^ (d + 2) = x := fun x hx ↦ by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx,
          show r * ((d + 2 : ℕ) : ℝ) = 1 from one_div_mul_cancel hN_pos.ne', Real.rpow_one]
      rw [mul_pow, hr_back _ (Nat.cast_nonneg _), ← Finset.prod_pow] at hpow_final
      simp_rw [hr_back _ (Nat.cast_nonneg _)] at hpow_final
      rwa [← Fin.prod_univ_succ (fun j : Fin (d + 3) ↦ ((S.image (omitCoord j)).card : ℝ))]
        at hpow_final

/-- Universal simplicial shadow inequality in integer-power form: `m_{k+1}^{k+1} ≤ m_k^{k+2}`. -/
theorem faceCount_succ_pow_le {ι : Type*} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (k : ℕ) :
    (K.faceCount (k + 1) : ℝ) ^ (k + 1) ≤ (K.faceCount k : ℝ) ^ (k + 2) := by
  let emb1 : K.RealizationCell (k + 1) → (Fin (k + 2) → ι) := fun σ ↦ ⇑σ.vertexEmbedding
  have hemb1_inj : Function.Injective emb1 := fun σ₁ σ₂ h ↦ by
    apply AbstractSimplicialComplex.RealizationCell.ext
    rw [← AbstractSimplicialComplex.RealizationCell.image_vertexEmbedding σ₁,
      ← AbstractSimplicialComplex.RealizationCell.image_vertexEmbedding σ₂]
    exact congrArg (Finset.image · Finset.univ) h
  set S : Finset (Fin (k + 2) → ι) := Finset.univ.image emb1
  have hS_card : S.card = K.faceCount (k + 1) := by
    rw [Finset.card_image_of_injective _ hemb1_inj, Finset.card_univ,
      card_realizationCell_eq_faceCount]
  have hproj : ∀ j : Fin (k + 2), (S.image (omitCoord j)).card ≤ K.faceCount k := fun j ↦ by
    let emb0 : K.RealizationCell k → (Fin (k + 1) → ι) := fun τ ↦ ⇑τ.vertexEmbedding
    have hsub : S.image (omitCoord j) ⊆ Finset.univ.image emb0 := fun f hf ↦ by
      rcases Finset.mem_image.mp hf with ⟨g, hgS, rfl⟩
      rcases Finset.mem_image.mp hgS with ⟨σ, _, rfl⟩
      exact Finset.mem_image.mpr ⟨σ.face j, Finset.mem_univ _, by ext i; simp [emb0, emb1]⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans
      (by rw [Finset.card_univ, card_realizationCell_eq_faceCount]))
  have hLW := loomis_whitney_discrete (Nat.succ_pos k) S; rw [hS_card] at hLW
  exact hLW.trans ((by exact_mod_cast Finset.prod_le_prod fun j _ ↦ hproj j :
    ∏ j : Fin (k + 2), ((S.image (omitCoord j)).card : ℝ) ≤ ∏ _j : Fin (k + 2),
      (K.faceCount k : ℝ)).trans_eq (by rw [Finset.prod_const, Finset.card_fin]))

/-- Universal simplicial shadow inequality (`ex_article.tex`, line 574):
`m_{k+1} ≤ m_k^{1 + 1 / (k + 1)}`. -/
theorem faceCount_succ_le_rpow {ι : Type*} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (k : ℕ) :
    (K.faceCount (k + 1) : ℝ) ≤ (K.faceCount k : ℝ) ^ ((1 : ℝ) + 1 / ((k + 1 : ℕ) : ℝ)) := by
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hrpow := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg _) _) (faceCount_succ_pow_le K k)
    (show 0 ≤ 1 / ((k + 1 : ℕ) : ℝ) by positivity)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hk1_pos.ne',
    Real.rpow_one, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)] at hrpow
  exact hrpow.trans_eq (by congr 1; push_cast; field_simp [hk1_pos.ne']; ring)

private lemma worst_case_step {ι : Type*} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (k pN : ℕ) (hm_k : 0 < K.faceCount k)
    {A C p : ℝ} (hC : 0 ≤ C)
    (h1 : A ≤ C * (K.faceCount (k + 1) : ℝ) ^ pN * (K.faceCount k : ℝ)⁻¹ ^ 3)
    (hp : p = ((pN : ℝ) - 3) + (pN : ℝ) / ((k + 1 : ℕ) : ℝ)) :
    A ≤ C * (K.faceCount k : ℝ) ^ p := by
  set mk : ℝ := (K.faceCount k : ℝ); set mk1 : ℝ := (K.faceCount (k + 1) : ℝ)
  have hmk : 0 < mk := Nat.cast_pos.mpr hm_k
  have hpow : mk1 ^ pN ≤ mk ^ ((pN : ℝ) + (pN : ℝ) / ((k + 1 : ℕ) : ℝ)) :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (faceCount_succ_le_rpow K k) pN).trans_eq
      ((Real.rpow_natCast _ pN).symm.trans ((Real.rpow_mul hmk.le _ _).symm.trans (by ring_nf)))
  have h2 : mk1 ^ pN * mk⁻¹ ^ 3 ≤ mk ^ p := by
    refine (mul_le_mul_of_nonneg_right hpow (by positivity)).trans_eq ?_
    rw [show mk⁻¹ ^ 3 = mk ^ (-((3 : ℕ) : ℝ)) by
      rw [Real.rpow_neg hmk.le, Real.rpow_natCast, inv_pow], ← Real.rpow_add hmk, hp]; ring_nf
  rw [mul_assoc C] at h1; exact h1.trans (mul_le_mul_of_nonneg_left h2 hC)

/-- Worst-case KID complexity bound (`ex_article.tex`, line 574) matching the fixed-denominator
expectation theorem `thm_error_gerRamp_fixed_denom` with `O(m_{k+1})` matvec cost. -/
theorem worst_case_kid_complexity {ι : Type*} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (k : ℕ) (hm_k : 0 < K.faceCount k)
    (hm_le : K.faceCount k ≤ K.faceCount (k + 1)) {δ L K_inf : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (hL : 1 ≤ L) (hK : 1 ≤ K_inf) :
    let mk : ℝ := (K.faceCount k : ℝ); let mk1 : ℝ := (K.faceCount (k + 1) : ℝ)
    let M : ℕ := Nat.ceil (24 * L * mk1 / (δ * mk))
    let Nz : ℕ := Nat.ceil ((64 * K_inf ^ 2 / Real.pi ^ 2) * mk1 ^ 2 / (δ ^ 2 * mk ^ 2))
    (M : ℝ) * (Nz : ℝ) * mk1 ≤
      (25 * L * (65 * K_inf ^ 2 / Real.pi ^ 2 + 1)) * δ⁻¹ ^ 3 *
        mk ^ ((1 : ℝ) + 4 / ((k + 1 : ℕ) : ℝ)) :=
  worst_case_step K k 4 hm_k (by positivity)
    (kid_complexity_bound K k hm_k hm_le hδ0 hδ1 hL hK) (by norm_num)

/-- Worst-case KID complexity bound matching `thm_error_gerRamp_fixed_denom` for dense
`m_{k+1} × m_{k+1}` matvecs. -/
theorem worst_case_kid_complexity_sq {ι : Type*} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (k : ℕ) (hm_k : 0 < K.faceCount k)
    (hm_le : K.faceCount k ≤ K.faceCount (k + 1)) {δ L K_inf : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (hL : 1 ≤ L) (hK : 1 ≤ K_inf) :
    let mk : ℝ := (K.faceCount k : ℝ); let mk1 : ℝ := (K.faceCount (k + 1) : ℝ)
    let M : ℕ := Nat.ceil (24 * L * mk1 / (δ * mk))
    let Nz : ℕ := Nat.ceil ((64 * K_inf ^ 2 / Real.pi ^ 2) * mk1 ^ 2 / (δ ^ 2 * mk ^ 2))
    (M : ℝ) * (Nz : ℝ) * mk1 ^ 2 ≤
      (25 * L * (65 * K_inf ^ 2 / Real.pi ^ 2 + 1)) * δ⁻¹ ^ 3 *
        mk ^ ((2 : ℝ) + 5 / ((k + 1 : ℕ) : ℝ)) :=
  worst_case_step K k 5 hm_k (by positivity)
    (kid_complexity_bound_sq K k hm_k hm_le hδ0 hδ1 hL hK) (by norm_num)

/-- Worst-case complexity bound matching the self-normalized high-probability theorem
`thm_error_kid_self_normalized_prob` (`O(m_{k+1})` matvec cost), bounded by
`m_k^{5 + 8 / (k + 1)}`. -/
theorem worst_case_kid_complexity_self_normalized {ι : Type*} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)] (k : ℕ)
    (hm_k : 0 < K.faceCount k) (hm_le : K.faceCount k ≤ K.faceCount (k + 1))
    {δ η L K_inf : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hL : 1 ≤ L) (hK : 1 ≤ K_inf) :
    let mk : ℝ := (K.faceCount k : ℝ); let mk1 : ℝ := (K.faceCount (k + 1) : ℝ)
    let M : ℕ := Nat.ceil (24 * L * mk1 * (mk1 + 1) / (δ * mk))
    let Nz : ℕ := Nat.ceil ((64 * K_inf ^ 2 / (Real.pi ^ 2 * η)) *
      mk1 ^ 3 * (mk1 + 1) ^ 2 / (δ ^ 2 * mk ^ 2))
    (M : ℝ) * (Nz : ℝ) * mk1 ≤
      (49 * L * (256 * K_inf ^ 2 / Real.pi ^ 2 + 1)) * η⁻¹ * δ⁻¹ ^ 3 *
        mk ^ ((5 : ℝ) + 8 / ((k + 1 : ℕ) : ℝ)) :=
  worst_case_step K k 8 hm_k (by positivity)
    (kid_complexity_bound_self_normalized K k hm_k hm_le hδ0 hδ1 hη0 hη1 hL hK) (by norm_num)

end LoomisWhitneyAndShadowComplexity
end Papers.arxiv_2502_07558
