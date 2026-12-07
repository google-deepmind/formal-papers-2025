module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Grazioli, Yukuan Hu, Eric Cancès,
   "Critical point search and linear response theory for computing electronic excitation
   energies of molecular systems. Part I: General framework, application to Hartree-Fock and
   DFT", arXiv:2506.16420 (v2), https://arxiv.org/abs/2506.16420, DOI:
   https://doi.org/10.1063/5.0302841. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2506_16420.GrassmannDynamics
public import TauCeti.Analysis.Analytic.Inverse
public import TauCeti.Analysis.Normed.Algebra.SquareRoot
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Real-Analytic Local Chart and Compactness of Complex Grassmannians

Real-analytic local chart `grassmannChartMat` on `GrassmannProjector r Nb` around a unitary
diagonal projector `diagProjector hdim U` using `TauCeti.sqrtNearOne`, its Fréchet derivative at
`0`, its two-sided local inverse via `blockOffDiag`, and compactness of `GrassmannProjector r Nb`
under standard Lean axioms (`arXiv:2506.16420v2`, Section 3.1 & Section 4.2).

## Main declarations

* `diagProjector`, `blockOffDiag`: base unitary projector and off-diagonal block projection.
* `chartA`, `chartB`, `grassmannChartMat`, `grassmannChartDeriv0`: real-analytic Grassmann chart.
* `analyticAt_grassmannChartMat_zero`, `hasFDerivAt_grassmannChartMat_zero`,
  `exists_ball_grassmannChartMat_mem_projector`, `eventually_grassmannChartMat_blockOffDiag`:
  analyticity, derivative at `0`, projector locus membership, and local inverse property.
* `isCompact_grassmannProjector`, `instCompactSpaceGrassmannProjector`: compactness of
  `GrassmannProjector r Nb`.

## Source correspondence

* `LR_Kahler_v2.tex` (`arXiv:2506.16420v2`), Section 3.1
  (`\label{subsec:geo_Grassmann}`, lines 408–435) and Section 4.2 (lines 737–795).

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2506_16420

open Complex Matrix Filter Topology
open scoped Matrix.Norms.Frobenius

/-! ### 1. Unitary Diagonal Projector and Off-Diagonal Block Extraction -/

section BaseAndOffDiag

/-- Rank-`r` Grassmann projector `U * blockProj r m hdim * U^*` associated to a unitary basis `U`
and dimension split `r + m = Nb`. -/
def diagProjector {r m Nb : ℕ} (hdim : r + m = Nb) (U : Matrix.unitaryGroup (Fin Nb) ℂ) :
    GrassmannProjector r Nb :=
  ⟨U.1 * blockProj r m hdim * star U.1, by
    have hU1 : star U.1 * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.1 U.2
    have hstarU : (star U.1)ᴴ = U.1 := by rw [← Matrix.star_eq_conjTranspose, star_star]
    have hP_herm : (blockProj r m hdim).IsHermitian := by
      rw [Matrix.IsHermitian, blockProj_def, conjTranspose_blockMatrix]; simp
    have hP_idem : blockProj r m hdim * blockProj r m hdim = blockProj r m hdim := by
      simp [blockProj_def]
    refine ⟨?_, ?_, ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hstarU,
        ← Matrix.star_eq_conjTranspose U.1, hP_herm, Matrix.mul_assoc]
    · simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star U.1) U.1, hU1, Matrix.one_mul,
        ← Matrix.mul_assoc (blockProj r m hdim) (blockProj r m hdim), hP_idem]
    · rw [Matrix.trace_mul_comm (U.1 * blockProj r m hdim) (star U.1),
        ← Matrix.mul_assoc (star U.1) U.1, hU1, Matrix.one_mul, blockProj_def,
        trace_blockMatrix, Matrix.trace_zero, add_zero, Matrix.trace_one, Fintype.card_fin]⟩

@[simp, grind =]
theorem coe_diagProjector {r m Nb : ℕ} (hdim : r + m = Nb)
    (U : Matrix.unitaryGroup (Fin Nb) ℂ) :
    (diagProjector hdim U).1 = U.1 * blockProj r m hdim * star U.1 := by rfl

private theorem star_mul_unitary_conj' {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (M : Matrix (Fin n) (Fin n) ℂ) : U.1ᴴ * (U.1 * M * star U.1) * U.1 = M := by
  have hU2 : star U.1 * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.1 U.2
  rw [← Matrix.star_eq_conjTranspose U.1]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (star U.1) U.1, hU2, Matrix.one_mul, Matrix.mul_one]

/-- Continuous `ℝ`-linear projection extracting the `(r × m)` upper-right block of `U^* M U`. -/
def blockOffDiag {r m Nb : ℕ} (hdim : r + m = Nb) (U : Matrix.unitaryGroup (Fin Nb) ℂ) :
    Matrix (Fin Nb) (Fin Nb) ℂ →L[ℝ] Matrix (Fin r) (Fin m) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ Matrix.of fun i a ↦
        (U.1ᴴ * M * U.1) (blockSumEquiv hdim (Sum.inl i)) (blockSumEquiv hdim (Sum.inr a))
      map_add' := fun M N ↦ by ext i a; simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c M ↦ by
        rw [RingHom.id_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), Matrix.mul_smul,
          Matrix.smul_mul]
        rfl }

theorem blockOffDiag_def {r m Nb : ℕ} (hdim : r + m = Nb)
    (U : Matrix.unitaryGroup (Fin Nb) ℂ) (M : Matrix (Fin Nb) (Fin Nb) ℂ) :
    blockOffDiag hdim U M = Matrix.of fun i a ↦
      (U.1ᴴ * M * U.1) (blockSumEquiv hdim (Sum.inl i)) (blockSumEquiv hdim (Sum.inr a)) := by rfl

@[simp, grind =]
theorem blockOffDiag_apply {r m Nb : ℕ} (hdim : r + m = Nb)
    (U : Matrix.unitaryGroup (Fin Nb) ℂ) (M : Matrix (Fin Nb) (Fin Nb) ℂ)
    (i : Fin r) (a : Fin m) :
    blockOffDiag hdim U M i a =
      (U.1ᴴ * M * U.1) (blockSumEquiv hdim (Sum.inl i)) (blockSumEquiv hdim (Sum.inr a)) := by rfl

@[simp]
theorem blockOffDiag_blockMatrix {r m Nb : ℕ} (hdim : r + m = Nb)
    (U : Matrix.unitaryGroup (Fin Nb) ℂ) (A : Matrix (Fin r) (Fin r) ℂ)
    (X : Matrix (Fin r) (Fin m) ℂ) (Y : Matrix (Fin m) (Fin r) ℂ)
    (D : Matrix (Fin m) (Fin m) ℂ) :
    blockOffDiag hdim U (U.1 * blockMatrix hdim A X Y D * star U.1) = X := by
  ext i a; rw [blockOffDiag_apply, star_mul_unitary_conj', blockMatrix_def]; simp

theorem blockOffDiag_diagProjector {r m Nb : ℕ} (hdim : r + m = Nb)
    (U : Matrix.unitaryGroup (Fin Nb) ℂ) :
    blockOffDiag hdim U (diagProjector hdim U).1 = 0 := by
  rw [coe_diagProjector, blockProj_def, blockOffDiag_blockMatrix]

end BaseAndOffDiag

/-! ### 2. Real-Analytic Local Chart via `TauCeti.sqrtNearOne` -/

section RealAnalyticChart

private def entryCLM (r m : ℕ) (i : Fin r) (j : Fin m) :
    Matrix (Fin r) (Fin m) ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private def matrixOfCLM (r m : ℕ) : (Fin r → Fin m → ℂ) →L[ℝ] Matrix (Fin r) (Fin m) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private def conjTransposeCLM (r m : ℕ) :
    Matrix (Fin r) (Fin m) ℂ →L[ℝ] Matrix (Fin m) (Fin r) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.conjTranspose, map_add' := Matrix.conjTranspose_add
      map_smul' := fun c A ↦ by
        rw [RingHom.id_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), Matrix.conjTranspose_smul,
          RCLike.star_def, show starRingEnd ℂ (algebraMap ℝ ℂ c) = algebraMap ℝ ℂ c from
            Complex.ext rfl (by simp)]
        rfl }

private def blockConjMapCLM {r m Nb : ℕ} (hdim : r + m = Nb)
    (U : Matrix.unitaryGroup (Fin Nb) ℂ) :
    (Matrix (Fin r) (Fin r) ℂ × Matrix (Fin r) (Fin m) ℂ ×
      Matrix (Fin m) (Fin r) ℂ × Matrix (Fin m) (Fin m) ℂ) →L[ℝ]
        Matrix (Fin Nb) (Fin Nb) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ U.1 * blockMatrix hdim p.1 p.2.1 p.2.2.1 p.2.2.2 * star U.1
      map_add' := fun p q ↦ by
        simp only [Prod.fst_add, Prod.snd_add, ← blockMatrix_add, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c p ↦ by
        rw [RingHom.id_apply, RCLike.real_smul_eq_coe_smul (K := ℂ)]
        simp only [Prod.smul_fst, Prod.smul_snd, RCLike.real_smul_eq_coe_smul (K := ℂ),
          ← blockMatrix_smul, Matrix.mul_smul, Matrix.smul_mul] }

private theorem analyticAt_matrix_of_entries {r m s t : ℕ}
    {M : Matrix (Fin r) (Fin m) ℂ → Matrix (Fin s) (Fin t) ℂ}
    (hM : ∀ i j, AnalyticAt ℝ (fun X ↦ M X i j) 0) : AnalyticAt ℝ M 0 := by
  have hpi : AnalyticAt ℝ (fun X i j ↦ M X i j) 0 :=
    analyticAt_pi_iff.mpr fun i ↦ analyticAt_pi_iff.mpr fun j ↦ hM i j
  change AnalyticAt ℝ (fun X ↦ matrixOfCLM s t (fun i j ↦ M X i j)) 0
  exact ((matrixOfCLM s t).analyticAt _).comp hpi

private def zeroFrobCLM (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : E →L[ℝ] F := 0

private theorem hasFDerivAt_sqrtNearOne_comp_zero {r m s : ℕ}
    {f : Matrix (Fin r) (Fin m) ℂ → Matrix (Fin s) (Fin s) ℂ}
    (hf : HasFDerivAt f (zeroFrobCLM (Matrix (Fin r) (Fin m) ℂ) (Matrix (Fin s) (Fin s) ℂ)) 0)
    (hf0 : f 0 = 1) :
    HasFDerivAt (fun X ↦ TauCeti.sqrtNearOne (Matrix (Fin s) (Fin s) ℂ) (f X))
      (zeroFrobCLM (Matrix (Fin r) (Fin m) ℂ) (Matrix (Fin s) (Fin s) ℂ)) 0 := by
  obtain ⟨L, hL⟩ :=
    (TauCeti.analyticAt_sqrtNearOne (A := Matrix (Fin s) (Fin s) ℂ)).differentiableAt
  rw [← hf0] at hL
  exact (hL.comp 0 hf).congr_fderiv (ContinuousLinearMap.comp_zero L)

/-- Upper-left diagonal chart block `A(X) = (1 / 2) • (1 + sqrtNearOne (1 - 4 • (X * Xᴴ)))`. -/
def chartA {r m : ℕ} (X : Matrix (Fin r) (Fin m) ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  (1 / 2 : ℂ) • (1 + TauCeti.sqrtNearOne (Matrix (Fin r) (Fin r) ℂ) (1 - (4 : ℂ) • (X * Xᴴ)))

/-- Lower-right diagonal chart block `B(X) = (1 / 2) • (1 - sqrtNearOne (1 - 4 • (Xᴴ * X)))`. -/
def chartB {r m : ℕ} (X : Matrix (Fin r) (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  (1 / 2 : ℂ) • (1 - TauCeti.sqrtNearOne (Matrix (Fin m) (Fin m) ℂ) (1 - (4 : ℂ) • (Xᴴ * X)))

/-- Real-analytic local matrix chart around `diagProjector hdim U`:
$$\Phi_U(X) = U \begin{pmatrix} A(X) & X \\ X^* & B(X) \end{pmatrix} U^*.$$ -/
def grassmannChartMat {r m Nb : ℕ} (hdim : r + m = Nb) (U : Matrix.unitaryGroup (Fin Nb) ℂ)
    (X : Matrix (Fin r) (Fin m) ℂ) : Matrix (Fin Nb) (Fin Nb) ℂ :=
  U.1 * blockMatrix hdim (chartA X) X Xᴴ (chartB X) * star U.1

theorem chartA_def {r m : ℕ} (X : Matrix (Fin r) (Fin m) ℂ) : chartA X =
    (1 / 2 : ℂ) • (1 + TauCeti.sqrtNearOne (Matrix (Fin r) (Fin r) ℂ) (1 - (4 : ℂ) • (X * Xᴴ))) :=
  by rfl

theorem chartB_def {r m : ℕ} (X : Matrix (Fin r) (Fin m) ℂ) : chartB X =
    (1 / 2 : ℂ) • (1 - TauCeti.sqrtNearOne (Matrix (Fin m) (Fin m) ℂ) (1 - (4 : ℂ) • (Xᴴ * X))) :=
  by rfl

theorem grassmannChartMat_def {r m Nb : ℕ} (hdim : r + m = Nb)
    (U : Matrix.unitaryGroup (Fin Nb) ℂ) (X : Matrix (Fin r) (Fin m) ℂ) :
    grassmannChartMat hdim U X =
      U.1 * blockMatrix hdim (chartA X) X Xᴴ (chartB X) * star U.1 := by rfl

@[simp] theorem chartA_zero {r m : ℕ} : chartA (0 : Matrix (Fin r) (Fin m) ℂ) = 1 := by
  simp only [chartA_def, Matrix.zero_mul, smul_zero, sub_zero, TauCeti.sqrtNearOne_one]
  rw [← two_smul ℂ (1 : Matrix (Fin r) (Fin r) ℂ), smul_smul]; norm_num

@[simp] theorem chartB_zero {r m : ℕ} : chartB (0 : Matrix (Fin r) (Fin m) ℂ) = 0 := by
  simp only [chartB_def, Matrix.conjTranspose_zero, Matrix.zero_mul, smul_zero, sub_zero,
    TauCeti.sqrtNearOne_one, sub_self, smul_zero]

@[simp] theorem grassmannChartMat_zero {r m Nb : ℕ} (hdim : r + m = Nb)
    (U : Matrix.unitaryGroup (Fin Nb) ℂ) :
    grassmannChartMat hdim U 0 = (diagProjector hdim U).1 := by
  simp [grassmannChartMat_def, coe_diagProjector, blockProj_def]

@[simp] theorem blockOffDiag_grassmannChartMat {r m Nb : ℕ} (hdim : r + m = Nb)
    (U : Matrix.unitaryGroup (Fin Nb) ℂ) (X : Matrix (Fin r) (Fin m) ℂ) :
    blockOffDiag hdim U (grassmannChartMat hdim U X) = X := by
  rw [grassmannChartMat_def, blockOffDiag_blockMatrix]

private theorem analyticAt_mul_conjTranspose_zero (r m : ℕ) :
    AnalyticAt ℝ (fun X : Matrix (Fin r) (Fin m) ℂ ↦ X * Xᴴ) 0 := by
  refine analyticAt_matrix_of_entries fun i j ↦ ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact Finset.analyticAt_fun_sum Finset.univ fun k _ ↦ ((entryCLM r m i k).analyticAt 0).fun_mul
    ((Complex.conjCLE.analyticAt _).comp ((entryCLM r m j k).analyticAt 0))

private theorem analyticAt_conjTranspose_mul_zero (r m : ℕ) :
    AnalyticAt ℝ (fun X : Matrix (Fin r) (Fin m) ℂ ↦ Xᴴ * X) 0 := by
  refine analyticAt_matrix_of_entries fun i j ↦ ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact Finset.analyticAt_fun_sum Finset.univ fun k _ ↦
    ((Complex.conjCLE.analyticAt _).comp ((entryCLM r m k i).analyticAt 0)).fun_mul
      ((entryCLM r m k j).analyticAt 0)

private theorem tendsto_norm_zero (E : Type*) [NormedAddCommGroup E] :
    Tendsto (fun x : E ↦ ‖x‖) (𝓝 0) (𝓝 0) := by
  simpa only [norm_zero] using (continuous_norm.continuousAt (x := (0 : E))).tendsto

private theorem hasFDerivAt_mul_conjTranspose_zero (r m : ℕ) :
    HasFDerivAt (fun X : Matrix (Fin r) (Fin m) ℂ ↦ X * Xᴴ)
      (zeroFrobCLM (Matrix (Fin r) (Fin m) ℂ) (Matrix (Fin r) (Fin r) ℂ)) 0 := by
  apply hasFDerivAt_iff_tendsto.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_norm_zero (Matrix (Fin r) (Fin m) ℂ)) (fun X ↦ by positivity) (fun X ↦ ?_)
  simp only [sub_zero, Matrix.zero_mul, zeroFrobCLM, zero_apply]
  calc ‖X‖⁻¹ * ‖X * Xᴴ‖ ≤ ‖X‖⁻¹ * (‖X‖ * ‖Xᴴ‖) := by
        gcongr; exact Matrix.frobenius_norm_mul X Xᴴ
    _ = ‖X‖⁻¹ * (‖X‖ * ‖X‖) := by rw [Matrix.frobenius_norm_conjTranspose]
    _ ≤ ‖X‖ := by
        by_cases h : ‖X‖ = 0
        · simp [h]
        · rw [← mul_assoc, inv_mul_cancel₀ h, one_mul]

private theorem hasFDerivAt_conjTranspose_mul_zero (r m : ℕ) :
    HasFDerivAt (fun X : Matrix (Fin r) (Fin m) ℂ ↦ Xᴴ * X)
      (zeroFrobCLM (Matrix (Fin r) (Fin m) ℂ) (Matrix (Fin m) (Fin m) ℂ)) 0 := by
  apply hasFDerivAt_iff_tendsto.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_norm_zero (Matrix (Fin r) (Fin m) ℂ)) (fun X ↦ by positivity) (fun X ↦ ?_)
  simp only [sub_zero, Matrix.conjTranspose_zero, Matrix.zero_mul, zeroFrobCLM, zero_apply]
  calc ‖X‖⁻¹ * ‖Xᴴ * X‖ ≤ ‖X‖⁻¹ * (‖Xᴴ‖ * ‖X‖) := by
        gcongr; exact Matrix.frobenius_norm_mul Xᴴ X
    _ = ‖X‖⁻¹ * (‖X‖ * ‖X‖) := by rw [Matrix.frobenius_norm_conjTranspose]
    _ ≤ ‖X‖ := by
        by_cases h : ‖X‖ = 0
        · simp [h]
        · rw [← mul_assoc, inv_mul_cancel₀ h, one_mul]

/-- `chartA` is real-analytic at `0`. -/
theorem analyticAt_chartA_zero {r m : ℕ} : AnalyticAt ℝ (chartA (r := r) (m := m)) 0 := by
  have harg : AnalyticAt ℝ (fun X : Matrix (Fin r) (Fin m) ℂ ↦ 1 - (4 : ℂ) • (X * Xᴴ)) 0 :=
    analyticAt_const.sub ((analyticAt_mul_conjTranspose_zero r m).const_smul (c := (4 : ℂ)))
  exact (analyticAt_const.add
    ((TauCeti.analyticAt_sqrtNearOne (A := Matrix (Fin r) (Fin r) ℂ)).comp_of_eq
      harg (by simp))).const_smul (c := (1 / 2 : ℂ))

/-- `chartB` is real-analytic at `0`. -/
theorem analyticAt_chartB_zero {r m : ℕ} : AnalyticAt ℝ (chartB (r := r) (m := m)) 0 := by
  have harg : AnalyticAt ℝ (fun X : Matrix (Fin r) (Fin m) ℂ ↦ 1 - (4 : ℂ) • (Xᴴ * X)) 0 :=
    analyticAt_const.sub ((analyticAt_conjTranspose_mul_zero r m).const_smul (c := (4 : ℂ)))
  exact (analyticAt_const.sub
    ((TauCeti.analyticAt_sqrtNearOne (A := Matrix (Fin m) (Fin m) ℂ)).comp_of_eq
      harg (by simp))).const_smul (c := (1 / 2 : ℂ))

private theorem hasFDerivAt_chartA_zero {r m : ℕ} :
    HasFDerivAt (chartA (r := r) (m := m))
      (zeroFrobCLM (Matrix (Fin r) (Fin m) ℂ) (Matrix (Fin r) (Fin r) ℂ)) 0 := by
  have harg : HasFDerivAt (fun X : Matrix (Fin r) (Fin m) ℂ ↦ 1 - (4 : ℂ) • (X * Xᴴ))
      (zeroFrobCLM (Matrix (Fin r) (Fin m) ℂ) (Matrix (Fin r) (Fin r) ℂ)) 0 :=
    (((hasFDerivAt_mul_conjTranspose_zero r m).const_smul (4 : ℂ)).const_sub 1).congr_fderiv
      (by ext X i j; simp [zeroFrobCLM])
  exact (((hasFDerivAt_sqrtNearOne_comp_zero harg (by simp)).const_add 1).const_smul
    (1 / 2 : ℂ)).congr_fderiv (by ext X i j; simp [zeroFrobCLM])

private theorem hasFDerivAt_chartB_zero {r m : ℕ} :
    HasFDerivAt (chartB (r := r) (m := m))
      (zeroFrobCLM (Matrix (Fin r) (Fin m) ℂ) (Matrix (Fin m) (Fin m) ℂ)) 0 := by
  have harg : HasFDerivAt (fun X : Matrix (Fin r) (Fin m) ℂ ↦ 1 - (4 : ℂ) • (Xᴴ * X))
      (zeroFrobCLM (Matrix (Fin r) (Fin m) ℂ) (Matrix (Fin m) (Fin m) ℂ)) 0 :=
    (((hasFDerivAt_conjTranspose_mul_zero r m).const_smul (4 : ℂ)).const_sub 1).congr_fderiv
      (by ext X i j; simp [zeroFrobCLM])
  exact (((hasFDerivAt_sqrtNearOne_comp_zero harg (by simp)).const_sub 1).const_smul
    (1 / 2 : ℂ)).congr_fderiv (by ext X i j; simp [zeroFrobCLM])

private theorem grassmannChartMat_eq_blockConj {r m Nb : ℕ} (hdim : r + m = Nb)
    (U : Matrix.unitaryGroup (Fin Nb) ℂ) :
    grassmannChartMat hdim U = fun X ↦
      blockConjMapCLM hdim U (chartA X, X, conjTransposeCLM r m X, chartB X) := by
  ext X i j; rfl

/-- `grassmannChartMat hdim U` is real-analytic at `0`. -/
theorem analyticAt_grassmannChartMat_zero {r m Nb : ℕ} (hdim : r + m = Nb)
    (U : Matrix.unitaryGroup (Fin Nb) ℂ) :
    AnalyticAt ℝ (grassmannChartMat hdim U) 0 := by
  rw [grassmannChartMat_eq_blockConj hdim U]
  exact ((blockConjMapCLM hdim U).analyticAt _).comp (analyticAt_chartA_zero.prod
    ((analyticAt_id (𝕜 := ℝ)).prod
      (((conjTransposeCLM r m).analyticAt 0).prod analyticAt_chartB_zero)))

/-- Tangent map at `X = 0` of `grassmannChartMat hdim U`:
`δX ↦ U * blockMatrix hdim 0 δX δXᴴ 0 * U^*`. -/
def grassmannChartDeriv0 {r m Nb : ℕ} (hdim : r + m = Nb)
    (U : Matrix.unitaryGroup (Fin Nb) ℂ) :
    Matrix (Fin r) (Fin m) ℂ →L[ℝ] Matrix (Fin Nb) (Fin Nb) ℂ :=
  (blockConjMapCLM hdim U).comp
    ((zeroFrobCLM (Matrix (Fin r) (Fin m) ℂ) (Matrix (Fin r) (Fin r) ℂ)).prod
      ((ContinuousLinearMap.id ℝ (Matrix (Fin r) (Fin m) ℂ)).prod
        ((conjTransposeCLM r m).prod
          (zeroFrobCLM (Matrix (Fin r) (Fin m) ℂ) (Matrix (Fin m) (Fin m) ℂ)))))

@[simp, grind =]
theorem grassmannChartDeriv0_apply {r m Nb : ℕ} (hdim : r + m = Nb)
    (U : Matrix.unitaryGroup (Fin Nb) ℂ) (δX : Matrix (Fin r) (Fin m) ℂ) :
    grassmannChartDeriv0 hdim U δX = U.1 * blockMatrix hdim 0 δX δXᴴ 0 * star U.1 := by rfl

/-- Fréchet derivative of `grassmannChartMat hdim U` at `0`:
`δX ↦ U * blockMatrix hdim 0 δX δXᴴ 0 * U^*`. -/
theorem hasFDerivAt_grassmannChartMat_zero {r m Nb : ℕ} (hdim : r + m = Nb)
    (U : Matrix.unitaryGroup (Fin Nb) ℂ) :
    HasFDerivAt (grassmannChartMat hdim U) (grassmannChartDeriv0 hdim U) 0 := by
  rw [grassmannChartMat_eq_blockConj hdim U]
  exact (blockConjMapCLM hdim U).hasFDerivAt.comp 0 (hasFDerivAt_chartA_zero.prodMk
    ((hasFDerivAt_id 0).prodMk (((conjTransposeCLM r m).hasFDerivAt (x := 0)).prodMk
      hasFDerivAt_chartB_zero)))

end RealAnalyticChart

/-! ### 3. Projector Locus Properties Near `0` and Two-Sided Local Inverse -/

section ProjectorNeighborhood

private theorem tendsto_one_sub_four_mul_conjTranspose {r m : ℕ} :
    Tendsto (fun X : Matrix (Fin r) (Fin m) ℂ ↦ 1 - (4 : ℂ) • (X * Xᴴ)) (𝓝 0) (𝓝 1) := by
  have hcont : Continuous (fun X : Matrix (Fin r) (Fin m) ℂ ↦ 1 - (4 : ℂ) • (X * Xᴴ)) :=
    continuous_const.sub ((continuous_const (y := (4 : ℂ))).smul (continuous_matrix fun i j ↦ by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]; fun_prop))
  simpa using (hcont.continuousAt (x := 0)).tendsto

private theorem tendsto_one_sub_four_conjTranspose_mul {r m : ℕ} :
    Tendsto (fun X : Matrix (Fin r) (Fin m) ℂ ↦ 1 - (4 : ℂ) • (Xᴴ * X)) (𝓝 0) (𝓝 1) := by
  have hcont : Continuous (fun X : Matrix (Fin r) (Fin m) ℂ ↦ 1 - (4 : ℂ) • (Xᴴ * X)) :=
    continuous_const.sub ((continuous_const (y := (4 : ℂ))).smul (continuous_matrix fun i j ↦ by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]; fun_prop))
  simpa using (hcont.continuousAt (x := 0)).tendsto

/-- Near `X = 0`, `chartA X` is Hermitian. -/
theorem eventually_chartA_isHermitian {r m : ℕ} :
    ∀ᶠ X in 𝓝 (0 : Matrix (Fin r) (Fin m) ℂ), (chartA X).IsHermitian := by
  have hfix := TauCeti.eventually_sqrtNearOne_fixed (A := Matrix (Fin r) (Fin r) ℂ)
    (adj := Matrix.conjTranspose) (conjTransposeCLM r r).continuous.continuousAt
    Matrix.conjTranspose_mul
  filter_upwards [tendsto_one_sub_four_mul_conjTranspose.eventually hfix] with X hX
  have harg : (1 - (4 : ℂ) • (X * Xᴴ))ᴴ = 1 - (4 : ℂ) • (X * Xᴴ) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]; simp
  rw [Matrix.IsHermitian, chartA_def, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_one, hX harg]
  simp

/-- Near `X = 0`, `chartB X` is Hermitian. -/
theorem eventually_chartB_isHermitian {r m : ℕ} :
    ∀ᶠ X in 𝓝 (0 : Matrix (Fin r) (Fin m) ℂ), (chartB X).IsHermitian := by
  have hfix := TauCeti.eventually_sqrtNearOne_fixed (A := Matrix (Fin m) (Fin m) ℂ)
    (adj := Matrix.conjTranspose) (conjTransposeCLM m m).continuous.continuousAt
    Matrix.conjTranspose_mul
  filter_upwards [tendsto_one_sub_four_conjTranspose_mul.eventually hfix] with X hX
  have harg : (1 - (4 : ℂ) • (Xᴴ * X))ᴴ = 1 - (4 : ℂ) • (Xᴴ * X) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]; simp
  rw [Matrix.IsHermitian, chartB_def, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_one, hX harg]
  simp

/-- Near `X = 0`, `grassmannChartMat hdim U X` is Hermitian. -/
theorem eventually_grassmannChartMat_isHermitian {r m Nb : ℕ} (hdim : r + m = Nb)
    (U : Matrix.unitaryGroup (Fin Nb) ℂ) :
    ∀ᶠ X in 𝓝 (0 : Matrix (Fin r) (Fin m) ℂ), (grassmannChartMat hdim U X).IsHermitian := by
  filter_upwards [eventually_chartA_isHermitian, eventually_chartB_isHermitian] with X hA hB
  have hstarU : (star U.1)ᴴ = U.1 := by rw [← Matrix.star_eq_conjTranspose, star_star]
  rw [Matrix.IsHermitian, grassmannChartMat_def, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, hstarU, ← Matrix.star_eq_conjTranspose U.1,
    conjTranspose_blockMatrix, hA, hB, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- Near `X = 0`, `grassmannChartMat hdim U X` is idempotent. -/
theorem eventually_grassmannChartMat_mul_self {r m Nb : ℕ} (hdim : r + m = Nb)
    (U : Matrix.unitaryGroup (Fin Nb) ℂ) :
    ∀ᶠ X in 𝓝 (0 : Matrix (Fin r) (Fin m) ℂ),
      grassmannChartMat hdim U X * grassmannChartMat hdim U X = grassmannChartMat hdim U X := by
  let P : Matrix (Fin r) (Fin m) ℂ → Matrix (Fin r) (Fin r) ℂ :=
    fun X ↦ TauCeti.sqrtNearOne (Matrix (Fin r) (Fin r) ℂ) (1 - (4 : ℂ) • (X * Xᴴ))
  let Q : Matrix (Fin r) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ :=
    fun X ↦ TauCeti.sqrtNearOne (Matrix (Fin m) (Fin m) ℂ) (1 - (4 : ℂ) • (Xᴴ * X))
  have hP_tend : Tendsto (fun X ↦ 1 - P X) (𝓝 0) (𝓝 0) := by
    have ht := (TauCeti.continuousAt_sqrtNearOne (A := Matrix (Fin r) (Fin r) ℂ)).tendsto.comp
      (tendsto_one_sub_four_mul_conjTranspose (r := r) (m := m))
    simpa [TauCeti.sqrtNearOne_one, sub_self] using
      (tendsto_const_nhds (x := (1 : Matrix (Fin r) (Fin r) ℂ))).sub ht
  have hQ_tend : Tendsto (fun X ↦ 1 - Q X) (𝓝 0) (𝓝 0) := by
    have ht := (TauCeti.continuousAt_sqrtNearOne (A := Matrix (Fin m) (Fin m) ℂ)).tendsto.comp
      (tendsto_one_sub_four_conjTranspose_mul (r := r) (m := m))
    simpa [TauCeti.sqrtNearOne_one, sub_self] using
      (tendsto_const_nhds (x := (1 : Matrix (Fin m) (Fin m) ℂ))).sub ht
  filter_upwards
    [hP_tend.norm.eventually (gt_mem_nhds (by simp : ‖(0 : Matrix (Fin r) (Fin r) ℂ)‖ < 1 / 2)),
     hQ_tend.norm.eventually (gt_mem_nhds (by simp : ‖(0 : Matrix (Fin m) (Fin m) ℂ)‖ < 1 / 2)),
     tendsto_one_sub_four_mul_conjTranspose.eventually TauCeti.eventually_mul_self_sqrtNearOne,
     tendsto_one_sub_four_conjTranspose_mul.eventually TauCeti.eventually_mul_self_sqrtNearOne,
     eventually_chartA_isHermitian, eventually_chartB_isHermitian]
    with X hPn hQn hPsq hQsq hAh hBh
  have hSyl : P X * X = X * Q X := by
    set E : Matrix (Fin r) (Fin m) ℂ := P X * X - X * Q X
    have hPEQ : P X * E + E * Q X = 0 := by
      calc P X * (P X * X - X * Q X) + (P X * X - X * Q X) * Q X
          = (P X * P X) * X - X * (Q X * Q X) := by
              simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
        _ = (1 - (4 : ℂ) • (X * Xᴴ)) * X - X * (1 - (4 : ℂ) • (Xᴴ * X)) := by rw [hPsq, hQsq]
        _ = 0 := by
              simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
                Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]; abel
    have h2E : (2 : ℝ) • E = (1 - P X) * E + E * (1 - Q X) := by
      calc (2 : ℝ) • E = E + E - (P X * E + E * Q X) := by rw [hPEQ, sub_zero, two_smul]
        _ = (1 - P X) * E + E * (1 - Q X) := by
              simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel
    have hnorm : 2 * ‖E‖ ≤ (‖1 - P X‖ + ‖1 - Q X‖) * ‖E‖ := by
      calc 2 * ‖E‖ = ‖(2 : ℝ) • E‖ := by rw [norm_smul, Real.norm_ofNat]
        _ = ‖(1 - P X) * E + E * (1 - Q X)‖ := by rw [h2E]
        _ ≤ ‖(1 - P X) * E‖ + ‖E * (1 - Q X)‖ := norm_add_le _ _
        _ ≤ ‖1 - P X‖ * ‖E‖ + ‖E‖ * ‖1 - Q X‖ :=
              add_le_add (Matrix.frobenius_norm_mul _ _) (Matrix.frobenius_norm_mul _ _)
        _ = (‖1 - P X‖ + ‖1 - Q X‖) * ‖E‖ := by ring
    exact sub_eq_zero.1 (norm_eq_zero.1 (by nlinarith [norm_nonneg E]))
  have h11 : chartA X * chartA X + X * Xᴴ = chartA X := by
    rw [chartA_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      show (1 / 2 : ℂ) * (1 / 2 : ℂ) = 1 / 4 by norm_num,
      show (1 + P X) * (1 + P X) = 1 + (2 : ℂ) • P X + P X * P X by
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, two_smul]; abel,
      hPsq]
    ext i j; simp; ring
  have h22 : Xᴴ * X + chartB X * chartB X = chartB X := by
    rw [chartB_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      show (1 / 2 : ℂ) * (1 / 2 : ℂ) = 1 / 4 by norm_num,
      show (1 - Q X) * (1 - Q X) = 1 - (2 : ℂ) • Q X + Q X * Q X by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, two_smul]; abel,
      hQsq]
    ext i j; simp; ring
  have h12 : chartA X * X + X * chartB X = X := by
    rw [chartA_def, chartB_def, Matrix.smul_mul, Matrix.mul_smul, ← smul_add,
      Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hSyl]
    ext i j; simp; ring
  have h21 : Xᴴ * chartA X + chartB X * Xᴴ = Xᴴ := by
    have hc := congrArg Matrix.conjTranspose h12
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hAh, hBh]
      at hc
    simpa only [add_comm] using hc
  have hU2 : star U.1 * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.1 U.2
  rw [grassmannChartMat_def]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (star U.1) U.1, hU2, Matrix.one_mul,
    ← Matrix.mul_assoc (blockMatrix hdim _ _ _ _) (blockMatrix hdim _ _ _ _),
    blockMatrix_mul, h11, h12, h21, h22]

private theorem trace_eq_nat_of_mul_self {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (hidem : M * M = M) : ∃ k : ℕ, M.trace = (k : ℂ) := by
  let P := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) M
  have hP : IsIdempotentElem P := by simp only [IsIdempotentElem, P, ← map_mul, hidem]
  have htr := (LinearMap.IsIdempotentElem.isProj_range _
    (ContinuousLinearMap.IsIdempotentElem.toLinearMap hP)).trace
  refine ⟨Module.finrank ℂ (LinearMap.range P.toLinearMap), ?_⟩
  rw [← htr, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
    Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact (Matrix.trace_toLin_eq _ _).symm

/-- Near `X = 0`, `grassmannChartMat hdim U X` has trace `r`. -/
theorem eventually_grassmannChartMat_trace {r m Nb : ℕ} (hdim : r + m = Nb)
    (U : Matrix.unitaryGroup (Fin Nb) ℂ) :
    ∀ᶠ X in 𝓝 (0 : Matrix (Fin r) (Fin m) ℂ), (grassmannChartMat hdim U X).trace = (r : ℂ) := by
  have hcont : ContinuousAt (fun X ↦ (grassmannChartMat hdim U X).trace) 0 := by
    have htr : Continuous (fun M : Matrix (Fin Nb) (Fin Nb) ℂ ↦ M.trace) := by
      unfold Matrix.trace Matrix.diag; fun_prop
    exact htr.continuousAt.comp (analyticAt_grassmannChartMat_zero hdim U).continuousAt
  have hball : ∀ᶠ X in 𝓝 (0 : Matrix (Fin r) (Fin m) ℂ),
      |(grassmannChartMat hdim U X).trace.re - (r : ℝ)| < 1 := by
    have hre : ContinuousAt (fun X ↦ (grassmannChartMat hdim U X).trace.re) 0 :=
      Complex.continuous_re.continuousAt.comp hcont
    have h0 : (grassmannChartMat hdim U 0).trace.re = (r : ℝ) := by
      rw [grassmannChartMat_zero, (diagProjector hdim U).trace, Complex.natCast_re]
    have ht : Tendsto (fun X ↦ (grassmannChartMat hdim U X).trace.re) (𝓝 0) (𝓝 (r : ℝ)) :=
      h0 ▸ hre.tendsto
    simpa [Real.dist_eq] using ht.eventually (Metric.ball_mem_nhds (r : ℝ) one_pos)
  filter_upwards [eventually_grassmannChartMat_mul_self hdim U, hball] with X hidem hdist
  obtain ⟨k, hk⟩ := trace_eq_nat_of_mul_self (grassmannChartMat hdim U X) hidem
  rw [hk] at hdist ⊢
  have hkr : k = r := by
    rcases lt_trichotomy k r with hlt | heq | hgt
    · have h1 : (k : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      rw [Complex.natCast_re, abs_sub_comm, abs_of_pos (by linarith)] at hdist; linarith
    · exact heq
    · have h1 : (r : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      rw [Complex.natCast_re, abs_of_pos (by linarith)] at hdist; linarith
  rw [hkr]

/-- On a sufficiently small open ball around `0`, `grassmannChartMat hdim U` takes values in the
rank-`r` complex Grassmann projector locus. -/
theorem exists_ball_grassmannChartMat_mem_projector {r m Nb : ℕ} (hdim : r + m = Nb)
    (U : Matrix.unitaryGroup (Fin Nb) ℂ) :
    ∃ δ > 0, ∀ X ∈ Metric.ball (0 : Matrix (Fin r) (Fin m) ℂ) δ,
      (grassmannChartMat hdim U X).IsHermitian ∧
      grassmannChartMat hdim U X ^ 2 = grassmannChartMat hdim U X ∧
      (grassmannChartMat hdim U X).trace = (r : ℂ) := by
  have hev : ∀ᶠ X in 𝓝 (0 : Matrix (Fin r) (Fin m) ℂ),
      (grassmannChartMat hdim U X).IsHermitian ∧
      grassmannChartMat hdim U X ^ 2 = grassmannChartMat hdim U X ∧
      (grassmannChartMat hdim U X).trace = (r : ℂ) := by
    filter_upwards [eventually_grassmannChartMat_isHermitian hdim U,
      eventually_grassmannChartMat_mul_self hdim U,
      eventually_grassmannChartMat_trace hdim U] with X hh hid htr
    exact ⟨hh, by rw [sq, hid], htr⟩
  exact Metric.mem_nhds_iff.1 hev

/-- Local two-sided inverse property: for `γ ∈ GrassmannProjector r Nb` near `diagProjector hdim U`,
`grassmannChartMat hdim U (blockOffDiag hdim U γ.1) = γ.1`. -/
theorem eventually_grassmannChartMat_blockOffDiag {r m Nb : ℕ} (hdim : r + m = Nb)
    (U : Matrix.unitaryGroup (Fin Nb) ℂ) :
    ∀ᶠ γ in 𝓝 (diagProjector hdim U),
      grassmannChartMat hdim U (blockOffDiag hdim U γ.1) = γ.1 := by
  let rot : Matrix (Fin Nb) (Fin Nb) ℂ →
      Matrix (Fin r ⊕ Fin m) (Fin r ⊕ Fin m) ℂ :=
    fun M ↦ Matrix.reindex (blockSumEquiv hdim).symm (blockSumEquiv hdim).symm (U.1ᴴ * M * U.1)
  let A : GrassmannProjector r Nb → Matrix (Fin r) (Fin r) ℂ := fun γ ↦ (rot γ.1).toBlocks₁₁
  let B : GrassmannProjector r Nb → Matrix (Fin m) (Fin m) ℂ := fun γ ↦ (rot γ.1).toBlocks₂₂
  have hrot_cont : Continuous rot := by
    refine continuous_matrix fun a b ↦ ?_
    simp only [rot, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]; fun_prop
  have hA_cont : Continuous A := continuous_matrix fun i j ↦
    (continuous_apply_apply (Sum.inl i) (Sum.inl j)).comp (hrot_cont.comp continuous_subtype_val)
  have hB_cont : Continuous B := continuous_matrix fun i j ↦
    (continuous_apply_apply (Sum.inr i) (Sum.inr j)).comp (hrot_cont.comp continuous_subtype_val)
  have hA0 : A (diagProjector hdim U) = 1 := by
    ext i j
    simp [A, rot, coe_diagProjector, star_mul_unitary_conj', blockProj_def, blockMatrix_def]
  have hB0 : B (diagProjector hdim U) = 0 := by
    ext i j
    simp [B, rot, coe_diagProjector, star_mul_unitary_conj', blockProj_def, blockMatrix_def]
  have hr_tend : Tendsto (fun γ : GrassmannProjector r Nb ↦ (2 : ℂ) • A γ - 1)
      (𝓝 (diagProjector hdim U)) (𝓝 1) := by
    have ht : ContinuousAt (fun γ : GrassmannProjector r Nb ↦ (2 : ℂ) • A γ - 1)
        (diagProjector hdim U) :=
      ((hA_cont.continuousAt (x := diagProjector hdim U)).const_smul (2 : ℂ)).sub
        continuousAt_const
    simpa [hA0, two_smul] using ht.tendsto
  have hs_tend : Tendsto (fun γ : GrassmannProjector r Nb ↦ 1 - (2 : ℂ) • B γ)
      (𝓝 (diagProjector hdim U)) (𝓝 1) := by
    have ht : ContinuousAt (fun γ : GrassmannProjector r Nb ↦ 1 - (2 : ℂ) • B γ)
        (diagProjector hdim U) :=
      continuousAt_const.sub
        ((hB_cont.continuousAt (x := diagProjector hdim U)).const_smul (2 : ℂ))
    simpa [hB0] using ht.tendsto
  have hblock (γ : GrassmannProjector r Nb) :
      γ.1 = U.1 * blockMatrix hdim (A γ) (blockOffDiag hdim U γ.1)
        (blockOffDiag hdim U γ.1)ᴴ (B γ) * star U.1 := by
    have hγH : (U.1ᴴ * γ.1 * U.1)ᴴ = U.1ᴴ * γ.1 * U.1 := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        γ.conjTranspose_eq, Matrix.mul_assoc]
    have hC : (rot γ.1).toBlocks₂₁ = (blockOffDiag hdim U γ.1)ᴴ := by
      ext i j
      have hc := congrArg (fun M : Matrix (Fin Nb) (Fin Nb) ℂ ↦
        M (blockSumEquiv hdim (Sum.inr i)) (blockSumEquiv hdim (Sum.inl j))) hγH
      simpa [rot, blockOffDiag_apply, Matrix.conjTranspose_apply, Matrix.toBlocks₂₁,
        Matrix.submatrix_apply, Matrix.reindex_apply] using hc.symm
    have hre : blockMatrix hdim (A γ) (blockOffDiag hdim U γ.1) (blockOffDiag hdim U γ.1)ᴴ (B γ) =
        U.1ᴴ * γ.1 * U.1 := by
      rw [← hC, blockMatrix_def]
      change Matrix.reindex (blockSumEquiv hdim) (blockSumEquiv hdim)
        (Matrix.fromBlocks (rot γ.1).toBlocks₁₁ (rot γ.1).toBlocks₁₂
          (rot γ.1).toBlocks₂₁ (rot γ.1).toBlocks₂₂) = U.1ᴴ * γ.1 * U.1
      rw [Matrix.fromBlocks_toBlocks]; ext a b; simp [rot]
    have hU1 : U.1 * U.1ᴴ = 1 := by
      rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.1 U.2
    calc γ.1 = (U.1 * U.1ᴴ) * γ.1 * (U.1 * star U.1) := by
          rw [hU1, Matrix.mem_unitaryGroup_iff.1 U.2, Matrix.one_mul, Matrix.mul_one]
      _ = U.1 * (U.1ᴴ * γ.1 * U.1) * star U.1 := by simp only [Matrix.mul_assoc]
      _ = U.1 * blockMatrix hdim (A γ) (blockOffDiag hdim U γ.1)
            (blockOffDiag hdim U γ.1)ᴴ (B γ) * star U.1 := by rw [hre]
  have hsq (γ : GrassmannProjector r Nb) :
      blockMatrix hdim (A γ * A γ + blockOffDiag hdim U γ.1 * (blockOffDiag hdim U γ.1)ᴴ)
          (A γ * blockOffDiag hdim U γ.1 + blockOffDiag hdim U γ.1 * B γ)
          ((blockOffDiag hdim U γ.1)ᴴ * A γ + B γ * (blockOffDiag hdim U γ.1)ᴴ)
          ((blockOffDiag hdim U γ.1)ᴴ * blockOffDiag hdim U γ.1 + B γ * B γ) =
        blockMatrix hdim (A γ) (blockOffDiag hdim U γ.1) (blockOffDiag hdim U γ.1)ᴴ (B γ) := by
    rw [← blockMatrix_mul]
    set M := blockMatrix hdim (A γ) (blockOffDiag hdim U γ.1) (blockOffDiag hdim U γ.1)ᴴ (B γ)
    have hU2 : star U.1 * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.1 U.2
    have hmul' : U.1 * (M * M) * star U.1 = U.1 * M * star U.1 := by
      calc U.1 * (M * M) * star U.1
          = (U.1 * M) * (star U.1 * U.1) * (M * star U.1) := by
              rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (U.1 * M * star U.1) * (U.1 * M * star U.1) := by simp only [Matrix.mul_assoc]
        _ = U.1 * M * star U.1 := by rw [← hblock γ]; exact γ.mul_self
    have hc := congrArg (fun N ↦ U.1ᴴ * N * U.1) hmul'
    rwa [star_mul_unitary_conj', star_mul_unitary_conj'] at hc
  have hquadA : ∀ γ : GrassmannProjector r Nb,
      ((2 : ℂ) • A γ - 1) * ((2 : ℂ) • A γ - 1) =
        1 - (4 : ℂ) • (blockOffDiag hdim U γ.1 * (blockOffDiag hdim U γ.1)ᴴ) := fun γ ↦ by
    have h11 : A γ * A γ + blockOffDiag hdim U γ.1 * (blockOffDiag hdim U γ.1)ᴴ = A γ := by
      simpa [blockMatrix_def] using congrArg (fun M ↦
        (Matrix.reindex (blockSumEquiv hdim).symm (blockSumEquiv hdim).symm M).toBlocks₁₁) (hsq γ)
    have hAA : A γ * A γ = A γ - blockOffDiag hdim U γ.1 * (blockOffDiag hdim U γ.1)ᴴ :=
      eq_sub_of_add_eq h11
    have hexp : ((2 : ℂ) • A γ - 1) * ((2 : ℂ) • A γ - 1) =
        (4 : ℂ) • (A γ * A γ) - (4 : ℂ) • A γ + 1 := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one]
      ext i j; simp; ring
    rw [hexp, hAA]; ext i j; simp; ring
  have hquadB : ∀ γ : GrassmannProjector r Nb,
      (1 - (2 : ℂ) • B γ) * (1 - (2 : ℂ) • B γ) =
        1 - (4 : ℂ) • ((blockOffDiag hdim U γ.1)ᴴ * blockOffDiag hdim U γ.1) := fun γ ↦ by
    have h22 : (blockOffDiag hdim U γ.1)ᴴ * blockOffDiag hdim U γ.1 + B γ * B γ = B γ := by
      simpa [blockMatrix_def] using congrArg (fun M ↦
        (Matrix.reindex (blockSumEquiv hdim).symm (blockSumEquiv hdim).symm M).toBlocks₂₂) (hsq γ)
    have hBB : B γ * B γ = B γ - (blockOffDiag hdim U γ.1)ᴴ * blockOffDiag hdim U γ.1 :=
      eq_sub_of_add_eq' h22
    have hexp : (1 - (2 : ℂ) • B γ) * (1 - (2 : ℂ) • B γ) =
        1 - (4 : ℂ) • B γ + (4 : ℂ) • (B γ * B γ) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one]
      ext i j; simp; ring
    rw [hexp, hBB]; ext i j; simp; ring
  have hsqrtA := TauCeti.eventually_sqrtNearOne_eq_of_tendsto hr_tend (.of_forall hquadA)
  have hsqrtB := TauCeti.eventually_sqrtNearOne_eq_of_tendsto hs_tend (.of_forall hquadB)
  filter_upwards [hsqrtA, hsqrtB] with γ hγA hγB
  have hchA : chartA (blockOffDiag hdim U γ.1) = A γ := by
    rw [chartA_def, hγA, add_sub_cancel, smul_smul]; norm_num
  have hchB : chartB (blockOffDiag hdim U γ.1) = B γ := by
    rw [chartB_def, hγB, sub_sub_cancel, smul_smul]; norm_num
  rw [grassmannChartMat_def, hchA, hchB]
  exact (hblock γ).symm

end ProjectorNeighborhood

end Papers.arxiv_2506_16420

/-! ### 4. Compactness of `GrassmannProjector` -/

namespace Papers.arxiv_2506_16420

open Matrix

section Compactness

private theorem isCompact_grassmannProjector_aux (r Nb : ℕ) :
    IsCompact { γ : Matrix (Fin Nb) (Fin Nb) ℂ |
      γ.IsHermitian ∧ γ * γ = γ ∧ γ.trace = (r : ℂ) } := by
  open scoped Matrix.Norms.Frobenius in
  let S : Set (Matrix (Fin Nb) (Fin Nb) ℂ) :=
    { γ | γ.IsHermitian ∧ γ * γ = γ ∧ γ.trace = (r : ℂ) }
  have hclosed : IsClosed S := by
    have h1 : IsClosed { γ : Matrix (Fin Nb) (Fin Nb) ℂ | γ.IsHermitian } :=
      isClosed_eq
        (continuous_matrix fun i j ↦ by simp only [Matrix.conjTranspose_apply]; fun_prop)
        continuous_id
    have h2 : IsClosed { γ : Matrix (Fin Nb) (Fin Nb) ℂ | γ * γ = γ } :=
      isClosed_eq (continuous_id.mul continuous_id) continuous_id
    have h3 : IsClosed { γ : Matrix (Fin Nb) (Fin Nb) ℂ | γ.trace = (r : ℂ) } :=
      isClosed_eq (by unfold Matrix.trace Matrix.diag; fun_prop) continuous_const
    exact h1.inter (h2.inter h3)
  have hsub : S ⊆ Metric.closedBall (0 : Matrix (Fin Nb) (Fin Nb) ℂ) (Real.sqrt r) := by
    intro γ ⟨hH, hidem, htr⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnormsq : ‖γ‖ ^ 2 = (r : ℝ) := by
      have hc : ((‖γ‖ ^ 2 : ℝ) : ℂ) = (γᴴ * γ).trace := by
        rw [← Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
          inner_self_eq_norm_sq_to_K (𝕜 := ℂ) γ]
        push_cast; rfl
      rw [hH, hidem, htr] at hc
      exact Complex.ofReal_injective hc
    rw [← Real.sqrt_sq (norm_nonneg γ), hnormsq]
  exact (isCompact_closedBall 0 (Real.sqrt r)).of_isClosed_subset hclosed hsub

/-- The set of rank-`r` Hermitian idempotent `Nb × Nb` complex matrices is compact. -/
theorem isCompact_grassmannProjector (r Nb : ℕ) :
    IsCompact { γ : Matrix (Fin Nb) (Fin Nb) ℂ |
      γ.IsHermitian ∧ γ * γ = γ ∧ γ.trace = (r : ℂ) } :=
  isCompact_grassmannProjector_aux r Nb

/-- `GrassmannProjector r Nb` is a compact topological space. -/
instance instCompactSpaceGrassmannProjector (r Nb : ℕ) :
    CompactSpace (GrassmannProjector r Nb) :=
  isCompact_iff_compactSpace.1 (isCompact_grassmannProjector r Nb)

end Compactness

end Papers.arxiv_2506_16420
