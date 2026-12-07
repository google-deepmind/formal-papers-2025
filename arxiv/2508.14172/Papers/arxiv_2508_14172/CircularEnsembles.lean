module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wouter Buijsman, "Average weighted ratio of
   consecutive level spacings for infinite-dimensional orthogonal random matrices",
   arXiv:2508.14172 (v2), https://arxiv.org/abs/2508.14172v2, DOI:
   https://doi.org/10.1103/ny3r-6cmg. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_14172.Defs
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Topology.Algebra.UnitaryGroup

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Topology.Bases
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.LinearAlgebra.Complex.Finrank
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Measure.Lebesgue.Matrix
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Pi
import TauCeti.Topology.Instances.Matrix

/-!
# Ginibre and Circular Random Matrix Ensembles (Section 5)

This module proves the algebraic and measure-theoretic properties of the Ginibre unitary
ensemble ($\mathrm{GinUE}_N$), the circular unitary ensemble ($\mathrm{CUE}_N$), and the
circular orthogonal ensemble ($\mathrm{COE}_N$) in Section 5 (Eqs. 24–26) of
`arXiv:2508.14172v2`.

## Main declarations

* `Papers.arxiv_2508_14172.cueFromSvd_mem_unitaryGroup`: closure of `Matrix.unitaryGroup` under
  $U = U_1 U_2^\dagger$ (Eq. 25).
* `Papers.arxiv_2508_14172.coeFromSymmetric_mem_unitaryGroup`: closure of `Matrix.unitaryGroup`
  under $S = U^T U$ (Eq. 26).
* `Papers.arxiv_2508_14172.coeFromSymmetric_transpose`: complex symmetry $(U^T U)^T = U^T U$.
* `Papers.arxiv_2508_14172.ginibreUnitaryMeasure_isProbability`: $\mathrm{GinUE}_N$ is a Borel
  probability measure on $N \times N$ complex matrices (Eq. 24).
* `Papers.arxiv_2508_14172.cueMeasure_isProbability`,
  `Papers.arxiv_2508_14172.cueMeasure_isMulLeftInvariant`,
  `Papers.arxiv_2508_14172.cueMeasure_isMulRightInvariant`: $\mathrm{CUE}_N$ is a bi-invariant
  Haar probability measure on $U(N)$.
* `Papers.arxiv_2508_14172.cueMeasure_prod_mul_inv_eq_cueMeasure`: invariance in distribution of
  $U_1 U_2^\dagger \stackrel{d}{=} \mathrm{CUE}_N$ for independent $U_1, U_2 \sim \mathrm{CUE}_N$
  (Eq. 25).
* `Papers.arxiv_2508_14172.coeMeasure_isProbability`,
  `Papers.arxiv_2508_14172.coeMeasure_ae_transpose_eq`,
  `Papers.arxiv_2508_14172.coeMeasure_congruence_invariant`: $\mathrm{COE}_N$ is a probability
  measure supported on complex symmetric unitary matrices $S^T = S$ and invariant under unitary
  congruence $S \mapsto V^T S V$ (Eq. 26).
* `Papers.arxiv_2508_14172.svdUnitaryFactor`,
  `Papers.arxiv_2508_14172.svdUnitaryFactor_eq_mul_star`,
  `Papers.arxiv_2508_14172.svdUnitaryFactor_left_mul`,
  `Papers.arxiv_2508_14172.measurable_svdUnitaryFactor`: canonical polar/SVD unitary factor
  $U = M (M^\dagger M)^{-1/2}$ agreeing with $U_1 U_2^\dagger$ for any SVD
  $M = U_1 \Sigma U_2^\dagger$ with strictly positive singular values, left $U(N)$-equivariant, and
  Borel measurable.
* `Papers.arxiv_2508_14172.ginibreUnitaryMeasure_map_left_mul`,
  `Papers.arxiv_2508_14172.ginibreUnitaryMeasure_ae_det_ne_zero`: left $U(N)$-invariance and
  almost-sure invertibility of $\mathrm{GinUE}_N$.
* `Papers.arxiv_2508_14172.ginibreUnitaryMeasure_map_svdUnitaryFactor_eq_cueMeasure`,
  `Papers.arxiv_2508_14172.ginibreUnitaryMeasure_map_coe_eq_coeMeasure`: end-to-end
  distributional theorems $U_1 U_2^\dagger \stackrel{d}{=} \mathrm{CUE}_N$ and
  $U^T U \stackrel{d}{=} \mathrm{COE}_N$ from $M \sim \mathrm{GinUE}_N$ (Eqs. 24–26).
-/

public section

namespace Papers.arxiv_2508_14172

open MeasureTheory Set
open scoped Matrix ComplexOrder

/-! ### Unitary and Complex Symmetric Algebraic Properties (Eqs. 25–26) -/

/-- If $U_1, U_2 \in U(n)$ are unitary matrices (such as the left and right singular vector
matrices in Eq. (25) of `arXiv:2508.14172v2`), then $U = U_1 U_2^\dagger \in U(n)$ is unitary. -/
theorem cueFromSvd_mem_unitaryGroup {n : Type*} [DecidableEq n] [Fintype n]
    {U₁ U₂ : Matrix n n ℂ}
    (hU₁ : U₁ ∈ Matrix.unitaryGroup n ℂ) (hU₂ : U₂ ∈ Matrix.unitaryGroup n ℂ) :
    U₁ * star U₂ ∈ Matrix.unitaryGroup n ℂ :=
  Submonoid.mul_mem _ hU₁ (Unitary.star_mem hU₂)

/-- If $U \in U(n)$ is unitary, then $U^T U \in U(n)$ is unitary (Eq. (26) of
`arXiv:2508.14172v2` for the circular orthogonal ensemble). -/
theorem coeFromSymmetric_mem_unitaryGroup {n : Type*} [DecidableEq n] [Fintype n]
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    U.transpose * U ∈ Matrix.unitaryGroup n ℂ := by
  have hU_mul : U * star U = 1 := Unitary.coe_mul_star_self ⟨U, hU⟩
  have hU_star : star U * U = 1 := Unitary.coe_star_mul_self ⟨U, hU⟩
  rw [Matrix.mem_unitaryGroup_iff]
  calc (U.transpose * U) * star (U.transpose * U)
      = U.transpose * (U * star U) * star U.transpose := by simp [star_mul, Matrix.mul_assoc]
    _ = U.transpose * star U.transpose := by rw [hU_mul, Matrix.mul_one]
    _ = (star U * U).transpose := by ext i j; simp [Matrix.mul_apply, mul_comm]
    _ = 1 := by rw [hU_star, Matrix.transpose_one]

/-- The circular orthogonal ensemble matrix $U^T U$ is complex symmetric: $(U^T U)^T = U^T U$. -/
theorem coeFromSymmetric_transpose {n : Type*} [Fintype n] (U : Matrix n n ℂ) :
    (U.transpose * U).transpose = U.transpose * U := by
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]

/-! ### Ginibre Unitary Ensemble Probability Measure (Eq. 24) -/

private noncomputable def ginibreMatOf (N : ℕ) (x : Fin N × Fin N × Bool → ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦ (⟨x (i, j, true), x (i, j, false)⟩ : ℂ)

private lemma continuous_ginibreMatOf (N : ℕ) : Continuous (ginibreMatOf N) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  have hmk : Continuous (fun p : ℝ × ℝ ↦ (⟨p.1, p.2⟩ : ℂ)) := by
    have heq : (fun p : ℝ × ℝ ↦ (⟨p.1, p.2⟩ : ℂ)) =
        fun p ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by ext p; apply Complex.ext <;> simp
    rw [heq]
    exact (Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  exact hmk.comp
    (Continuous.prodMk (continuous_apply (i, j, true)) (continuous_apply (i, j, false)))

/-- The Ginibre unitary ensemble ($\mathrm{GinUE}_N$, Eq. 24 of `arXiv:2508.14172v2`) is a Borel
probability measure on $N \times N$ complex matrices. -/
theorem ginibreUnitaryMeasure_isProbability (N : ℕ) :
    @IsProbabilityMeasure _ (borel _) (ginibreUnitaryMeasure N) := by
  let mG : MeasurableSpace (Matrix (Fin N) (Fin N) ℂ) := borel (Matrix (Fin N) (Fin N) ℂ)
  let μ₀ : Measure (Fin N × Fin N × Bool → ℝ) :=
    Measure.pi fun _ : Fin N × Fin N × Bool ↦ ProbabilityTheory.gaussianReal 0 1
  have hf_meas : @Measurable _ _ MeasurableSpace.pi mG (ginibreMatOf N) := by
    have hb : borel (Fin N × Fin N × Bool → ℝ) = MeasurableSpace.pi :=
      (@BorelSpace.measurable_eq (Fin N × Fin N × Bool → ℝ) _ MeasurableSpace.pi inferInstance).symm
    rw [← hb]; exact (continuous_ginibreMatOf N).borel_measurable
  rw [ginibreUnitaryMeasure_def]
  exact (@Measure.isProbabilityMeasure_map_iff _ _ MeasurableSpace.pi mG μ₀ (ginibreMatOf N)
    hf_meas.aemeasurable).mpr inferInstance

/-! ### Circular Unitary Ensemble ($\mathrm{CUE}_N$) Haar Measure Properties (Eq. 25) -/

/-- The circular unitary ensemble ($\mathrm{CUE}_N$) is a probability measure on $U(N)$. -/
theorem cueMeasure_isProbability (N : ℕ) :
    @IsProbabilityMeasure _ (borel _) (cueMeasure N) := by
  let _ : MeasurableSpace (Matrix.unitaryGroup (Fin N) ℂ) := borel _
  have _ : BorelSpace (Matrix.unitaryGroup (Fin N) ℂ) := ⟨rfl⟩
  rw [cueMeasure_def]; constructor
  rw [← TopologicalSpace.PositiveCompacts.coe_top, Measure.haarMeasure_self]

/-- The circular unitary ensemble ($\mathrm{CUE}_N$) is invariant under left multiplication by
elements of $U(N)$. -/
theorem cueMeasure_isMulLeftInvariant (N : ℕ) :
    @Measure.IsMulLeftInvariant _ (borel _) _ (cueMeasure N) := by
  let _ : MeasurableSpace (Matrix.unitaryGroup (Fin N) ℂ) := borel _
  have _ : BorelSpace (Matrix.unitaryGroup (Fin N) ℂ) := ⟨rfl⟩
  rw [cueMeasure_def]
  have _ : (Measure.haarMeasure
      (⊤ : TopologicalSpace.PositiveCompacts (Matrix.unitaryGroup (Fin N) ℂ))).IsHaarMeasure :=
    Measure.isHaarMeasure_haarMeasure ⊤
  infer_instance

/-- The circular unitary ensemble ($\mathrm{CUE}_N$) is invariant under right multiplication by
elements of $U(N)$. -/
theorem cueMeasure_isMulRightInvariant (N : ℕ) :
    @Measure.IsMulRightInvariant _ (borel _) _ (cueMeasure N) := by
  let _ : MeasurableSpace (Matrix.unitaryGroup (Fin N) ℂ) := borel _
  have _ : BorelSpace (Matrix.unitaryGroup (Fin N) ℂ) := ⟨rfl⟩
  have _ := cueMeasure_isProbability N
  have _ : (cueMeasure N).IsHaarMeasure := by
    rw [cueMeasure_def]; exact Measure.isHaarMeasure_haarMeasure ⊤
  exact Measure.isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure (cueMeasure N)

/-- Eq. (25) of `arXiv:2508.14172v2`: if $U_1, U_2$ are independently distributed according to
$\mathrm{CUE}_N$, then $U_1 U_2^\dagger$ is distributed according to $\mathrm{CUE}_N$. -/
theorem cueMeasure_prod_mul_inv_eq_cueMeasure (N : ℕ) :
    @Measure.map _ _
      (@Prod.instMeasurableSpace _ _ (borel _) (borel _)) (borel _)
      (fun p : Matrix.unitaryGroup (Fin N) ℂ × Matrix.unitaryGroup (Fin N) ℂ ↦
        p.1 * p.2⁻¹)
      (@Measure.prod _ _ (borel _) (borel _) (cueMeasure N) (cueMeasure N)) =
      cueMeasure N := by
  let _ : MeasurableSpace (Matrix.unitaryGroup (Fin N) ℂ) := borel _
  have _ : BorelSpace (Matrix.unitaryGroup (Fin N) ℂ) := ⟨rfl⟩
  have h2U : SecondCountableTopology (Matrix.unitaryGroup (Fin N) ℂ) :=
    Topology.IsInducing.secondCountableTopology (hf := Topology.IsInducing.subtypeVal)
  have _ : BorelSpace (Matrix.unitaryGroup (Fin N) ℂ × Matrix.unitaryGroup (Fin N) ℂ) :=
    @Prod.borelSpace _ _ _ _ ⟨rfl⟩ _ _ ⟨rfl⟩ ⟨Or.inl h2U⟩
  have _ := cueMeasure_isProbability N
  have _ := cueMeasure_isMulLeftInvariant N
  have _ : (cueMeasure N).IsHaarMeasure := by
    rw [cueMeasure_def]; exact Measure.isHaarMeasure_haarMeasure ⊤
  let φ : Matrix.unitaryGroup (Fin N) ℂ × Matrix.unitaryGroup (Fin N) ℂ →
      Matrix.unitaryGroup (Fin N) ℂ := fun p ↦ p.1 * p.2⁻¹
  have hφ_meas : Measurable φ := (continuous_fst.mul continuous_snd.inv).measurable
  let ν : Measure (Matrix.unitaryGroup (Fin N) ℂ) :=
    ((cueMeasure N).prod (cueMeasure N)).map φ
  have hν_left : ν.IsMulLeftInvariant := by
    refine ⟨fun g ↦ ?_⟩
    have hg_meas : Measurable (fun x : Matrix.unitaryGroup (Fin N) ℂ ↦ g * x) :=
      (continuous_const.mul continuous_id).measurable
    have hcomp : (fun x ↦ g * x) ∘ φ = φ ∘ Prod.map (fun x ↦ g * x) id := by
      ext p; simp [φ, mul_assoc]
    dsimp only [ν]
    rw [Measure.map_map hg_meas hφ_meas, hcomp,
      ← Measure.map_map hφ_meas (hg_meas.prodMap measurable_id),
      (Measure.map_prod_map (cueMeasure N) (cueMeasure N) hg_meas measurable_id).symm,
      map_mul_left_eq_self (cueMeasure N) g, Measure.map_id]
  have hν_univ : ν univ = cueMeasure N univ := by
    dsimp only [ν]
    rw [Measure.map_apply hφ_meas MeasurableSet.univ, preimage_univ, measure_univ, measure_univ]
  exact Measure.isMulLeftInvariant_eq_of_measure_univ_eq ν (cueMeasure N) hν_univ

/-! ### Circular Orthogonal Ensemble ($\mathrm{COE}_N$) Properties (Eq. 26) -/

private lemma continuous_unitaryGroup_transpose (N : ℕ) :
    Continuous (Matrix.UnitaryGroup.transpose :
      Matrix.unitaryGroup (Fin N) ℂ → Matrix.unitaryGroup (Fin N) ℂ) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  exact (continuous_apply i).comp ((continuous_apply j).comp continuous_subtype_val)

/-- The circular orthogonal ensemble ($\mathrm{COE}_N$) is a probability measure on $U(N)$. -/
theorem coeMeasure_isProbability (N : ℕ) :
    @IsProbabilityMeasure _ (borel _) (coeMeasure N) := by
  let _ : MeasurableSpace (Matrix.unitaryGroup (Fin N) ℂ) := borel _
  have _ : BorelSpace (Matrix.unitaryGroup (Fin N) ℂ) := ⟨rfl⟩
  have _ := cueMeasure_isProbability N
  have hf_cont : Continuous
      (fun U : Matrix.unitaryGroup (Fin N) ℂ ↦ Matrix.UnitaryGroup.transpose U * U) :=
    (continuous_unitaryGroup_transpose N).mul continuous_id
  rw [coeMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff hf_cont.measurable.aemeasurable).mpr
    (cueMeasure_isProbability N)

/-- Almost every matrix $S$ sampled from $\mathrm{COE}_N$ is complex symmetric: $S^T = S$. -/
theorem coeMeasure_ae_transpose_eq (N : ℕ) :
    Filter.Eventually (fun S : Matrix.unitaryGroup (Fin N) ℂ ↦ S.1.transpose = S.1)
      (MeasureTheory.ae
        (coeMeasure N : @Measure (Matrix.unitaryGroup (Fin N) ℂ) (borel _))) := by
  let _ : MeasurableSpace (Matrix.unitaryGroup (Fin N) ℂ) := borel _
  have _ : BorelSpace (Matrix.unitaryGroup (Fin N) ℂ) := ⟨rfl⟩
  have hf_cont : Continuous
      (fun U : Matrix.unitaryGroup (Fin N) ℂ ↦ Matrix.UnitaryGroup.transpose U * U) :=
    (continuous_unitaryGroup_transpose N).mul continuous_id
  have htr_cont : Continuous (fun S : Matrix.unitaryGroup (Fin N) ℂ ↦ S.1.transpose) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      (continuous_apply i).comp ((continuous_apply j).comp continuous_subtype_val)
  rw [coeMeasure_def, ae_map_iff hf_cont.measurable.aemeasurable]
  · exact Filter.Eventually.of_forall fun U ↦ coeFromSymmetric_transpose U.1
  · exact (isClosed_eq htr_cont continuous_subtype_val).measurableSet

/-- Eq. (26) of `arXiv:2508.14172v2`: the $\mathrm{COE}_N$ distribution is invariant under
unitary congruence $S \mapsto V^T S V$ for every $V \in U(N)$. -/
theorem coeMeasure_congruence_invariant (N : ℕ) (V : Matrix.unitaryGroup (Fin N) ℂ) :
    @Measure.map _ _ (borel _) (borel _)
      (fun S ↦ Matrix.UnitaryGroup.transpose V * S * V) (coeMeasure N) = coeMeasure N := by
  let _ : MeasurableSpace (Matrix.unitaryGroup (Fin N) ℂ) := borel _
  have _ : BorelSpace (Matrix.unitaryGroup (Fin N) ℂ) := ⟨rfl⟩
  have _ := cueMeasure_isMulRightInvariant N
  let f : Matrix.unitaryGroup (Fin N) ℂ → Matrix.unitaryGroup (Fin N) ℂ :=
    fun U ↦ Matrix.UnitaryGroup.transpose U * U
  let cV : Matrix.unitaryGroup (Fin N) ℂ → Matrix.unitaryGroup (Fin N) ℂ :=
    fun S ↦ Matrix.UnitaryGroup.transpose V * S * V
  have hf_cont : Continuous f := (continuous_unitaryGroup_transpose N).mul continuous_id
  have hcV_cont : Continuous cV := (continuous_const.mul continuous_id).mul continuous_const
  have hrV_cont : Continuous (fun U : Matrix.unitaryGroup (Fin N) ℂ ↦ U * V) :=
    continuous_id.mul continuous_const
  have hcomp : cV ∘ f = f ∘ (fun U ↦ U * V) := by
    ext U i j; simp [cV, f, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [coeMeasure_def, Measure.map_map hcV_cont.measurable hf_cont.measurable, hcomp,
    ← Measure.map_map hf_cont.measurable hrV_cont.measurable,
    map_mul_right_eq_self (cueMeasure N) V]

/-! ### SVD / Polar Unitary Factor of a Ginibre Matrix (Eqs. 24–26) -/

private lemma conjTranspose_mul_self_posDef {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ}
    (hM : M.det ≠ 0) : (Mᴴ * M).PosDef := by
  refine (Matrix.posSemidef_conjTranspose_mul_self M).posDef_iff_det_ne_zero.mpr ?_
  rw [Matrix.det_mul, Matrix.det_conjTranspose]
  exact mul_ne_zero (star_ne_zero.mpr hM) hM

private lemma gram_spectrum_pos {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ} (hM : M.det ≠ 0) :
    ∀ x ∈ spectrum ℝ (Mᴴ * M), 0 < x := by
  have hA := Matrix.isHermitian_conjTranspose_mul_self M
  have hpos := conjTranspose_mul_self_posDef hM
  intro x hx
  rw [hA.spectrum_real_eq_range_eigenvalues] at hx
  rcases hx with ⟨i, rfl⟩
  exact hpos.eigenvalues_pos i

private lemma cfc_sqrt_mul_invSqrt {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ} (hM : M.det ≠ 0) :
    cfc Real.sqrt (Mᴴ * M) * cfc (fun x : ℝ ↦ (Real.sqrt x)⁻¹) (Mᴴ * M) = 1 := by
  have hA := Matrix.isHermitian_conjTranspose_mul_self M
  have hspec := gram_spectrum_pos hM
  have hsqrt_cont : ContinuousOn Real.sqrt (spectrum ℝ (Mᴴ * M)) :=
    Real.continuous_sqrt.continuousOn
  have hinv_cont : ContinuousOn (fun x : ℝ ↦ (Real.sqrt x)⁻¹) (spectrum ℝ (Mᴴ * M)) :=
    hsqrt_cont.inv₀ fun x hx ↦ ne_of_gt (Real.sqrt_pos.mpr (hspec x hx))
  rw [← cfc_mul Real.sqrt (fun x : ℝ ↦ (Real.sqrt x)⁻¹) (Mᴴ * M) hsqrt_cont hinv_cont]
  have hcongr : (spectrum ℝ (Mᴴ * M)).EqOn
      (fun x : ℝ ↦ Real.sqrt x * (Real.sqrt x)⁻¹) (fun _ : ℝ ↦ 1) :=
    fun x hx ↦ mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (hspec x hx)))
  rw [cfc_congr hcongr, cfc_const_one ℝ (Mᴴ * M) hA.isSelfAdjoint]

private lemma svdUnitaryFactor_mem_unitaryGroup {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ}
    (hM : M.det ≠ 0) :
    M * cfc (fun x : ℝ ↦ (Real.sqrt x)⁻¹) (Mᴴ * M) ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  have hA := Matrix.isHermitian_conjTranspose_mul_self M
  have hspec := gram_spectrum_pos hM
  have hf_cont : ContinuousOn (fun x : ℝ ↦ (Real.sqrt x)⁻¹) (spectrum ℝ (Mᴴ * M)) :=
    Real.continuous_sqrt.continuousOn.inv₀ fun x hx ↦ ne_of_gt (Real.sqrt_pos.mpr (hspec x hx))
  have hid_cont : ContinuousOn (fun x : ℝ ↦ x) (spectrum ℝ (Mᴴ * M)) := continuousOn_id
  let P_inv := cfc (fun x : ℝ ↦ (Real.sqrt x)⁻¹) (Mᴴ * M)
  have hP : P_invᴴ = P_inv :=
    (IsSelfAdjoint.cfc (f := fun x : ℝ ↦ (Real.sqrt x)⁻¹) (a := Mᴴ * M)).isHermitian.eq
  have hsq : P_inv * (Mᴴ * M) * P_inv = 1 := by
    rw [show P_inv * (Mᴴ * M) = cfc (fun x : ℝ ↦ (Real.sqrt x)⁻¹ * x) (Mᴴ * M) from
      hA.cfc_mul (fun x : ℝ ↦ (Real.sqrt x)⁻¹)]
    rw [← cfc_mul (fun x : ℝ ↦ (Real.sqrt x)⁻¹ * x) (fun x : ℝ ↦ (Real.sqrt x)⁻¹) (Mᴴ * M)
      (hf_cont.mul hid_cont) hf_cont]
    have hcongr : (spectrum ℝ (Mᴴ * M)).EqOn
        (fun x : ℝ ↦ ((Real.sqrt x)⁻¹ * x) * (Real.sqrt x)⁻¹) (fun _ : ℝ ↦ 1) := by
      intro x hx
      have hxpos : 0 < x := hspec x hx
      calc ((Real.sqrt x)⁻¹ * x) * (Real.sqrt x)⁻¹
          = (Real.sqrt x * Real.sqrt x)⁻¹ * x := by ring
        _ = x⁻¹ * x := by rw [Real.mul_self_sqrt hxpos.le]
        _ = 1 := inv_mul_cancel₀ hxpos.ne'
    rw [cfc_congr hcongr, cfc_const_one ℝ (Mᴴ * M) hA.isSelfAdjoint]
  rw [Matrix.mem_unitaryGroup_iff']
  calc star (M * P_inv) * (M * P_inv)
      = (P_invᴴ * Mᴴ) * (M * P_inv) := by
        rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul]
    _ = P_inv * (Mᴴ * M) * P_inv := by rw [hP]; simp only [Matrix.mul_assoc]
    _ = 1 := hsq

/-- Canonical SVD / polar unitary factor $U = M (M^\dagger M)^{-1/2} \in U(N)$ for an invertible
matrix $M \in \mathbb{C}^{N \times N}$ (returning $1 \in U(N)$ when $\det M = 0$). Whenever
$M = U_1 \Sigma U_2^\dagger$ is a singular value decomposition with strictly positive singular
values, `svdUnitaryFactor N M` equals $U_1 U_2^\dagger$ (Eqs. 24–25 of `arXiv:2508.14172v2`). -/
noncomputable def svdUnitaryFactor (N : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) :
    Matrix.unitaryGroup (Fin N) ℂ :=
  dite (M.det ≠ 0)
    (fun hM ↦ ⟨M * cfc (fun x : ℝ ↦ (Real.sqrt x)⁻¹) (Mᴴ * M),
      svdUnitaryFactor_mem_unitaryGroup hM⟩)
    (fun _ ↦ 1)

theorem svdUnitaryFactor_def (N : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) :
    (svdUnitaryFactor N M : Matrix (Fin N) (Fin N) ℂ) =
      if M.det ≠ 0 then M * cfc (fun x : ℝ ↦ (Real.sqrt x)⁻¹) (Mᴴ * M) else 1 := by
  by_cases hM : M.det ≠ 0
  · simp [svdUnitaryFactor, hM]
  · simp [svdUnitaryFactor, hM]

private lemma cfc_conjStarAlgAut {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f ((U : Matrix (Fin N) (Fin N) ℂ) * A * star (U : Matrix (Fin N) (Fin N) ℂ)) =
      (U : Matrix (Fin N) (Fin N) ℂ) * cfc f A * star (U : Matrix (Fin N) (Fin N) ℂ) := by
  let φ := Unitary.conjStarAlgAut ℝ (Matrix (Fin N) (Fin N) ℂ) U
  have hcont : ContinuousOn f (spectrum ℝ A) := A.finite_real_spectrum.continuousOn f
  have hφ_cont : Continuous φ := by
    change Continuous fun x : Matrix (Fin N) (Fin N) ℂ ↦
      (U : Matrix (Fin N) (Fin N) ℂ) * x * star (U : Matrix (Fin N) (Fin N) ℂ)
    exact (continuous_const.mul continuous_id).mul continuous_const
  have hφA : IsSelfAdjoint (φ A) := by
    change IsSelfAdjoint ((U : Matrix (Fin N) (Fin N) ℂ) * A * star (U : Matrix (Fin N) (Fin N) ℂ))
    rw [isSelfAdjoint_iff, star_mul, star_mul, star_star, hA.isSelfAdjoint.star_eq, mul_assoc]
  have hmap := StarAlgHomClass.map_cfc φ f A hcont hφ_cont hA.isSelfAdjoint hφA
  simpa only [φ, Unitary.conjStarAlgAut_apply] using hmap.symm

private lemma cfc_diagonal_ofReal_local {N : ℕ} (d : Fin N → ℝ) (f : ℝ → ℝ) :
    cfc f (Matrix.diagonal (fun i ↦ (d i : ℂ))) =
      Matrix.diagonal (fun i ↦ (f (d i) : ℂ)) := by
  have hD : (Matrix.diagonal (fun i ↦ (d i : ℂ))).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
    ext i j; by_cases hij : i = j <;> simp [hij]
  refine Matrix.toEuclideanLin.injective
    ((EuclideanSpace.basisFun (Fin N) ℂ).toBasis.ext fun i ↦ ?_)
  have heig : Matrix.toEuclideanLin (Matrix.diagonal (fun i ↦ (d i : ℂ)))
      (EuclideanSpace.basisFun (Fin N) ℂ i) =
      (d i : ℂ) • EuclideanSpace.basisFun (Fin N) ℂ i := by
    ext j
    simp only [Matrix.toLpLin_apply, Matrix.mulVec_diagonal, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.basisFun_apply, PiLp.ofLp_single, Pi.single_apply, mul_ite, mul_one, mul_zero]
    by_cases hji : j = i <;> simp [hji]
  have hcfc := hD.toEuclideanLin_cfc_apply_of_apply_eq_smul f heig
  simp only [OrthonormalBasis.coe_toBasis] at hcfc ⊢
  rw [hcfc]; ext j
  simp only [Matrix.toLpLin_apply, Matrix.mulVec_diagonal, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.basisFun_apply, PiLp.ofLp_single, Pi.single_apply, mul_ite, mul_one, mul_zero]
  by_cases hji : j = i <;> simp [hji]

/-- Eqs. (24)–(25) of `arXiv:2508.14172v2`: for any singular value decomposition
$M = U_1 \Sigma U_2^\dagger$ with $U_1, U_2 \in U(N)$ and strictly positive singular values
$\sigma_i > 0$, the canonical unitary factor `svdUnitaryFactor N M` equals $U_1 U_2^\dagger$. -/
theorem svdUnitaryFactor_eq_mul_star {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ}
    {U₁ U₂ : Matrix.unitaryGroup (Fin N) ℂ} {σ : Fin N → ℝ}
    (hσ : ∀ i, 0 < σ i)
    (hM : M = (U₁ : Matrix (Fin N) (Fin N) ℂ) *
      Matrix.diagonal (fun i ↦ (σ i : ℂ)) * star (U₂ : Matrix (Fin N) (Fin N) ℂ)) :
    svdUnitaryFactor N M = U₁ * U₂⁻¹ := by
  have hD_det : (Matrix.diagonal (fun i ↦ (σ i : ℂ))).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Complex.ofReal_ne_zero.mpr (hσ i).ne'
  have hU₂_det : (star (U₂ : Matrix (Fin N) (Fin N) ℂ)).det ≠ 0 := by
    rw [← Matrix.UnitaryGroup.inv_val U₂]; exact (Matrix.UnitaryGroup.det_isUnit U₂⁻¹).ne_zero
  have hdet : M.det ≠ 0 := by
    rw [hM, Matrix.det_mul, Matrix.det_mul]
    exact mul_ne_zero (mul_ne_zero (Matrix.UnitaryGroup.det_isUnit U₁).ne_zero hD_det) hU₂_det
  have hD_herm : (Matrix.diagonal (fun i ↦ ((σ i ^ 2 : ℝ) : ℂ))).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hMtM : Mᴴ * M = (U₂ : Matrix (Fin N) (Fin N) ℂ) *
      Matrix.diagonal (fun i ↦ ((σ i ^ 2 : ℝ) : ℂ)) *
      star (U₂ : Matrix (Fin N) (Fin N) ℂ) := by
    have hD_star : star (Matrix.diagonal (fun i ↦ (σ i : ℂ))) =
        Matrix.diagonal (fun i ↦ (σ i : ℂ)) := by
      rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
      ext i j; by_cases hij : i = j <;> simp [hij]
    have hD_sq : Matrix.diagonal (fun i ↦ (σ i : ℂ)) * Matrix.diagonal (fun i ↦ (σ i : ℂ)) =
        Matrix.diagonal (fun i ↦ ((σ i ^ 2 : ℝ) : ℂ)) := by
      rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; push_cast; ring
    rw [hM, ← Matrix.star_eq_conjTranspose, star_mul, star_mul, star_star, hD_star]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star (U₁ : Matrix (Fin N) (Fin N) ℂ)) (U₁ : Matrix (Fin N) (Fin N) ℂ),
      Unitary.coe_star_mul_self U₁, Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal _), hD_sq]
  have hPinv : cfc (fun x : ℝ ↦ (Real.sqrt x)⁻¹) (Mᴴ * M) =
      (U₂ : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal (fun i ↦ ((σ i)⁻¹ : ℂ)) *
        star (U₂ : Matrix (Fin N) (Fin N) ℂ) := by
    rw [hMtM, cfc_conjStarAlgAut U₂ hD_herm (fun x : ℝ ↦ (Real.sqrt x)⁻¹),
      cfc_diagonal_ofReal_local]
    congr 1; congr 1; congr 1; ext i; rw [Real.sqrt_sq (hσ i).le]; push_cast; rfl
  have hD_cancel : Matrix.diagonal (fun i ↦ (σ i : ℂ)) *
      Matrix.diagonal (fun i ↦ ((σ i)⁻¹ : ℂ)) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; ext i j
    by_cases hij : i = j
    · subst hij; simp [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hσ i).ne')]
    · simp [hij]
  apply Matrix.UnitaryGroup.ext
  intro i j
  have hval : (svdUnitaryFactor N M : Matrix (Fin N) (Fin N) ℂ) =
      ((U₁ * U₂⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) := by
    rw [svdUnitaryFactor_def, ite_eq_left_iff.mpr fun h ↦ absurd hdet h, hPinv, hM,
      Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.inv_val]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star (U₂ : Matrix (Fin N) (Fin N) ℂ)) (U₂ : Matrix (Fin N) (Fin N) ℂ),
      Unitary.coe_star_mul_self U₂, Matrix.one_mul,
      ← Matrix.mul_assoc (Matrix.diagonal _) (Matrix.diagonal _), hD_cancel, Matrix.one_mul]
  exact congrArg (fun A : Matrix (Fin N) (Fin N) ℂ ↦ A i j) hval

/-- Left $U(N)$-equivariance of the SVD unitary factor on invertible matrices:
for any $V \in U(N)$ and $M \in \mathbb{C}^{N \times N}$ with $\det M \ne 0$,
`svdUnitaryFactor N (V * M) = V * svdUnitaryFactor N M`. -/
theorem svdUnitaryFactor_left_mul (N : ℕ) (V : Matrix.unitaryGroup (Fin N) ℂ)
    {M : Matrix (Fin N) (Fin N) ℂ} (hM : M.det ≠ 0) :
    svdUnitaryFactor N ((V : Matrix (Fin N) (Fin N) ℂ) * M) = V * svdUnitaryFactor N M := by
  have hVM : ((V : Matrix (Fin N) (Fin N) ℂ) * M).det ≠ 0 := by
    rw [Matrix.det_mul]; exact mul_ne_zero (Matrix.UnitaryGroup.det_isUnit V).ne_zero hM
  have hgram : ((V : Matrix (Fin N) (Fin N) ℂ) * M)ᴴ *
      ((V : Matrix (Fin N) (Fin N) ℂ) * M) = Mᴴ * M := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (V : Matrix (Fin N) (Fin N) ℂ)ᴴ,
      ← Matrix.star_eq_conjTranspose (V : Matrix (Fin N) (Fin N) ℂ),
      Unitary.coe_star_mul_self V, Matrix.one_mul]
  apply Matrix.UnitaryGroup.ext
  intro i j
  have hval : (svdUnitaryFactor N ((V : Matrix (Fin N) (Fin N) ℂ) * M) :
        Matrix (Fin N) (Fin N) ℂ) =
      ((V * svdUnitaryFactor N M : Matrix.unitaryGroup (Fin N) ℂ) :
        Matrix (Fin N) (Fin N) ℂ) := by
    rw [svdUnitaryFactor_def, ite_eq_left_iff.mpr fun h ↦ absurd hVM h,
      Matrix.UnitaryGroup.mul_val, svdUnitaryFactor_def, ite_eq_left_iff.mpr fun h ↦ absurd hM h,
      hgram, Matrix.mul_assoc]
  exact congrArg (fun A : Matrix (Fin N) (Fin N) ℂ ↦ A i j) hval

private lemma continuousOn_svdUnitaryFactor (N : ℕ) :
    ContinuousOn (svdUnitaryFactor N) {M : Matrix (Fin N) (Fin N) ℂ | M.det ≠ 0} := by
  have hgram_cont : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ ↦ Mᴴ * M) :=
    continuous_id.matrix_conjTranspose.matrix_mul continuous_id
  have hsqrt_cont : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ ↦ cfc Real.sqrt (Mᴴ * M)) :=
    (TauCeti.continuousOn_matrix_cfc Real.continuous_sqrt).comp_continuous hgram_cont
      fun M ↦ Matrix.isHermitian_conjTranspose_mul_self M
  have hmat_cont : ContinuousOn
      (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M * (cfc Real.sqrt (Mᴴ * M))⁻¹)
      {M : Matrix (Fin N) (Fin N) ℂ | M.det ≠ 0} := by
    intro M₀ hM₀
    have hdet0 : (cfc Real.sqrt (M₀ᴴ * M₀)).det ≠ 0 := by
      intro hzero
      have h1 := congrArg Matrix.det (cfc_sqrt_mul_invSqrt hM₀)
      rw [Matrix.det_mul, hzero, zero_mul, Matrix.det_one] at h1; exact zero_ne_one h1
    exact (continuous_id.continuousAt.mul
      (hsqrt_cont.continuousAt.matrix_inv hdet0)).continuousWithinAt
  have hsub_cont : ContinuousOn
      (fun M : Matrix (Fin N) (Fin N) ℂ ↦ (svdUnitaryFactor N M : Matrix (Fin N) (Fin N) ℂ))
      {M : Matrix (Fin N) (Fin N) ℂ | M.det ≠ 0} := by
    refine hmat_cont.congr fun M hM ↦ ?_
    have hmem : M.det ≠ 0 := hM
    rw [svdUnitaryFactor_def, ite_eq_left_iff.mpr fun h ↦ absurd hmem h,
      (Matrix.inv_eq_right_inv (cfc_sqrt_mul_invSqrt hmem)).symm]
  exact fun M₀ hM₀ ↦ Topology.IsInducing.subtypeVal.continuousWithinAt_iff.mpr (hsub_cont M₀ hM₀)

/-- The canonical SVD unitary factor `svdUnitaryFactor N` is Borel measurable from
$\mathbb{C}^{N \times N}$ to $U(N)$. -/
theorem measurable_svdUnitaryFactor (N : ℕ) :
    @Measurable _ _ (borel (Matrix (Fin N) (Fin N) ℂ))
      (borel (Matrix.unitaryGroup (Fin N) ℂ)) (svdUnitaryFactor N) := by
  let _ : MeasurableSpace (Matrix (Fin N) (Fin N) ℂ) := borel _
  have _ : BorelSpace (Matrix (Fin N) (Fin N) ℂ) := ⟨rfl⟩
  let _ : MeasurableSpace (Matrix.unitaryGroup (Fin N) ℂ) := borel _
  have _ : BorelSpace (Matrix.unitaryGroup (Fin N) ℂ) := ⟨rfl⟩
  classical
  let s : Set (Matrix (Fin N) (Fin N) ℂ) := {M | M.det ≠ 0}
  have hs_open : IsOpen s := (isClosed_singleton.isOpen_compl).preimage continuous_id.matrix_det
  have hpiece : svdUnitaryFactor N = s.piecewise (svdUnitaryFactor N) (fun _ ↦ 1) := by
    ext M i j; by_cases hM : M ∈ s
    · simp [Set.piecewise_eq_of_mem _ _ _ hM]
    · have hnot : ¬ M.det ≠ 0 := hM
      have hval : (svdUnitaryFactor N M : Matrix (Fin N) (Fin N) ℂ) = 1 := by
        rw [svdUnitaryFactor_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
      rw [Set.piecewise_eq_of_notMem _ _ _ hM]
      exact congrArg (fun A : Matrix (Fin N) (Fin N) ℂ ↦ A i j) hval
  rw [hpiece]
  exact (continuousOn_svdUnitaryFactor N).measurable_piecewise continuousOn_const
    hs_open.measurableSet

/-! ### Left Unitary Invariance and A.S. Invertibility of $\mathrm{GinUE}_N$ (Eq. 24) -/

private noncomputable def ginibreCoordsOf (N : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) :
    Fin N × Fin N × Bool → ℝ :=
  fun p ↦ if p.2.2 then (M p.1 p.2.1).re else (M p.1 p.2.1).im

private lemma ginibreMatOf_ginibreCoordsOf (N : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) :
    ginibreMatOf N (ginibreCoordsOf N M) = M := by
  ext i j; apply Complex.ext <;> simp [ginibreMatOf, ginibreCoordsOf]

private lemma ginibreCoordsOf_ginibreMatOf (N : ℕ) (x : Fin N × Fin N × Bool → ℝ) :
    ginibreCoordsOf N (ginibreMatOf N x) = x := by
  ext ⟨i, j, b⟩; cases b <;> simp [ginibreMatOf, ginibreCoordsOf]

private lemma ginibreCoordsOf_left_mul_sum_sq (N : ℕ) (V : Matrix.unitaryGroup (Fin N) ℂ)
    (x : Fin N × Fin N × Bool → ℝ) :
    ∑ p : Fin N × Fin N × Bool,
        (ginibreCoordsOf N ((V : Matrix (Fin N) (Fin N) ℂ) * ginibreMatOf N x) p) ^ 2 =
      ∑ p : Fin N × Fin N × Bool, (x p) ^ 2 := by
  have hsum_eq : ∀ M : Matrix (Fin N) (Fin N) ℂ,
      ∑ p : Fin N × Fin N × Bool, (ginibreCoordsOf N M p) ^ 2 = (Mᴴ * M).trace.re := by
    intro M
    have h1 : ∑ p : Fin N × Fin N × Bool, (ginibreCoordsOf N M p) ^ 2 =
        ∑ i : Fin N, ∑ j : Fin N, ((M i j).re ^ 2 + (M i j).im ^ 2) := by
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Fintype.sum_bool]; simp [ginibreCoordsOf]
    have h2 : (Mᴴ * M).trace.re =
        ∑ i : Fin N, ∑ j : Fin N, ((M i j).re ^ 2 + (M i j).im ^ 2) := by
      dsimp only [Matrix.trace, Matrix.diag]
      simp only [Complex.re_sum, Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def,
        Complex.conj_re, Complex.conj_im, Complex.mul_re, neg_mul, sub_neg_eq_add]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1, h2]
  rw [hsum_eq]
  have hgram : ((V : Matrix (Fin N) (Fin N) ℂ) * ginibreMatOf N x)ᴴ *
      ((V : Matrix (Fin N) (Fin N) ℂ) * ginibreMatOf N x) =
      (ginibreMatOf N x)ᴴ * ginibreMatOf N x := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (V : Matrix (Fin N) (Fin N) ℂ)ᴴ,
      ← Matrix.star_eq_conjTranspose (V : Matrix (Fin N) (Fin N) ℂ),
      Unitary.coe_star_mul_self V, Matrix.one_mul]
  rw [hgram, ← hsum_eq, ginibreCoordsOf_ginibreMatOf]

private noncomputable def ginibreLeftMulRealLin (N : ℕ) (V : Matrix.unitaryGroup (Fin N) ℂ) :
    (Fin N × Fin N × Bool → ℝ) →ₗ[ℝ] (Fin N × Fin N × Bool → ℝ) where
  toFun x := ginibreCoordsOf N ((V : Matrix (Fin N) (Fin N) ℂ) * ginibreMatOf N x)
  map_add' x y := by
    ext ⟨i, j, b⟩
    have hmat : ginibreMatOf N (x + y) = ginibreMatOf N x + ginibreMatOf N y := by
      ext r c; apply Complex.ext <;> simp [ginibreMatOf]
    rw [hmat, Matrix.mul_add]; cases b <;> simp [ginibreCoordsOf]
  map_smul' c x := by
    ext ⟨i, j, b⟩
    have hmat : ginibreMatOf N (c • x) = (c : ℂ) • ginibreMatOf N x := by
      ext r c'; apply Complex.ext <;> simp [ginibreMatOf]
    rw [hmat, Matrix.mul_smul]; cases b <;> simp [ginibreCoordsOf]

private noncomputable def ginibreLeftMulIso (N : ℕ) (V : Matrix.unitaryGroup (Fin N) ℂ) :
    EuclideanSpace ℝ (Fin N × Fin N × Bool) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin N × Fin N × Bool) := by
  let Q := ginibreLeftMulRealLin N V; let Qinv := ginibreLeftMulRealLin N V⁻¹
  have hleft : ∀ x, Qinv (Q x) = x := fun x ↦ by
    dsimp only [Q, Qinv, ginibreLeftMulRealLin]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.UnitaryGroup.inv_val]
    rw [ginibreMatOf_ginibreCoordsOf, ← Matrix.mul_assoc, Unitary.coe_star_mul_self V,
      Matrix.one_mul, ginibreCoordsOf_ginibreMatOf]
  have hright : ∀ x, Q (Qinv x) = x := fun x ↦ by
    dsimp only [Q, Qinv, ginibreLeftMulRealLin]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.UnitaryGroup.inv_val, ← Unitary.coe_star]
    rw [ginibreMatOf_ginibreCoordsOf, ← Matrix.mul_assoc, Unitary.coe_mul_star_self V,
      Matrix.one_mul, ginibreCoordsOf_ginibreMatOf]
  let eL : EuclideanSpace ℝ (Fin N × Fin N × Bool) ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin N × Fin N × Bool) :=
    { toFun := fun v ↦ WithLp.toLp 2 (Q v.ofLp)
      invFun := fun v ↦ WithLp.toLp 2 (Qinv v.ofLp)
      map_add' := fun u v ↦ by ext p; simp [map_add]
      map_smul' := fun c u ↦ by ext p; simp [map_smul]
      left_inv := fun u ↦ by ext p; simp [hleft]
      right_inv := fun u ↦ by ext p; simp [hright] }
  refine LinearIsometryEquiv.mk eL fun u ↦ ?_
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]; congr 1
  simp only [eL, LinearEquiv.coe_mk, Real.norm_eq_abs, sq_abs]
  exact ginibreCoordsOf_left_mul_sum_sq N V u.ofLp

private lemma measurePreserving_ginibreLeftMul (N : ℕ) (V : Matrix.unitaryGroup (Fin N) ℂ) :
    MeasurePreserving (ginibreLeftMulRealLin N V)
      (Measure.pi fun _ : Fin N × Fin N × Bool ↦ ProbabilityTheory.gaussianReal 0 1)
      (Measure.pi fun _ : Fin N × Fin N × Bool ↦ ProbabilityTheory.gaussianReal 0 1) := by
  let Q := ginibreLeftMulRealLin N V; let eL := ginibreLeftMulIso N V
  have hQ_meas : Measurable Q := Q.continuous_of_finiteDimensional.measurable
  have hcomp_Q : (Q : (Fin N × Fin N × Bool → ℝ) → (Fin N × Fin N × Bool → ℝ)) =
      (@WithLp.ofLp 2 (Fin N × Fin N × Bool → ℝ)) ∘ eL ∘
        (@WithLp.toLp 2 (Fin N × Fin N × Bool → ℝ)) := rfl
  have hvol : MeasurePreserving Q (volume : Measure (Fin N × Fin N × Bool → ℝ)) volume := by
    rw [hcomp_Q]
    exact (PiLp.volume_preserving_ofLp (Fin N × Fin N × Bool)).comp
      (eL.measurePreserving.comp (PiLp.volume_preserving_toLp (Fin N × Fin N × Bool)))
  let ρ : (Fin N × Fin N × Bool → ℝ) → ENNReal := fun x ↦
    ENNReal.ofReal (∏ p : Fin N × Fin N × Bool, ProbabilityTheory.gaussianPDFReal 0 1 (x p))
  have hρ_meas : Measurable ρ :=
    (TauCeti.Probability.measurable_prod_gaussianPDFReal (Fin N × Fin N × Bool)).ennreal_ofReal
  have hρ_inv : ∀ x, ρ (Q x) = ρ x := fun x ↦ by
    dsimp only [ρ]
    rw [TauCeti.Probability.prod_gaussianPDFReal_zero_one,
      TauCeti.Probability.prod_gaussianPDFReal_zero_one]
    dsimp only [Q, ginibreLeftMulRealLin]; simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [ginibreCoordsOf_left_mul_sum_sq N V x]
  refine ⟨hQ_meas, ?_⟩
  rw [TauCeti.Probability.pi_gaussianReal_eq_withDensity]
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply hQ_meas hs, withDensity_apply _ (hQ_meas hs), withDensity_apply _ hs,
    ← lintegral_indicator (hQ_meas hs), ← lintegral_indicator hs]
  have hind : (⇑Q ⁻¹' s).indicator ρ = fun x ↦ s.indicator ρ (Q x) := by
    ext x; by_cases hx : Q x ∈ s <;> simp [Set.mem_preimage, hx, hρ_inv x]
  change (∫⁻ x, (⇑Q ⁻¹' s).indicator ρ x ∂(volume : Measure (Fin N × Fin N × Bool → ℝ))) =
    ∫⁻ x, s.indicator ρ x ∂(volume : Measure (Fin N × Fin N × Bool → ℝ))
  rw [hind]; exact hvol.lintegral_comp (hρ_meas.indicator hs)

/-- Left $U(N)$-invariance of the Ginibre unitary ensemble (Eq. 24 of `arXiv:2508.14172v2`):
for every $V \in U(N)$, if $M \sim \mathrm{GinUE}_N$ then $V M \stackrel{d}{=} \mathrm{GinUE}_N$. -/
theorem ginibreUnitaryMeasure_map_left_mul (N : ℕ) (V : Matrix.unitaryGroup (Fin N) ℂ) :
    @Measure.map _ _ (borel (Matrix (Fin N) (Fin N) ℂ)) (borel (Matrix (Fin N) (Fin N) ℂ))
      (fun M : Matrix (Fin N) (Fin N) ℂ ↦ (V : Matrix (Fin N) (Fin N) ℂ) * M)
      (ginibreUnitaryMeasure N) = ginibreUnitaryMeasure N := by
  let _ : MeasurableSpace (Matrix (Fin N) (Fin N) ℂ) := borel _
  have _ : BorelSpace (Matrix (Fin N) (Fin N) ℂ) := ⟨rfl⟩
  let μ₀ : Measure (Fin N × Fin N × Bool → ℝ) :=
    Measure.pi fun _ : Fin N × Fin N × Bool ↦ ProbabilityTheory.gaussianReal 0 1
  have hbm_pi : borel (Fin N × Fin N × Bool → ℝ) = MeasurableSpace.pi :=
    (@BorelSpace.measurable_eq (Fin N × Fin N × Bool → ℝ) _ MeasurableSpace.pi inferInstance).symm
  have hf_meas : @Measurable _ _ MeasurableSpace.pi (borel _) (ginibreMatOf N) := by
    rw [← hbm_pi]; exact (continuous_ginibreMatOf N).borel_measurable
  have hmul_meas : Measurable
      (fun M : Matrix (Fin N) (Fin N) ℂ ↦ (V : Matrix (Fin N) (Fin N) ℂ) * M) :=
    (continuous_const.mul continuous_id).measurable
  have hcomp : (fun M : Matrix (Fin N) (Fin N) ℂ ↦ (V : Matrix (Fin N) (Fin N) ℂ) * M) ∘
      ginibreMatOf N = ginibreMatOf N ∘ ginibreLeftMulRealLin N V := by
    ext x i j
    change ((V : Matrix (Fin N) (Fin N) ℂ) * ginibreMatOf N x) i j =
      (ginibreMatOf N (ginibreCoordsOf N
        ((V : Matrix (Fin N) (Fin N) ℂ) * ginibreMatOf N x))) i j
    rw [ginibreMatOf_ginibreCoordsOf]
  have hmp := measurePreserving_ginibreLeftMul N V
  rw [ginibreUnitaryMeasure_def]
  change (μ₀.map (ginibreMatOf N)).map
      (fun M : Matrix (Fin N) (Fin N) ℂ ↦ (V : Matrix (Fin N) (Fin N) ℂ) * M) =
    μ₀.map (ginibreMatOf N)
  rw [Measure.map_map hmul_meas hf_meas, hcomp,
    ← Measure.map_map hf_meas hmp.measurable, hmp.map_eq]

private lemma volume_preserving_ginibreMatOf (N : ℕ) :
    MeasurePreserving (ginibreMatOf N)
      (Measure.pi fun _ : Fin N × Fin N × Bool ↦ (volume : Measure ℝ))
      (volume : Measure (Matrix (Fin N) (Fin N) ℂ)) := by
  let eb : Bool ≃ Fin 2 :=
    { toFun := fun b ↦ if b then 0 else 1
      invFun := fun i ↦ i = 0
      left_inv := fun b ↦ by cases b <;> simp
      right_inv := fun i ↦ by fin_cases i <;> simp }
  let mkC : (Bool → ℝ) → ℂ := fun f ↦ Complex.measurableEquivRealProd.symm
    (MeasurableEquiv.finTwoArrow (MeasurableEquiv.piCongrLeft (fun _ : Fin 2 ↦ ℝ) eb f))
  have hC : MeasurePreserving mkC
      (Measure.pi fun _ : Bool ↦ (volume : Measure ℝ)) (volume : Measure ℂ) :=
    Complex.volume_preserving_equiv_real_prod.symm.comp
      ((measurePreserving_finTwoArrow (volume : Measure ℝ)).comp
        (measurePreserving_piCongrLeft (fun _ : Fin 2 ↦ (volume : Measure ℝ)) eb))
  have hrow : MeasurePreserving (fun (r : Fin N × Bool → ℝ) (j : Fin N) ↦ mkC fun b ↦ r (j, b))
      (Measure.pi fun _ : Fin N × Bool ↦ (volume : Measure ℝ)) (volume : Measure (Fin N → ℂ)) := by
    rw [volume_pi]
    have h2 : MeasurePreserving (fun (g : Fin N → Bool → ℝ) (j : Fin N) ↦ mkC (g j))
        (Measure.pi fun _ : Fin N ↦ Measure.pi fun _ : Bool ↦ (volume : Measure ℝ))
        (Measure.pi fun _ : Fin N ↦ (volume : Measure ℂ)) :=
      measurePreserving_pi _ _ (fun _ ↦ hC)
    have hc2 :=
      TauCeti.measurePreserving_piCurry (fun (_ : Fin N) (_ : Bool) ↦ (volume : Measure ℝ))
    have hr1 := (measurePreserving_piCongrLeft
      (fun _ : Fin N × Bool ↦ (volume : Measure ℝ)) (Equiv.sigmaEquivProd (Fin N) Bool)).symm _
    exact h2.comp (hc2.comp hr1)
  have hrows : MeasurePreserving
      (fun (f : Fin N → Fin N × Bool → ℝ) (i j : Fin N) ↦ mkC fun b ↦ f i (j, b))
      (Measure.pi fun _ : Fin N ↦ Measure.pi fun _ : Fin N × Bool ↦ (volume : Measure ℝ))
      (volume : Measure (Fin N → Fin N → ℂ)) := by
    rw [volume_pi]; exact measurePreserving_pi _ _ (fun _ ↦ hrow)
  have hc1 := TauCeti.measurePreserving_piCurry
    (fun (_ : Fin N) (_ : Fin N × Bool) ↦ (volume : Measure ℝ))
  have hr0 := (measurePreserving_piCongrLeft
    (fun _ : Fin N × Fin N × Bool ↦ (volume : Measure ℝ))
    (Equiv.sigmaEquivProd (Fin N) (Fin N × Bool))).symm _
  have hall := (Matrix.volume_preserving_ofMeasurableEquiv (Fin N) (Fin N) ℂ).comp
    (hrows.comp (hc1.comp hr0))
  convert hall using 1
  ext x i j
  apply Complex.ext <;>
    simp [ginibreMatOf, mkC, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, eb] <;> rfl

private lemma volume_det_eq_zero_aux :
    ∀ N : ℕ, (volume : Measure (Matrix (Fin N) (Fin N) ℂ))
      {M : Matrix (Fin N) (Fin N) ℂ | M.det = 0} = 0
  | 0 => by
    have hsub : {M : Matrix (Fin 0) (Fin 0) ℂ | M.det = 0} = ∅ := by
      ext M; simp [Matrix.det_isEmpty]
    rw [hsub, measure_empty]
  | n + 1 => by
    have ih := volume_det_eq_zero_aux n
    have hm_det : MeasurableSet {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ | M.det = 0} :=
      (isClosed_singleton.preimage continuous_id.matrix_det).measurableSet
    have hm_det_n : MeasurableSet {M : Matrix (Fin n) (Fin n) ℂ | M.det = 0} :=
      (isClosed_singleton.preimage continuous_id.matrix_det).measurableSet
    have : SigmaFinite (volume : Measure ((Fin n → ℂ) × (Fin n → Fin n → ℂ))) := inferInstance
    have : SigmaFinite
        (volume : Measure ((Fin n → ℂ) × ((Fin n → ℂ) × (Fin n → Fin n → ℂ)))) :=
      Measure.instSigmaFiniteProdVolume
    let eRow := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Fin (n + 1) → ℂ) 0
    let eCol := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℂ) 0
    let eRows : (Fin n → Fin (n + 1) → ℂ) ≃ᵐ (Fin n → ℂ) × (Fin n → Fin n → ℂ) :=
      (MeasurableEquiv.piCongrRight fun _ : Fin n ↦ eCol).trans
        (MeasurableEquiv.arrowProdEquivProdArrow ℂ (Fin n → ℂ) (Fin n))
    let eAll : (Fin (n + 1) → Fin (n + 1) → ℂ) ≃ᵐ
        ℂ × ((Fin n → ℂ) × ((Fin n → ℂ) × (Fin n → Fin n → ℂ))) :=
      eRow.trans ((eCol.prodCongr eRows).trans MeasurableEquiv.prodAssoc)
    have h1 := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ Fin (n + 1) → ℂ) 0
    have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℂ) 0
    have h3 : MeasurePreserving eRows volume (volume.prod volume) :=
      (volume_measurePreserving_arrowProdEquivProdArrow ℂ (Fin n → ℂ) (Fin n)).comp
        (volume_preserving_pi fun _ ↦ h2)
    have heAll : MeasurePreserving eAll volume volume :=
      (measurePreserving_prodAssoc volume volume (volume.prod volume)).comp ((h2.prod h3).comp h1)
    let T : Set (ℂ × ((Fin n → ℂ) × ((Fin n → ℂ) × (Fin n → Fin n → ℂ)))) :=
      eAll.symm ⁻¹' ((Matrix.ofMeasurableEquiv (Fin (n + 1)) (Fin (n + 1)) ℂ) ⁻¹' {M | M.det = 0})
    have hT_meas : MeasurableSet T :=
      (hm_det.preimage (Matrix.ofMeasurableEquiv _ _ _).measurable).preimage eAll.symm.measurable
    have hvol_eq : (volume : Measure (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) {M | M.det = 0} =
        ∫⁻ r, (volume : Measure ℂ) ((fun z ↦ (z, r)) ⁻¹' T) ∂volume := by
      rw [← (Matrix.volume_preserving_ofMeasurableEquiv
          (Fin (n + 1)) (Fin (n + 1)) ℂ).measure_preimage hm_det.nullMeasurableSet,
        ← heAll.symm.measure_preimage
          (hm_det.preimage (Matrix.ofMeasurableEquiv _ _ _).measurable).nullMeasurableSet]
      exact Measure.prod_apply_symm hT_meas
    have hbad : (volume : Measure ((Fin n → ℂ) × ((Fin n → ℂ) × (Fin n → Fin n → ℂ))))
        {r | (Matrix.of r.2.2).det = 0} = 0 := by
      have hset : {r : (Fin n → ℂ) × ((Fin n → ℂ) × (Fin n → Fin n → ℂ)) |
            (Matrix.of r.2.2).det = 0} =
          Set.univ ×ˢ (Set.univ ×ˢ
            ((Matrix.ofMeasurableEquiv (Fin n) (Fin n) ℂ) ⁻¹' {M | M.det = 0})) := by
        ext ⟨u, v, B⟩; simp
      rw [hset]; change (volume.prod (volume.prod volume)) _ = 0
      rw [Measure.prod_prod, Measure.prod_prod,
        (Matrix.volume_preserving_ofMeasurableEquiv (Fin n) (Fin n) ℂ).measure_preimage
          hm_det_n.nullMeasurableSet, ih, mul_zero, mul_zero]
    have hgood : ∀ r : (Fin n → ℂ) × ((Fin n → ℂ) × (Fin n → Fin n → ℂ)),
        (Matrix.of r.2.2).det ≠ 0 → (volume : Measure ℂ) ((fun z ↦ (z, r)) ⁻¹' T) = 0 := by
      intro ⟨u, v, B⟩ hB
      have he : ∀ z : ℂ,
          eAll.symm (z, (u, (v, B))) = Fin.cons (Fin.cons z u) fun i ↦ Fin.cons (v i) (B i) := by
        intro z; ext i j
        simp only [eAll, MeasurableEquiv.trans_symm, MeasurableEquiv.trans_apply]
        change eRow.symm (eCol.symm (z, u), eRows.symm (v, B)) i j = _
        have h1' : eCol.symm (z, u) = Fin.cons z u :=
          MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons z u
        have h2' : eRows.symm (v, B) = fun i ↦ Fin.cons (v i) (B i) := by
          ext k l; change eCol.symm (v k, B k) l = _
          rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]
        rw [h1', h2', MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons
          (β := Fin (n + 1) → ℂ)]
      let c := ∑ j : Fin n, (-1) ^ ((j : ℕ) + 1) * u j *
        ((Matrix.of (eAll.symm (0, (u, (v, B))))).submatrix Fin.succ j.succ.succAbove).det
      have hsub : (fun z ↦ (z, (u, (v, B)))) ⁻¹' T ⊆ {-c / (Matrix.of B).det} := by
        intro z hz; change (Matrix.of (eAll.symm (z, (u, (v, B))))).det = 0 at hz
        rw [he, Matrix.det_succ_row_zero, Fin.sum_univ_succ] at hz
        have h00 : (Matrix.of (Fin.cons (Fin.cons z u) fun i ↦ Fin.cons (v i) (B i))).submatrix
            Fin.succ Fin.succ = Matrix.of B := by ext i j; simp
        have h0j : ∀ j : Fin n,
            (Matrix.of (Fin.cons (Fin.cons z u) fun i ↦ Fin.cons (v i) (B i))).submatrix
              Fin.succ j.succ.succAbove =
            (Matrix.of (eAll.symm (0, (u, (v, B))))).submatrix Fin.succ j.succ.succAbove := by
          intro j; rw [he]; ext a b; simp
        simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, h00, Fin.val_succ, h0j,
          Matrix.of_apply, Fin.cons_zero, Fin.cons_succ] at hz
        simp only [Set.mem_singleton_iff]
        exact eq_div_of_mul_eq hB (eq_neg_of_add_eq_zero_left hz)
      exact measure_mono_null hsub (measure_singleton _)
    have hae : (fun r ↦ (volume : Measure ℂ) ((fun z ↦ (z, r)) ⁻¹' T)) =ᵐ[volume] 0 := by
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun r hr ↦ ?_) hbad
      by_contra hne; exact hr (hgood r hne)
    rw [hvol_eq, lintegral_congr_ae hae]; exact lintegral_zero

/-- Almost sure invertibility of $\mathrm{GinUE}_N$ (Eq. 24 of `arXiv:2508.14172v2`):
$\mathbb{P}_{M \sim \mathrm{GinUE}_N}(\det M \ne 0) = 1$. -/
theorem ginibreUnitaryMeasure_ae_det_ne_zero (N : ℕ) :
    Filter.Eventually (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M.det ≠ 0)
      (MeasureTheory.ae (ginibreUnitaryMeasure N)) := by
  have hnull_vol : (volume : Measure (Matrix (Fin N) (Fin N) ℂ))
      {M : Matrix (Fin N) (Fin N) ℂ | M.det = 0} = 0 := volume_det_eq_zero_aux N
  have hm_det : MeasurableSet {M : Matrix (Fin N) (Fin N) ℂ | M.det = 0} :=
    (isClosed_singleton.preimage continuous_id.matrix_det).measurableSet
  have hmp_vol := volume_preserving_ginibreMatOf N
  have hpre_vol : (Measure.pi fun _ : Fin N × Fin N × Bool ↦ (volume : Measure ℝ))
      (ginibreMatOf N ⁻¹' {M : Matrix (Fin N) (Fin N) ℂ | M.det = 0}) = 0 := by
    rw [← Measure.map_apply hmp_vol.measurable hm_det, hmp_vol.map_eq, hnull_vol]
  have hac : (Measure.pi fun _ : Fin N × Fin N × Bool ↦ ProbabilityTheory.gaussianReal 0 1) ≪
      (Measure.pi fun _ : Fin N × Fin N × Bool ↦ (volume : Measure ℝ)) := by
    rw [TauCeti.Probability.pi_gaussianReal_eq_withDensity]
    exact MeasureTheory.withDensity_absolutelyContinuous _ _
  have hbm_pi : borel (Fin N × Fin N × Bool → ℝ) = MeasurableSpace.pi :=
    (@BorelSpace.measurable_eq (Fin N × Fin N × Bool → ℝ) _ MeasurableSpace.pi inferInstance).symm
  have hf_meas : @Measurable _ _ MeasurableSpace.pi (borel _) (ginibreMatOf N) := by
    rw [← hbm_pi]; exact (continuous_ginibreMatOf N).borel_measurable
  have hm_det_borel : @MeasurableSet _ (borel (Matrix (Fin N) (Fin N) ℂ))
      {M : Matrix (Fin N) (Fin N) ℂ | M.det = 0} := by
    let _ : MeasurableSpace (Matrix (Fin N) (Fin N) ℂ) := borel _
    have _ : BorelSpace (Matrix (Fin N) (Fin N) ℂ) := ⟨rfl⟩
    exact (isClosed_singleton.preimage continuous_id.matrix_det).measurableSet
  rw [@ae_iff _ _ _ _ (ginibreUnitaryMeasure N)]
  simp only [not_not]
  rw [ginibreUnitaryMeasure_def]
  have hmap : (@Measure.map _ _ MeasurableSpace.pi (borel _) (ginibreMatOf N)
      (Measure.pi fun _ ↦ ProbabilityTheory.gaussianReal 0 1))
        {M : Matrix (Fin N) (Fin N) ℂ | M.det = 0} =
      (Measure.pi fun _ : Fin N × Fin N × Bool ↦ ProbabilityTheory.gaussianReal 0 1)
        (ginibreMatOf N ⁻¹' {M : Matrix (Fin N) (Fin N) ℂ | M.det = 0}) :=
    @Measure.map_apply _ _ MeasurableSpace.pi (borel _) _ (ginibreMatOf N) hf_meas _ hm_det_borel
  change (@Measure.map _ _ MeasurableSpace.pi (borel _) (ginibreMatOf N)
      (Measure.pi fun _ ↦ ProbabilityTheory.gaussianReal 0 1))
        {M : Matrix (Fin N) (Fin N) ℂ | M.det = 0} = 0
  rw [hmap]; exact hac hpre_vol

/-! ### Ginibre SVD Pushforward to $\mathrm{CUE}_N$ and $\mathrm{COE}_N$ (Eqs. 24–26) -/

/-- Eqs. (24)–(25) of `arXiv:2508.14172v2`: pushing forward the Ginibre unitary ensemble
$\mathrm{GinUE}_N$ by the SVD unitary factor $M = U_1 \Sigma U_2^\dagger \mapsto U = U_1
U_2^\dagger$
recovers the circular unitary ensemble $\mathrm{CUE}_N$. -/
theorem ginibreUnitaryMeasure_map_svdUnitaryFactor_eq_cueMeasure (N : ℕ) :
    @Measure.map _ _ (borel (Matrix (Fin N) (Fin N) ℂ))
      (borel (Matrix.unitaryGroup (Fin N) ℂ))
      (svdUnitaryFactor N) (ginibreUnitaryMeasure N) = cueMeasure N := by
  let _ : MeasurableSpace (Matrix (Fin N) (Fin N) ℂ) := borel _
  have _ : BorelSpace (Matrix (Fin N) (Fin N) ℂ) := ⟨rfl⟩
  let _ : MeasurableSpace (Matrix.unitaryGroup (Fin N) ℂ) := borel _
  have _ : BorelSpace (Matrix.unitaryGroup (Fin N) ℂ) := ⟨rfl⟩
  have _ := ginibreUnitaryMeasure_isProbability N
  have _ := cueMeasure_isProbability N
  have _ := cueMeasure_isMulLeftInvariant N
  have _ : (cueMeasure N).IsHaarMeasure := by
    rw [cueMeasure_def]; exact Measure.isHaarMeasure_haarMeasure ⊤
  have hmeas : Measurable (svdUnitaryFactor N) := measurable_svdUnitaryFactor N
  let ν : Measure (Matrix.unitaryGroup (Fin N) ℂ) :=
    (ginibreUnitaryMeasure N).map (svdUnitaryFactor N)
  have hν_left : ν.IsMulLeftInvariant := by
    refine ⟨fun V ↦ ?_⟩
    have hV_meas : Measurable (fun U : Matrix.unitaryGroup (Fin N) ℂ ↦ V * U) :=
      (continuous_const.mul continuous_id).measurable
    have hmul_meas : Measurable
        (fun M : Matrix (Fin N) (Fin N) ℂ ↦ (V : Matrix (Fin N) (Fin N) ℂ) * M) :=
      (continuous_const.mul continuous_id).measurable
    have hae : (fun U : Matrix.unitaryGroup (Fin N) ℂ ↦ V * U) ∘ svdUnitaryFactor N =ᵐ[
        ginibreUnitaryMeasure N]
        svdUnitaryFactor N ∘
          (fun M : Matrix (Fin N) (Fin N) ℂ ↦ (V : Matrix (Fin N) (Fin N) ℂ) * M) := by
      filter_upwards [ginibreUnitaryMeasure_ae_det_ne_zero N] with M hM
      exact (svdUnitaryFactor_left_mul N V hM).symm
    dsimp only [ν]
    rw [Measure.map_map hV_meas hmeas, Measure.map_congr hae,
      ← Measure.map_map hmeas hmul_meas, ginibreUnitaryMeasure_map_left_mul N V]
  have hν_univ : ν univ = cueMeasure N univ := by
    dsimp only [ν]
    rw [Measure.map_apply hmeas MeasurableSet.univ, preimage_univ, measure_univ, measure_univ]
  exact Measure.isMulLeftInvariant_eq_of_measure_univ_eq ν (cueMeasure N) hν_univ

private lemma measurable_unitaryGroup_transpose_mul_self (N : ℕ) :
    @Measurable _ _ (borel (Matrix.unitaryGroup (Fin N) ℂ))
      (borel (Matrix.unitaryGroup (Fin N) ℂ))
      (fun U : Matrix.unitaryGroup (Fin N) ℂ ↦ Matrix.UnitaryGroup.transpose U * U) := by
  let _ : MeasurableSpace (Matrix.unitaryGroup (Fin N) ℂ) := borel _
  have _ : BorelSpace (Matrix.unitaryGroup (Fin N) ℂ) := ⟨rfl⟩
  exact ((continuous_unitaryGroup_transpose N).mul continuous_id).measurable

/-- Eq. (26) of `arXiv:2508.14172v2`: pushing forward the Ginibre unitary ensemble
$\mathrm{GinUE}_N$ by $M \mapsto U^T U$ (with $U = U_1 U_2^\dagger$ the SVD unitary factor of $M$)
recovers the circular orthogonal ensemble $\mathrm{COE}_N$. -/
theorem ginibreUnitaryMeasure_map_coe_eq_coeMeasure (N : ℕ) :
    @Measure.map _ _ (borel (Matrix (Fin N) (Fin N) ℂ))
      (borel (Matrix.unitaryGroup (Fin N) ℂ))
      (fun M ↦ Matrix.UnitaryGroup.transpose (svdUnitaryFactor N M) * svdUnitaryFactor N M)
      (ginibreUnitaryMeasure N) = coeMeasure N := by
  rw [coeMeasure_def, ← ginibreUnitaryMeasure_map_svdUnitaryFactor_eq_cueMeasure N,
    @Measure.map_map _ _ _ (borel (Matrix (Fin N) (Fin N) ℂ))
      (borel (Matrix.unitaryGroup (Fin N) ℂ)) (borel (Matrix.unitaryGroup (Fin N) ℂ))
      _ _ _ (measurable_unitaryGroup_transpose_mul_self N) (measurable_svdUnitaryFactor N)]
  rfl

end Papers.arxiv_2508_14172
