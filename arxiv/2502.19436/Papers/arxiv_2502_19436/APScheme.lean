module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chang Yang, Fabrice Deluzet, "Multiscale
   numerical methods for isothermal fluid models of confined plasmas", arXiv:2502.19436 (v1),
   https://arxiv.org/abs/2502.19436v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import Papers.arxiv_2502_19436.Model
public import Papers.arxiv_2502_19436.StaggeredGrid
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact
/-!
# Asymptotic-Preserving Scheme Analysis in the Quasi-Neutral and Drift Regimes

Formalizes Sections 3.3 and 3.4 of Chang Yang and Fabrice Deluzet, *Multiscale numerical methods
for isothermal fluid models of confined plasmas* (`arXiv:2502.19436v1`), under standard Lean axioms.

## Main declarations
- **Sec. 3.3 Block AP & well-posedness**: `AuxKappaGradEq`, `apBlockMatrix`, `apRhsVec`,
  `apBlockMatrix_mulVec_vec3_eq_iff`, `apParallelMomentumNext`, `det_apBlockMatrix_zero_lam`,
  `isUnit_apBlockMatrix_zero_lam`, `apEliminatedPhiMatrix`, `posDef_apEliminatedPhiMatrix`,
  `isUnit_apBlockMatrix`, `existsUnique_apBlockMatrix_mulVec`, `isUnit_apBlockMatrix_drift_limit`,
  `isUnit_apBlockMatrix_combined_limit`, `isUnit_apBlockMatrix_staggered`.
- **Sec. 3.3 Consistency & momentum**: `ap_quasineutral_charge_density_eq`,
  `norm_ap_quasineutral_charge_density`, `ap_staggered_force_balance_div_eq`,
  `norm_ap_boltzmann_staggered_le`, `apSolve`, `apKappaSol`, `apMomentumSol`,
  `norm_apMomentumSol_zero_lam_eq`, `tendsto_apMomentumSol_drift_limit`,
  `exists_uniform_bound_apMomentumSol`.
- **Secs. 3.3–3.4 Two-species & two-step AP**: `TwoSpeciesAPSystemEq`, `twoSpeciesAPApply`,
  `apPerpMomentumNext`, `tendsto_apPerpMomentumNext_drift`, `twoSpeciesAP_reduces_to_apBlockMatrix`,
  `twoSpeciesAPApply_ion_decoupled`, `twoStepAPMatrix`, `twoStepAP_iff_apBlockMatrix`,
  `isUnit_twoStepAPMatrix`, `twoStepAPPrintedMatrix`,
  `not_equivalent_and_not_isUnit_twoStepAPPrinted`.

## Source correspondence
`paper-arxiv.tex` (`arXiv:2502.19436v1`, lines 663–815): Sections 3.3–3.4 (Definition 3.6,
Propositions 3.6–3.9, Remark 3.4, Eqs. (3.25)–(3.32)).

## Formalization Notes
- Eq. (3.32b) (`paper-arxiv.tex:798`) prints `+ (ε_{M,e} / Δt²)(ñ_e - n_e)` instead of
  `- (ε_{M,e} / Δt²)(ñ_e - n_e)` (`not_equivalent_and_not_isUnit_twoStepAPPrinted`,
  `twoStepAP_iff_apBlockMatrix`, `isUnit_twoStepAPMatrix`).
- Consistent with the paper's isothermal constant-`T_e` model (`paper-arxiv.tex:134`),
  `isUnit_apBlockMatrix` and `isUnit_twoStepAPMatrix` take `LTe = Te • L0` when `λ ≠ 0`, while
  the quasi-neutral limit `λ = 0` (`isUnit_apBlockMatrix_zero_lam`) holds for arbitrary `LTe`.
-/
public section
namespace Papers.arxiv_2502_19436
open Matrix Filter
open scoped BigOperators Topology
/-! ### 1. Auxiliary Rescaled Variable and Parallel AP Block Linear System -/
/-- Rescaled auxiliary gradient balance `ε_{M,e} ∇_∥ κ_e = T_e ∇_∥ n_e - n_e^k ∇_∥ φ`. -/
def AuxKappaGradEq {ι : Type*} (εMe Te : ℝ) (gradKappa gradNe nePrev gradPhi : ι → ℝ) : Prop :=
  ∀ p, εMe * gradKappa p = Te * gradNe p - nePrev p * gradPhi p
/-- At `ε_{M,e} = 0`, `AuxKappaGradEq` recovers the exact parallel Boltzmann balance. -/
@[simp] theorem auxKappaGradEq_zero_epsMach {ι : Type*} (Te : ℝ)
    (gradKappa gradNe nePrev gradPhi : ι → ℝ) : AuxKappaGradEq 0 Te gradKappa gradNe nePrev
      gradPhi ↔ ∀ p, Te * gradNe p - nePrev p * gradPhi p = 0 := by
  simp only [AuxKappaGradEq, zero_mul]; exact ⟨fun h p ↦ (h p).symm, fun h p ↦ (h p).symm⟩
/-- For `ε_{M,e} ≠ 0`, `AuxKappaGradEq` is equivalent to solving pointwise for `∇_∥ κ_e`. -/
@[simp] theorem auxKappaGradEq_iff_of_ne_zero {ι : Type*} {εMe : ℝ} (hε : εMe ≠ 0) (Te : ℝ)
    (gradKappa gradNe nePrev gradPhi : ι → ℝ) : AuxKappaGradEq εMe Te gradKappa gradNe nePrev
      gradPhi ↔ ∀ p, gradKappa p = (1 / εMe) * (Te * gradNe p - nePrev p * gradPhi p) :=
  forall_congr' fun _ ↦ ⟨fun h ↦ by rw [← h]; field_simp, fun h ↦ by rw [h]; field_simp⟩
/-- Parallel `3 × 3` AP block matrix for unknowns `(n_{e,h}^{k+1}, κ_{e,h}^{k+1}, φ_h^{k+1})`
with `L0 = -Δ_∥^h`, `Lne = -Δ_{n_e,∥}^h`, and `LTe = -Δ_{T_e,∥}^h`. -/
noncomputable def apBlockMatrix {ι : Type*} [DecidableEq ι] (lam dt εMe : ℝ)
    (L0 Lne LTe : Matrix ι ι ℝ) : Matrix ((ι ⊕ ι) ⊕ ι) ((ι ⊕ ι) ⊕ ι) ℝ :=
  Matrix.fromBlocks3 1 0 (lam ^ 2 • L0) ((dt ^ 2)⁻¹ • 1) L0 0 (-LTe) (εMe • L0) Lne
/-- Right-hand side 3-block vector `(n_i^{k+1} + R_φ^h, Δt⁻² ñ_{e,h}^k + R_{κ_e}^h, R_{n_e}^h)`. -/
noncomputable def apRhsVec {ι : Type*} (dt : ℝ) (niNext neTilde Rφ Rκ Rne : ι → ℝ) :
    (ι ⊕ ι) ⊕ ι → ℝ := Matrix.vec3 (niNext + Rφ) ((dt ^ 2)⁻¹ • neTilde + Rκ) Rne
/-- Blockwise matrix-vector action of `apBlockMatrix` on `Matrix.vec3 neNext κNext φNext`. -/
theorem apBlockMatrix_mulVec_vec3 {ι : Type*} [Fintype ι] [DecidableEq ι] (lam dt εMe : ℝ)
    (L0 Lne LTe : Matrix ι ι ℝ) (neNext κNext φNext : ι → ℝ) :
    apBlockMatrix lam dt εMe L0 Lne LTe *ᵥ Matrix.vec3 neNext κNext φNext =
      Matrix.vec3 (neNext + (lam ^ 2) • (L0 *ᵥ φNext)) ((dt ^ 2)⁻¹ • neNext + L0 *ᵥ κNext)
        (-(LTe *ᵥ neNext) + εMe • (L0 *ᵥ κNext) + Lne *ᵥ φNext) := by
  rw [apBlockMatrix, Matrix.fromBlocks3_mulVec_vec3]
  simp only [one_mulVec, zero_mulVec, smul_mulVec, neg_mulVec, add_zero]
/-- Block-equation characterization of the `3 × 3` AP linear system with solver residuals. -/
theorem apBlockMatrix_mulVec_vec3_eq_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (lam dt εMe : ℝ)
    (L0 Lne LTe : Matrix ι ι ℝ) (neNext κNext φNext niNext neTilde Rφ Rκ Rne : ι → ℝ) :
    apBlockMatrix lam dt εMe L0 Lne LTe *ᵥ Matrix.vec3 neNext κNext φNext =
        apRhsVec dt niNext neTilde Rφ Rκ Rne ↔
      neNext + (lam ^ 2) • (L0 *ᵥ φNext) = niNext + Rφ ∧
        (dt ^ 2)⁻¹ • neNext + L0 *ᵥ κNext = (dt ^ 2)⁻¹ • neTilde + Rκ ∧
        -(LTe *ᵥ neNext) + εMe • (L0 *ᵥ κNext) + Lne *ᵥ φNext = Rne := by
  rw [apBlockMatrix_mulVec_vec3, apRhsVec, Matrix.vec3_ext_iff]
/-- AP parallel momentum reconstruction `momTilde - Δt ∇_∥^h κ_{e,h}^{k+1}`. -/
noncomputable def apParallelMomentumNext {ι : Type*} (dt : ℝ) (momTilde gradKappa : ι → ℝ) :
    ι → ℝ := momTilde - dt • gradKappa
@[simp] theorem apParallelMomentumNext_apply {ι : Type*} (dt : ℝ) (momTilde gκ : ι → ℝ) (p : ι) :
    apParallelMomentumNext dt momTilde gκ p = momTilde p - dt * gκ p := by rfl
/-- For `ε_{M,e} ≠ 0`, `apParallelMomentumNext` under `AuxKappaGradEq` recovers force balance. -/
theorem apParallelMomentumNext_eq_of_auxKappaGradEq {ι : Type*} {εMe : ℝ} (hε : εMe ≠ 0)
    (dt Te : ℝ) {gradKappa gradNe nePrev gradPhi : ι → ℝ} (momTilde : ι → ℝ)
    (hκ : AuxKappaGradEq εMe Te gradKappa gradNe nePrev gradPhi) (p : ι) :
    apParallelMomentumNext dt momTilde gradKappa p =
      momTilde p - (dt / εMe) * (Te * gradNe p - nePrev p * gradPhi p) := by
  rw [apParallelMomentumNext_apply, (auxKappaGradEq_iff_of_ne_zero hε Te _ _ _ _).mp hκ p]; ring

/-! ### 2. Well-Posedness of the AP Scheme Across All Asymptotic Regimes -/
/-- At `λ = 0`, `apBlockMatrix` is lower block-triangular with determinant `L0.det * Lne.det`. -/
theorem det_apBlockMatrix_zero_lam {ι : Type*} [Fintype ι] [DecidableEq ι] (dt εMe : ℝ)
    (L0 Lne LTe : Matrix ι ι ℝ) : (apBlockMatrix 0 dt εMe L0 Lne LTe).det = L0.det * Lne.det := by
  rw [apBlockMatrix, show ((0 : ℝ) ^ 2) • L0 = 0 by simp, Matrix.det_fromBlocks3_lowerTriangular,
    Matrix.det_one, one_mul]
/-- At `λ = 0`, `apBlockMatrix` is invertible iff `L0` and `Lne` are invertible. -/
theorem isUnit_apBlockMatrix_zero_lam_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (dt εMe : ℝ)
    (L0 Lne LTe : Matrix ι ι ℝ) :
    IsUnit (apBlockMatrix 0 dt εMe L0 Lne LTe) ↔ IsUnit L0 ∧ IsUnit Lne := by
  rw [apBlockMatrix, show ((0 : ℝ) ^ 2) • L0 = 0 by simp,
    Matrix.isUnit_fromBlocks3_lowerTriangular_iff]; simp only [isUnit_one, true_and]
/-- Invertibility of `apBlockMatrix` in the quasi-neutral limit `λ = 0` when `L0, Lne` are SPD. -/
theorem isUnit_apBlockMatrix_zero_lam {ι : Type*} [Fintype ι] [DecidableEq ι] (dt εMe : ℝ)
    {L0 Lne : Matrix ι ι ℝ} (LTe : Matrix ι ι ℝ) (hL0 : L0.PosDef) (hLne : Lne.PosDef) :
    IsUnit (apBlockMatrix 0 dt εMe L0 Lne LTe) :=
  (isUnit_apBlockMatrix_zero_lam_iff dt εMe L0 Lne LTe).mpr ⟨hL0.isUnit, hLne.isUnit⟩
/-- Strictly positive determinant of `apBlockMatrix` at `λ = 0` when `L0` and `Lne` are SPD. -/
theorem det_apBlockMatrix_zero_lam_pos {ι : Type*} [Fintype ι] [DecidableEq ι] (dt εMe : ℝ)
    {L0 Lne : Matrix ι ι ℝ} (LTe : Matrix ι ι ℝ) (hL0 : L0.PosDef) (hLne : Lne.PosDef) :
    0 < (apBlockMatrix 0 dt εMe L0 Lne LTe).det := by
  rw [det_apBlockMatrix_zero_lam]; exact mul_pos hL0.det_pos hLne.det_pos
/-- Eliminated potential operator `S = Lne + (λ² ε_{M,e} / Δt²) L0 + (λ² T_e) L0²`. -/
noncomputable def apEliminatedPhiMatrix {ι : Type*} [Fintype ι] (lam dt εMe Te : ℝ)
    (L0 Lne : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Lne + (lam ^ 2 * εMe / dt ^ 2) • L0 + (lam ^ 2 * Te) • (L0 * L0)
/-- Positive-definiteness of `apEliminatedPhiMatrix` for all `λ, Δt : ℝ`, `0 ≤ T_e`, `0 ≤ εMe`. -/
theorem posDef_apEliminatedPhiMatrix {ι : Type*} [Fintype ι] (lam dt : ℝ) {εMe Te : ℝ}
    {L0 Lne : Matrix ι ι ℝ} (hL0 : L0.PosDef) (hLne : Lne.PosDef) (hTe : 0 ≤ Te) (hε : 0 ≤ εMe) :
    (apEliminatedPhiMatrix lam dt εMe Te L0 Lne).PosDef := by
  have hherm : L0ᴴ = L0 := hL0.isHermitian; have hsq : (L0 * L0).PosSemidef := by
    simpa only [hherm] using Matrix.posSemidef_conjTranspose_mul_self L0
  exact (hLne.add_posSemidef (hL0.posSemidef.smul
    (div_nonneg (mul_nonneg (sq_nonneg lam) hε) (sq_nonneg dt)))).add_posSemidef
    (hsq.smul (mul_nonneg (sq_nonneg lam) hTe))
private lemma apEliminatedPhiMatrix_mulVec_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam dt εMe Te : ℝ) (L0 Lne : Matrix ι ι ℝ) {neNext κNext φNext b1 b2 b3 : ι → ℝ}
    (h1 : neNext + (lam ^ 2) • (L0 *ᵥ φNext) = b1) (h2 : (dt ^ 2)⁻¹ • neNext + L0 *ᵥ κNext = b2)
    (h3 : -((Te • L0) *ᵥ neNext) + εMe • (L0 *ᵥ κNext) + Lne *ᵥ φNext = b3) :
    apEliminatedPhiMatrix lam dt εMe Te L0 Lne *ᵥ φNext =
      b3 - εMe • b2 + (Te • L0 + (εMe / dt ^ 2) • (1 : Matrix ι ι ℝ)) *ᵥ b1 := by
  rw [eq_sub_of_add_eq' h2, eq_sub_of_add_eq h1] at h3; ext i; have hi := congrFun h3 i
  rw [apEliminatedPhiMatrix, add_mulVec, add_mulVec, smul_mulVec, smul_mulVec, ← mulVec_mulVec]
  simp only [smul_mulVec, mulVec_sub, mulVec_smul, add_mulVec, one_mulVec, Pi.add_apply,
    Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv] at hi ⊢; linarith
/-- Injectivity of `apBlockMatrix.mulVec` across all regimes `λ, Δt : ℝ`, `0 ≤ T_e`, `0 ≤ εMe`. -/
theorem apBlockMatrix_mulVec_injective {ι : Type*} [Fintype ι] [DecidableEq ι] (lam dt : ℝ)
    {εMe Te : ℝ} {L0 Lne : Matrix ι ι ℝ} (hL0 : L0.PosDef) (hLne : Lne.PosDef) (hTe : 0 ≤ Te)
    (hε : 0 ≤ εMe) : Function.Injective (apBlockMatrix lam dt εMe L0 Lne (Te • L0)).mulVec :=
  fun u v huv ↦ by
    have hdiff := sub_eq_zero.mpr huv; rw [← mulVec_sub] at hdiff
    let ne := fun i ↦ (u - v) (Sum.inl (Sum.inl i))
    let κ := fun i ↦ (u - v) (Sum.inl (Sum.inr i)); let φ := fun i ↦ (u - v) (Sum.inr i)
    have huv_vec : Matrix.vec3 ne κ φ = u - v := Matrix.vec3_surjective (u - v)
    rw [← huv_vec, apBlockMatrix_mulVec_vec3, Matrix.vec3_eq_zero_iff] at hdiff
    have hSφ := apEliminatedPhiMatrix_mulVec_eq lam dt εMe Te L0 Lne hdiff.1 hdiff.2.1 hdiff.2.2
    have hφ : φ = 0 := (posDef_apEliminatedPhiMatrix lam dt hL0 hLne hTe hε).mulVec_injective
      (by simpa only [smul_zero, sub_self, mulVec_zero, add_zero] using hSφ)
    have hne : ne = 0 := by simpa [hφ] using hdiff.1
    have hκ : κ = 0 := hL0.mulVec_injective (by simpa [hne] using hdiff.2.1)
    exact sub_eq_zero.mp (by rw [← huv_vec, hne, hκ, hφ, Matrix.vec3_zero])
/-- Uniform invertibility of `apBlockMatrix` across all `λ, Δt : ℝ`, `0 ≤ T_e`, `0 ≤ εMe`. -/
theorem isUnit_apBlockMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (lam dt : ℝ) {εMe Te : ℝ}
    {L0 Lne : Matrix ι ι ℝ} (hL0 : L0.PosDef) (hLne : Lne.PosDef) (hTe : 0 ≤ Te) (hε : 0 ≤ εMe) :
    IsUnit (apBlockMatrix lam dt εMe L0 Lne (Te • L0)) :=
  Matrix.mulVec_injective_iff_isUnit.mp (apBlockMatrix_mulVec_injective lam dt hL0 hLne hTe hε)
/-- Unique solvability of the AP linear system for every right-hand side `b` across all regimes. -/
theorem existsUnique_apBlockMatrix_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι] (lam dt : ℝ)
    {εMe Te : ℝ} {L0 Lne : Matrix ι ι ℝ} (hL0 : L0.PosDef) (hLne : Lne.PosDef) (hTe : 0 ≤ Te)
    (hε : 0 ≤ εMe) (b : (ι ⊕ ι) ⊕ ι → ℝ) :
    ∃! u : (ι ⊕ ι) ⊕ ι → ℝ, apBlockMatrix lam dt εMe L0 Lne (Te • L0) *ᵥ u = b := by
  obtain ⟨M, hM⟩ := isUnit_apBlockMatrix lam dt hL0 hLne hTe hε
  exact ⟨(↑M⁻¹ : Matrix ((ι ⊕ ι) ⊕ ι) ((ι ⊕ ι) ⊕ ι) ℝ) *ᵥ b,
    by dsimp only; rw [← hM, mulVec_mulVec, Units.mul_inv, one_mulVec],
    fun u hu ↦ by rw [← hu, ← hM, mulVec_mulVec, Units.inv_mul, one_mulVec]⟩
/-- Well-posedness of `apBlockMatrix` in the pure drift limit `ε_{M,e} = 0` for all `λ, Δt : ℝ`. -/
theorem isUnit_apBlockMatrix_drift_limit {ι : Type*} [Fintype ι] [DecidableEq ι] (lam dt : ℝ)
    {Te : ℝ} {L0 Lne : Matrix ι ι ℝ} (hL0 : L0.PosDef) (hLne : Lne.PosDef) (hTe : 0 ≤ Te) :
    IsUnit (apBlockMatrix lam dt 0 L0 Lne (Te • L0)) :=
  isUnit_apBlockMatrix lam dt hL0 hLne hTe le_rfl
/-- Well-posedness of `apBlockMatrix` in the combined limit `(λ, ε_{M,e}) = (0, 0)`. -/
theorem isUnit_apBlockMatrix_combined_limit {ι : Type*} [Fintype ι] [DecidableEq ι] (dt : ℝ)
    {L0 Lne : Matrix ι ι ℝ} (LTe : Matrix ι ι ℝ) (hL0 : L0.PosDef) (hLne : Lne.PosDef) :
    IsUnit (apBlockMatrix 0 dt 0 L0 Lne LTe) := isUnit_apBlockMatrix_zero_lam dt 0 LTe hL0 hLne
/-- Unconditional well-posedness of `apBlockMatrix` on the `Nx × Ny` staggered mesh. -/
theorem isUnit_apBlockMatrix_staggered {Nx Ny : ℕ} {dy Te εMe : ℝ} (lam dt : ℝ)
    {neFace : Fin Nx × Fin Ny → ℝ} (hdy : dy ≠ 0) (hTe : 0 ≤ Te) (hε : 0 ≤ εMe)
    (hne : ∀ p, 0 < neFace p) : IsUnit (apBlockMatrix lam dt εMe
      (negParallelLaplacianMatrix Nx Ny dy) (negWeightedParallelLaplacianMatrix Nx Ny dy neFace)
      (negTempParallelLaplacianMatrix Nx Ny dy Te)) := by
  rw [negTempParallelLaplacianMatrix_eq_smul]
  exact isUnit_apBlockMatrix lam dt (posDef_negParallelLaplacianMatrix hdy)
    (posDef_negWeightedParallelLaplacianMatrix hdy hne) hTe hε

/-! ### 3. Quasi-Neutral Consistency, Boltzmann Equilibrium, and Bounded Parallel Momentum -/
/-- Exact charge-density residual identity `n_{e,h}^{k+1} - n_{i,h}^{k+1} = R_φ^h` at `λ = 0`. -/
theorem ap_quasineutral_charge_density_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {dt εMe : ℝ}
    {L0 Lne LTe : Matrix ι ι ℝ} {neNext κNext φNext niNext neTilde Rφ Rκ Rne : ι → ℝ}
    (h : apBlockMatrix 0 dt εMe L0 Lne LTe *ᵥ Matrix.vec3 neNext κNext φNext =
      apRhsVec dt niNext neTilde Rφ Rκ Rne) : neNext - niNext = Rφ :=
  sub_eq_of_eq_add' (by simpa using ((apBlockMatrix_mulVec_vec3_eq_iff 0 dt εMe L0 Lne LTe
    neNext κNext φNext niNext neTilde Rφ Rκ Rne).mp h).1)
/-- Exact `ℓ^∞` charge-density estimate `‖n_{e,h}^{k+1} - n_{i,h}^{k+1}‖ = ‖R_φ^h‖` at `λ = 0`. -/
theorem norm_ap_quasineutral_charge_density {ι : Type*} [Fintype ι] [DecidableEq ι] {dt εMe : ℝ}
    {L0 Lne LTe : Matrix ι ι ℝ} {neNext κNext φNext niNext neTilde Rφ Rκ Rne : ι → ℝ}
    (h : apBlockMatrix 0 dt εMe L0 Lne LTe *ᵥ Matrix.vec3 neNext κNext φNext =
      apRhsVec dt niNext neTilde Rφ Rκ Rne) : ‖neNext - niNext‖ = ‖Rφ‖ := by
  rw [ap_quasineutral_charge_density_eq h]
private lemma staggeredDivY_extendZeroBottomFlux_lin {Nx Ny : ℕ} (dy a b : ℝ)
    (Q₁ Q₂ : Fin Nx × Fin Ny → ℝ) :
    staggeredDivY dy (extendZeroBottomFlux fun p ↦ a * Q₁ p + b * Q₂ p) =
      a • staggeredDivY dy (extendZeroBottomFlux Q₁) +
        b • staggeredDivY dy (extendZeroBottomFlux Q₂) := by
  ext p; simp only [staggeredDivY_extendZeroBottomFlux, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring
/-- Staggered divergence identity for the third block row of the parallel AP linear system. -/
theorem ap_staggered_force_balance_div_eq {Nx Ny : ℕ} (dy Te εMe : ℝ)
    (neFace neNext κNext φNext Rne : Fin Nx × Fin Ny → ℝ)
    (h3 : -(negTempParallelLaplacianMatrix Nx Ny dy Te *ᵥ neNext) +
        εMe • (negParallelLaplacianMatrix Nx Ny dy *ᵥ κNext) +
        negWeightedParallelLaplacianMatrix Nx Ny dy neFace *ᵥ φNext = Rne) :
    staggeredDivY dy (extendZeroBottomFlux fun p ↦ Te * staggeredActiveGradY dy neNext p -
      neFace p * staggeredActiveGradY dy φNext p -
      εMe * staggeredActiveGradY dy κNext p) = Rne := by
  let g := @staggeredActiveGradY Nx Ny dy
  simp only [negTempParallelLaplacianMatrix_eq_smul, smul_mulVec, negParallelLaplacianMatrix_mulVec,
    negWeightedParallelLaplacianMatrix_mulVec] at h3
  rw [show (fun p ↦ Te * g neNext p - neFace p * g φNext p - εMe * g κNext p) =
      fun p ↦ 1 * (Te * g neNext p + (-εMe) * g κNext p) + (-1) * (neFace p * g φNext p) by
    ext p; ring, staggeredDivY_extendZeroBottomFlux_lin, staggeredDivY_extendZeroBottomFlux_lin]
  ext p; have hp := congrFun h3 p
  simp only [g, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hp ⊢; linarith
/-- On the 2D staggered mesh with `0 < dy` and `R_{n_e}^h = 0`, the third AP row recovers
`AuxKappaGradEq`. -/
theorem ap_staggered_auxKappaGradEq_of_zero_residual {Nx Ny : ℕ} {dy : ℝ} (hdy : 0 < dy)
    (Te εMe : ℝ) (neFace neNext κNext φNext : Fin Nx × Fin Ny → ℝ)
    (h3 : -(negTempParallelLaplacianMatrix Nx Ny dy Te *ᵥ neNext) +
        εMe • (negParallelLaplacianMatrix Nx Ny dy *ᵥ κNext) +
        negWeightedParallelLaplacianMatrix Nx Ny dy neFace *ᵥ φNext = 0) :
    AuxKappaGradEq εMe Te (staggeredActiveGradY dy κNext)
      (staggeredActiveGradY dy neNext) neFace (staggeredActiveGradY dy φNext) := fun ⟨i, j⟩ ↦ by
  have htel := apply_eq_dy_mul_sum_staggeredDivY_extendZeroBottomFlux hdy.ne'
    (fun p ↦ Te * staggeredActiveGradY dy neNext p -
      neFace p * staggeredActiveGradY dy φNext p - εMe * staggeredActiveGradY dy κNext p) i j
  rw [ap_staggered_force_balance_div_eq dy Te εMe neFace neNext κNext φNext 0 h3] at htel
  simp only [Pi.zero_apply, Finset.sum_const_zero, mul_zero] at htel; linarith
/-- Finite-`ε_{M,e}` `ℓ^∞` Boltzmann-defect bound on the `Nx × Ny` staggered mesh. -/
theorem norm_ap_staggered_force_balance_le {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] {dy : ℝ}
    (hdy : 0 < dy) (Te εMe : ℝ) (neFace neNext κNext φNext Rne : Fin Nx × Fin Ny → ℝ)
    (h3 : -(negTempParallelLaplacianMatrix Nx Ny dy Te *ᵥ neNext) +
        εMe • (negParallelLaplacianMatrix Nx Ny dy *ᵥ κNext) +
        negWeightedParallelLaplacianMatrix Nx Ny dy neFace *ᵥ φNext = Rne) :
    ‖fun p ↦ neFace p * staggeredActiveGradY dy φNext p - Te * staggeredActiveGradY dy neNext p‖ ≤
      (Ny : ℝ) * dy * ‖Rne‖ + |εMe| * ‖staggeredActiveGradY dy κNext‖ := by
  let g := @staggeredActiveGradY Nx Ny dy
  let D : Fin Nx × Fin Ny → ℝ := fun p ↦ Te * g neNext p - neFace p * g φNext p - εMe * g κNext p
  have hD := ap_staggered_force_balance_div_eq dy Te εMe neFace neNext κNext φNext Rne h3 ▸
    norm_le_ny_mul_dy_mul_norm_staggeredDivY hdy D
  rw [show (fun p ↦ neFace p * g φNext p - Te * g neNext p) = -(D + εMe • g κNext) by
    ext p; simp only [D, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring, norm_neg]
  exact (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs]; linarith)
/-- Staggered divergence identity for the AP Boltzmann flux residual at `εMe = 0`. -/
theorem ap_boltzmann_staggered_div_eq {Nx Ny : ℕ} (dy Te : ℝ)
    (neFace neNext φNext Rne : Fin Nx × Fin Ny → ℝ)
    (h3 : -(negTempParallelLaplacianMatrix Nx Ny dy Te *ᵥ neNext) +
        negWeightedParallelLaplacianMatrix Nx Ny dy neFace *ᵥ φNext = Rne) :
    staggeredDivY dy (extendZeroBottomFlux fun p ↦ neFace p * staggeredActiveGradY dy φNext p -
      Te * staggeredActiveGradY dy neNext p) = -Rne := by
  let g := @staggeredActiveGradY Nx Ny dy
  have hdiv := ap_staggered_force_balance_div_eq dy Te 0 neFace neNext 0 φNext Rne
    (by simpa using h3)
  rw [show (fun p ↦ neFace p * g φNext p - Te * g neNext p) = fun p ↦ (-1 : ℝ) *
      (Te * g neNext p - neFace p * g φNext p - 0 * g 0 p) + 0 * 0 by ext p; ring,
    staggeredDivY_extendZeroBottomFlux_lin, hdiv]; ext p; simp
/-- Discrete Boltzmann equilibrium `ℓ^∞` bound `(Ny : ℝ) * dy * ‖Rne‖` for AP at `εMe = 0`. -/
theorem norm_ap_boltzmann_staggered_le {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] {dy : ℝ} (hdy : 0 < dy)
    (Te lam dt : ℝ) (neFace neNext κNext φNext niNext neTilde Rφ Rκ Rne : Fin Nx × Fin Ny → ℝ)
    (h : apBlockMatrix lam dt 0 (negParallelLaplacianMatrix Nx Ny dy)
        (negWeightedParallelLaplacianMatrix Nx Ny dy neFace)
        (negTempParallelLaplacianMatrix Nx Ny dy Te) *ᵥ Matrix.vec3 neNext κNext φNext =
      apRhsVec dt niNext neTilde Rφ Rκ Rne) :
    ‖fun p ↦ neFace p * staggeredActiveGradY dy φNext p - Te * staggeredActiveGradY dy neNext p‖ ≤
      (Ny : ℝ) * dy * ‖Rne‖ :=
  (norm_ap_staggered_force_balance_le hdy Te 0 neFace neNext κNext φNext Rne
    ((apBlockMatrix_mulVec_vec3_eq_iff lam dt 0 _ _ _ neNext κNext φNext niNext neTilde
      Rφ Rκ Rne).mp h).2.2).trans_eq (by simp)
/-- Exact 3-block AP solution operator `u = (apBlockMatrix ...)⁻¹ *ᵥ b`. -/
noncomputable def apSolve {ι : Type*} [Fintype ι] [DecidableEq ι] (lam dt εMe : ℝ)
    (L0 Lne LTe : Matrix ι ι ℝ) (b : (ι ⊕ ι) ⊕ ι → ℝ) : (ι ⊕ ι) ⊕ ι → ℝ :=
  (apBlockMatrix lam dt εMe L0 Lne LTe)⁻¹ *ᵥ b
/-- Extracted `κ_{e,h}^{k+1}` component of `apSolve`. -/
noncomputable def apKappaSol {ι : Type*} [Fintype ι] [DecidableEq ι] (lam dt εMe : ℝ)
    (L0 Lne LTe : Matrix ι ι ℝ) (b : (ι ⊕ ι) ⊕ ι → ℝ) : ι → ℝ :=
  fun i ↦ apSolve lam dt εMe L0 Lne LTe b (Sum.inl (Sum.inr i))
/-- Reconstructed AP parallel momentum associated with an arbitrary discrete gradient `gradOp`. -/
noncomputable def apMomentumSol {ι : Type*} [Fintype ι] [DecidableEq ι] (lam dt εMe : ℝ)
    (L0 Lne LTe gradOp : Matrix ι ι ℝ) (momTilde : ι → ℝ) (b : (ι ⊕ ι) ⊕ ι → ℝ) : ι → ℝ :=
  apParallelMomentumNext dt momTilde (gradOp *ᵥ apKappaSol lam dt εMe L0 Lne LTe b)
@[simp] theorem apMomentumSol_def {ι : Type*} [Fintype ι] [DecidableEq ι] (lam dt εMe : ℝ)
    (L0 Lne LTe gradOp : Matrix ι ι ℝ) (momTilde : ι → ℝ) (b : (ι ⊕ ι) ⊕ ι → ℝ) :
    apMomentumSol lam dt εMe L0 Lne LTe gradOp momTilde b =
      momTilde - dt • (gradOp *ᵥ apKappaSol lam dt εMe L0 Lne LTe b) := by rfl
/-- Whenever `apBlockMatrix` is invertible, `apSolve` solves the 3-block linear system. -/
theorem apBlockMatrix_mulVec_apSolve {ι : Type*} [Fintype ι] [DecidableEq ι] {lam dt εMe : ℝ}
    {L0 Lne LTe : Matrix ι ι ℝ} (hUnit : IsUnit (apBlockMatrix lam dt εMe L0 Lne LTe))
    (b : (ι ⊕ ι) ⊕ ι → ℝ) :
    apBlockMatrix lam dt εMe L0 Lne LTe *ᵥ apSolve lam dt εMe L0 Lne LTe b = b := by
  have hd := (apBlockMatrix lam dt εMe L0 Lne LTe).isUnit_iff_isUnit_det.mp hUnit
  rw [apSolve, mulVec_mulVec, Matrix.mul_nonsing_inv _ hd, one_mulVec]
/-- Explicit closed-form `apKappaSol` at `λ = 0`, independent of `ε_{M,e}`, `Lne`, `LTe`, `b_3`. -/
theorem apKappaSol_zero_lam_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (dt εMe : ℝ)
    {L0 Lne : Matrix ι ι ℝ} (LTe : Matrix ι ι ℝ) (hL0 : IsUnit L0) (hLne : IsUnit Lne)
    (b1 b2 b3 : ι → ℝ) : apKappaSol 0 dt εMe L0 Lne LTe (Matrix.vec3 b1 b2 b3) =
      L0⁻¹ *ᵥ (b2 - (dt ^ 2)⁻¹ • b1) := by
  let u := apSolve 0 dt εMe L0 Lne LTe (Matrix.vec3 b1 b2 b3)
  have hsol := apBlockMatrix_mulVec_apSolve
    ((isUnit_apBlockMatrix_zero_lam_iff dt εMe L0 Lne LTe).mpr ⟨hL0, hLne⟩) (Matrix.vec3 b1 b2 b3)
  rw [show apSolve 0 dt εMe L0 Lne LTe (Matrix.vec3 b1 b2 b3) = u from rfl,
    ← Matrix.vec3_surjective u, apBlockMatrix_mulVec_vec3, Matrix.vec3_ext_iff] at hsol
  rcases hsol with ⟨h1, h2, _⟩; simp only [zero_pow two_ne_zero, zero_smul, add_zero] at h1
  have hκ : L0 *ᵥ apKappaSol 0 dt εMe L0 Lne LTe (Matrix.vec3 b1 b2 b3) = b2 - (dt ^ 2)⁻¹ • b1 := by
    rw [h1] at h2; exact eq_sub_of_add_eq' h2
  rw [← hκ, mulVec_mulVec, Matrix.nonsing_inv_mul _ (L0.isUnit_iff_isUnit_det.mp hL0), one_mulVec]
/-- Closed-form AP parallel momentum at `λ = 0` (`apRhsVec`), independent of `ε_{M,e}` and `Rne`. -/
theorem apMomentumSol_zero_lam_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (dt εMe : ℝ)
    {L0 Lne : Matrix ι ι ℝ} (LTe gradOp : Matrix ι ι ℝ) (hL0 : L0.PosDef) (hLne : Lne.PosDef)
    (momTilde niNext neTilde Rφ Rκ Rne : ι → ℝ) :
    apMomentumSol 0 dt εMe L0 Lne LTe gradOp momTilde (apRhsVec dt niNext neTilde Rφ Rκ Rne) =
      momTilde - dt • (gradOp *ᵥ
        (L0⁻¹ *ᵥ (((dt ^ 2)⁻¹ • neTilde + Rκ) - (dt ^ 2)⁻¹ • (niNext + Rφ)))) := by
  rw [apMomentumSol_def, apRhsVec, apKappaSol_zero_lam_eq dt εMe LTe hL0.isUnit hLne.isUnit]
/-- At `λ = 0`, `‖apMomentumSol ...‖` is independent of both `ε_{M,e}` and `R_{n_e}^h`. -/
theorem norm_apMomentumSol_zero_lam_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (dt εMe : ℝ)
    {L0 Lne : Matrix ι ι ℝ} (LTe gradOp : Matrix ι ι ℝ) (hL0 : L0.PosDef) (hLne : Lne.PosDef)
    (momTilde niNext neTilde Rφ Rκ Rne : ι → ℝ) :
    ‖apMomentumSol 0 dt εMe L0 Lne LTe gradOp momTilde (apRhsVec dt niNext neTilde Rφ Rκ Rne)‖ =
      ‖momTilde - dt • (gradOp *ᵥ
        (L0⁻¹ *ᵥ (((dt ^ 2)⁻¹ • neTilde + Rκ) - (dt ^ 2)⁻¹ • (niNext + Rφ))))‖ := by
  rw [apMomentumSol_zero_lam_eq dt εMe LTe gradOp hL0 hLne]
private lemma continuous_apBlockMatrix_epsMach {ι : Type*} [DecidableEq ι] (lam dt : ℝ)
    (L0 Lne LTe : Matrix ι ι ℝ) : Continuous (fun εMe : ℝ ↦ apBlockMatrix lam dt εMe L0 Lne LTe) :=
  continuous_matrix fun p q ↦ by
    rcases p with ((i | i) | i) <;> rcases q with ((j | j) | j) <;>
      simp only [apBlockMatrix, Matrix.fromBlocks3_apply₁₁, Matrix.fromBlocks3_apply₁₂,
        Matrix.fromBlocks3_apply₁₃, Matrix.fromBlocks3_apply₂₁, Matrix.fromBlocks3_apply₂₂,
        Matrix.fromBlocks3_apply₂₃, Matrix.fromBlocks3_apply₃₁, Matrix.fromBlocks3_apply₃₂,
        Matrix.fromBlocks3_apply₃₃, Matrix.smul_apply, smul_eq_mul] <;> fun_prop
/-- Continuity of `apMomentumSol` at every `ε_{M,e} ≥ 0` for any discrete gradient `gradOp`. -/
theorem continuousAt_apMomentumSol {ι : Type*} [Fintype ι] [DecidableEq ι] (lam dt : ℝ)
    {Te ε₀ : ℝ} {L0 Lne : Matrix ι ι ℝ} (gradOp : Matrix ι ι ℝ) (hL0 : L0.PosDef)
    (hLne : Lne.PosDef) (hTe : 0 ≤ Te) (hε₀ : 0 ≤ ε₀) (momTilde : ι → ℝ) (b : (ι ⊕ ι) ⊕ ι → ℝ) :
    ContinuousAt (fun εMe ↦ apMomentumSol lam dt εMe L0 Lne (Te • L0) gradOp momTilde b) ε₀ := by
  let M := fun εMe ↦ apBlockMatrix lam dt εMe L0 Lne (Te • L0)
  have hdet := (M ε₀).isUnit_iff_isUnit_det.mp (isUnit_apBlockMatrix lam dt hL0 hLne hTe hε₀)
  have hInv : ContinuousAt (fun εMe ↦ (M εMe)⁻¹) ε₀ :=
    (continuousAt_matrix_inv (M ε₀)
      ((Ring.inverse_eq_inv' (G₀ := ℝ)) ▸ NormedField.continuousAt_inv.mpr hdet.ne_zero)).comp
      (continuous_apBlockMatrix_epsMach lam dt L0 Lne (Te • L0)).continuousAt
  have hκ : Continuous (fun A : Matrix ((ι ⊕ ι) ⊕ ι) ((ι ⊕ ι) ⊕ ι) ℝ ↦
      fun i : ι ↦ (A *ᵥ b) (Sum.inl (Sum.inr i))) :=
    continuous_pi fun i ↦ (continuous_apply (Sum.inl (Sum.inr i))).comp
      (continuous_id.matrix_mulVec continuous_const)
  have hf : Continuous fun A ↦ momTilde - dt • (gradOp *ᵥ fun i ↦ (A *ᵥ b) (Sum.inl (Sum.inr i))) :=
    continuous_const.sub ((continuous_const.matrix_mulVec hκ).const_smul dt)
  exact hf.continuousAt.comp hInv
/-- Drift-limit convergence of `apMomentumSol` as `ε_{M,e} → 0⁺` for any gradient `gradOp`. -/
theorem tendsto_apMomentumSol_drift_limit {ι : Type*} [Fintype ι] [DecidableEq ι] (lam dt : ℝ)
    {Te : ℝ} {L0 Lne : Matrix ι ι ℝ} (gradOp : Matrix ι ι ℝ) (hL0 : L0.PosDef) (hLne : Lne.PosDef)
    (hTe : 0 ≤ Te) (momTilde : ι → ℝ) (b : (ι ⊕ ι) ⊕ ι → ℝ) :
    Tendsto (fun εMe ↦ apMomentumSol lam dt εMe L0 Lne (Te • L0) gradOp momTilde b)
      (𝓝[≥] 0) (nhds (apMomentumSol lam dt 0 L0 Lne (Te • L0) gradOp momTilde b)) :=
  (continuousAt_apMomentumSol lam dt gradOp hL0 hLne hTe le_rfl momTilde b).tendsto.mono_left
    nhdsWithin_le_nhds
/-- Uniform `ℓ^∞` bound on `apMomentumSol` over `ε_{M,e} ∈ [0, ε₀]` for any gradient `gradOp`. -/
theorem exists_uniform_bound_apMomentumSol {ι : Type*} [Fintype ι] [DecidableEq ι] (lam dt ε0 : ℝ)
    {Te : ℝ} {L0 Lne : Matrix ι ι ℝ} (gradOp : Matrix ι ι ℝ) (hL0 : L0.PosDef) (hLne : Lne.PosDef)
    (hTe : 0 ≤ Te) (momTilde : ι → ℝ) (b : (ι ⊕ ι) ⊕ ι → ℝ) :
    ∃ M : ℝ, ∀ εMe ∈ Set.Icc 0 ε0,
      ‖apMomentumSol lam dt εMe L0 Lne (Te • L0) gradOp momTilde b‖ ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image (continuous_norm.comp_continuousOn fun εMe hε ↦
    (continuousAt_apMomentumSol lam dt gradOp hL0 hLne hTe hε.1 momTilde b).continuousWithinAt)
  exact ⟨M, fun εMe hε ↦ hM ⟨εMe, hε, rfl⟩⟩
/-! ### 4. Full Two-Species AP Formulation and Two-Step Post-Processing AP Scheme -/
/-- Coupled discrete equations of the two-species AP formulation for `(φ, n_e, κ_e, n_i, κ_i)`. -/
def TwoSpeciesAPSystemEq {ι : Type*} [Fintype ι] (lam dt Te Ti εMe εMi : ℝ)
    (LFull LPar LPerpMob_e LPerpPhi_e LParPhi_e LPerpMob_i LPerpPhi_i LParPhi_i : Matrix ι ι ℝ)
    (φNext neNext κeNext niNext κiNext Fφ Fne Fκe Fni Fκi : ι → ℝ) : Prop :=
  (lam ^ 2) • (LFull *ᵥ φNext) + neNext - niNext = Fφ ∧
    (dt ^ 2 / εMe) • (LPerpPhi_e *ᵥ φNext) + neNext +
      (Te * dt ^ 2 / εMe) • (LPerpMob_e *ᵥ neNext) + (dt ^ 2) • (LPar *ᵥ κeNext) = Fne ∧
    LParPhi_e *ᵥ φNext - (Te • LPar) *ᵥ neNext + (εMe • LPar) *ᵥ κeNext = Fκe ∧
    (dt ^ 2 / εMi) • (LPerpPhi_i *ᵥ φNext) + niNext +
      (Ti * dt ^ 2 / εMi) • (LPerpMob_i *ᵥ niNext) + (dt ^ 2) • (LPar *ᵥ κiNext) = Fni ∧
    LParPhi_i *ᵥ φNext - (Ti • LPar) *ᵥ niNext + (εMi • LPar) *ᵥ κiNext = Fκi
/-- Five-block linear operator action associated with `TwoSpeciesAPSystemEq`. -/
noncomputable def twoSpeciesAPApply {ι : Type*} [Fintype ι] (lam dt Te Ti εMe εMi : ℝ)
    (LFull LPar LPerpMob_e LPerpPhi_e LParPhi_e LPerpMob_i LPerpPhi_i LParPhi_i : Matrix ι ι ℝ)
    (φNext neNext κeNext niNext κiNext : ι → ℝ) :
    (ι → ℝ) × (ι → ℝ) × (ι → ℝ) × (ι → ℝ) × (ι → ℝ) :=
  ((lam ^ 2) • (LFull *ᵥ φNext) + neNext - niNext,
   (dt ^ 2 / εMe) • (LPerpPhi_e *ᵥ φNext) + neNext +
     (Te * dt ^ 2 / εMe) • (LPerpMob_e *ᵥ neNext) + (dt ^ 2) • (LPar *ᵥ κeNext),
   LParPhi_e *ᵥ φNext - (Te • LPar) *ᵥ neNext + (εMe • LPar) *ᵥ κeNext,
   (dt ^ 2 / εMi) • (LPerpPhi_i *ᵥ φNext) + niNext +
     (Ti * dt ^ 2 / εMi) • (LPerpMob_i *ᵥ niNext) + (dt ^ 2) • (LPar *ᵥ κiNext),
   LParPhi_i *ᵥ φNext - (Ti • LPar) *ᵥ niNext + (εMi • LPar) *ᵥ κiNext)
/-- Perpendicular electron momentum update under mobility matrix `APerp`, predictor `momPerpTilde`,
perpendicular density gradient `gradPerpNe`, and perpendicular electric field `EPerp`. -/
noncomputable def apPerpMomentumNext {ι : Type*} (dt εMe Te : ℝ) (APerp : Matrix (Fin 2) (Fin 2) ℝ)
    (nePrev : ι → ℝ) (momPerpTilde gradPerpNe EPerp : ι → Fin 2 → ℝ) (p : ι) : Fin 2 → ℝ :=
  APerp *ᵥ (momPerpTilde p - (dt / εMe) • (Te • gradPerpNe p + nePrev p • EPerp p))
/-- Perpendicular `(x, z)` projection of the 3D implicit Lorentz step equals `apPerpMomentumNext`
when `ε_{Ω,e} ≠ 0`. -/
theorem perpComp_eq_apPerpMomentumNext_of_lorentz_step {ι : Type*} {dt εΩe : ℝ} (hε : εΩe ≠ 0)
    (εMe Te : ℝ) (nePrev : ι → ℝ) (qNext momTilde gradNe E : ι → Fin 3 → ℝ) (p : ι)
    (hstep : qNext p + (dt / εΩe) • (qNext p ⨯₃ alignedB) =
      momTilde p - (dt / εMe) • (Te • gradNe p + nePrev p • E p)) :
    perpComp (qNext p) = apPerpMomentumNext dt εMe Te (perpMobilityMatrix dt εΩe) nePrev
      (fun q ↦ perpComp (momTilde q)) (fun q ↦ perpComp (gradNe q)) (fun q ↦ perpComp (E q)) p := by
  rw [(electron_momentum_step_iff hε _ _).mp hstep, perpComp_electronMobilityMatrix_mulVec,
    apPerpMomentumNext]
  congr 1; ext i; fin_cases i <;> simp
/-- Under scaled cyclotron parameter `ε_{Ω,e} = r * ε_{M,e}` with `dt ≠ 0` and `nePrev p ≠ 0`,
`apPerpMomentumNext` converges as `ε_{M,e} → 0` (`𝓝[≠] 0`) to the perpendicular component of
`nePrev p • electronPerpDrift`. -/
theorem tendsto_apPerpMomentumNext_drift {ι : Type*} {dt : ℝ} (hdt : dt ≠ 0) (r Te : ℝ)
    {nePrev : ι → ℝ} (momPerpTilde gradPerpNe EPerp : ι → Fin 2 → ℝ) {p : ι}
    (hne : nePrev p ≠ 0) :
    Tendsto (fun εMe : ℝ ↦ apPerpMomentumNext dt εMe Te (perpMobilityMatrix dt (r * εMe))
        nePrev momPerpTilde gradPerpNe EPerp p) (𝓝[≠] 0)
      (nhds (perpComp (nePrev p • electronPerpDrift r 1 (nePrev p) 1
        ![Te * gradPerpNe p 0, 0, Te * gradPerpNe p 1] ![EPerp p 0, 0, EPerp p 1] alignedB))) := by
  rw [tendsto_pi_nhds]; intro i
  let F : Fin 2 → ℝ := Te • gradPerpNe p + nePrev p • EPerp p
  have hd0 : (r * 0) ^ 2 + dt ^ 2 ≠ 0 := by simp [pow_ne_zero 2 hdt]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
  · let num0 : ℝ → ℝ := fun εMe ↦ (r * εMe) ^ 2 * momPerpTilde p 0 - dt * r ^ 2 * εMe * F 0 +
      dt * r * εMe * momPerpTilde p 1 - dt ^ 2 * r * F 1
    have hlim : perpComp (nePrev p • electronPerpDrift r 1 (nePrev p) 1
        ![Te * gradPerpNe p 0, 0, Te * gradPerpNe p 1] ![EPerp p 0, 0, EPerp p 1] alignedB) 0 =
        num0 0 / ((r * 0) ^ 2 + dt ^ 2) := by
      simp only [num0, perpComp_zero, Pi.smul_apply, smul_eq_mul, electronPerpDrift_alignedB_zero,
        F, Pi.add_apply, Matrix.cons_val]
      field_simp; ring
    rw [hlim]
    refine ((ContinuousAt.div (f := num0) (g := fun εMe : ℝ ↦ (r * εMe) ^ 2 + dt ^ 2)
      (by dsimp [num0]; fun_prop) (by fun_prop) hd0).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with εMe (hε : εMe ≠ 0)
    have hden : (r * εMe) ^ 2 + dt ^ 2 ≠ 0 :=
      (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hdt)).ne'
    simp only [num0, Pi.div_apply, apPerpMomentumNext, perpMobilityMatrix_mulVec_zero, F,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp; ring
  · let num1 : ℝ → ℝ := fun εMe ↦ -(dt * r * εMe) * momPerpTilde p 0 + dt ^ 2 * r * F 0 +
      (r * εMe) ^ 2 * momPerpTilde p 1 - dt * r ^ 2 * εMe * F 1
    have hlim : perpComp (nePrev p • electronPerpDrift r 1 (nePrev p) 1
        ![Te * gradPerpNe p 0, 0, Te * gradPerpNe p 1] ![EPerp p 0, 0, EPerp p 1] alignedB) 1 =
        num1 0 / ((r * 0) ^ 2 + dt ^ 2) := by
      simp only [num1, perpComp_one, Pi.smul_apply, smul_eq_mul, electronPerpDrift_alignedB_two,
        F, Pi.add_apply, Matrix.cons_val_zero]
      field_simp; ring
    rw [hlim]
    refine ((ContinuousAt.div (f := num1) (g := fun εMe : ℝ ↦ (r * εMe) ^ 2 + dt ^ 2)
      (by dsimp [num1]; fun_prop) (by fun_prop) hd0).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with εMe (hε : εMe ≠ 0)
    have hden : (r * εMe) ^ 2 + dt ^ 2 ≠ 0 :=
      (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hdt)).ne'
    simp only [num1, Pi.div_apply, apPerpMomentumNext, perpMobilityMatrix_mulVec_one, F,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp; ring
/-- Equivalence between `twoSpeciesAPApply` and `TwoSpeciesAPSystemEq`. -/
theorem twoSpeciesAPApply_eq_iff {ι : Type*} [Fintype ι] (lam dt Te Ti εMe εMi : ℝ)
    (LFull LPar LPerpMob_e LPerpPhi_e LParPhi_e LPerpMob_i LPerpPhi_i LParPhi_i : Matrix ι ι ℝ)
    (φNext neNext κeNext niNext κiNext Fφ Fne Fκe Fni Fκi : ι → ℝ) :
    twoSpeciesAPApply lam dt Te Ti εMe εMi LFull LPar LPerpMob_e LPerpPhi_e LParPhi_e
        LPerpMob_i LPerpPhi_i LParPhi_i φNext neNext κeNext niNext κiNext =
      (Fφ, Fne, Fκe, Fni, Fκi) ↔
      TwoSpeciesAPSystemEq lam dt Te Ti εMe εMi LFull LPar LPerpMob_e LPerpPhi_e LParPhi_e
        LPerpMob_i LPerpPhi_i LParPhi_i φNext neNext κeNext niNext κiNext Fφ Fne Fκe Fni Fκi := by
  simp only [twoSpeciesAPApply, TwoSpeciesAPSystemEq, Prod.mk.injEq]
/-- For vanishing perpendicular electron operators, `LFull = LPar`, and `dt ≠ 0`, the electron
subsystem of `TwoSpeciesAPSystemEq` reduces identically to `apBlockMatrix`. -/
theorem twoSpeciesAP_reduces_to_apBlockMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ℝ) {dt : ℝ} (hdt : dt ≠ 0) (Te Ti εMe εMi : ℝ)
    (LPar LParPhi_e LPerpMob_i LPerpPhi_i LParPhi_i : Matrix ι ι ℝ)
    (φNext neNext κeNext niNext κiNext neTilde Fni Fκi : ι → ℝ) :
    TwoSpeciesAPSystemEq lam dt Te Ti εMe εMi LPar LPar 0 0 LParPhi_e
        LPerpMob_i LPerpPhi_i LParPhi_i φNext neNext κeNext niNext κiNext 0 neTilde 0 Fni Fκi ↔
      apBlockMatrix lam dt εMe LPar LParPhi_e (Te • LPar) *ᵥ Matrix.vec3 neNext κeNext φNext =
        apRhsVec dt niNext neTilde 0 0 0 ∧
      (dt ^ 2 / εMi) • (LPerpPhi_i *ᵥ φNext) + niNext +
        (Ti * dt ^ 2 / εMi) • (LPerpMob_i *ᵥ niNext) + (dt ^ 2) • (LPar *ᵥ κiNext) = Fni ∧
      LParPhi_i *ᵥ φNext - (Ti • LPar) *ᵥ niNext + (εMi • LPar) *ᵥ κiNext = Fκi := by
  have hdt2 : dt ^ 2 ≠ 0 := pow_ne_zero 2 hdt
  rw [TwoSpeciesAPSystemEq, apBlockMatrix_mulVec_vec3_eq_iff, and_assoc, and_assoc]
  simp only [zero_mulVec, smul_zero, zero_add, add_zero]
  refine and_congr (by rw [add_comm _ neNext, sub_eq_zero]) (and_congr ?_ (and_congr ?_ Iff.rfl))
  · constructor <;> intro h <;> ext i <;> have hi := congrFun h i <;>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    · rw [← hi]; field_simp
    · rw [show neNext i + dt ^ 2 * (LPar *ᵥ κeNext) i =
        dt ^ 2 * ((dt ^ 2)⁻¹ * neNext i + (LPar *ᵥ κeNext) i) by field_simp, hi]; field_simp
  · simp only [smul_mulVec]; exact ⟨fun h ↦ by rw [← h]; abel, fun h ↦ by rw [← h]; abel⟩
/-- Under explicit ion electric force (`LPerpPhi_i = LParPhi_i = 0`), ions decouple. -/
theorem twoSpeciesAPApply_ion_decoupled {ι : Type*} [Fintype ι] (lam dt Te Ti εMe εMi : ℝ)
    (LFull LPar LPerpMob_e LPerpPhi_e LParPhi_e LPerpMob_i : Matrix ι ι ℝ)
    (φ₁ ne₁ κe₁ φ₂ ne₂ κe₂ niNext κiNext : ι → ℝ) :
    (twoSpeciesAPApply lam dt Te Ti εMe εMi LFull LPar LPerpMob_e LPerpPhi_e LParPhi_e
        LPerpMob_i 0 0 φ₁ ne₁ κe₁ niNext κiNext).2.2.2 =
      (twoSpeciesAPApply lam dt Te Ti εMe εMi LFull LPar LPerpMob_e LPerpPhi_e LParPhi_e
        LPerpMob_i 0 0 φ₂ ne₂ κe₂ niNext κiNext).2.2.2 := by simp [twoSpeciesAPApply]
private lemma sum_elim_eq_iff {α β γ : Type*} {f₁ f₂ : α → γ} {g₁ g₂ : β → γ} :
    Sum.elim f₁ g₁ = Sum.elim f₂ g₂ ↔ f₁ = f₂ ∧ g₁ = g₂ :=
  ⟨fun h ↦ ⟨funext fun i ↦ congrFun h (Sum.inl i), funext fun j ↦ congrFun h (Sum.inr j)⟩,
   fun ⟨hf, hg⟩ ↦ by rw [hf, hg]⟩
/-- Repaired Step-1 `2 × 2` block matrix for `(n_{e,h}^{k+1}, φ_h^{k+1})` in two-step AP. -/
noncomputable def twoStepAPMatrix {ι : Type*} [DecidableEq ι] (lam dt εMe : ℝ)
    (L0 Lne LTe : Matrix ι ι ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks 1 (lam ^ 2 • L0) (-(εMe / dt ^ 2) • 1 - LTe) Lne
/-- Equivalence between `apBlockMatrix` and the two-step post-processing AP formulation. -/
theorem twoStepAP_iff_apBlockMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam dt εMe : ℝ) (L0 Lne LTe : Matrix ι ι ℝ) (neNext κNext φNext niNext neTilde : ι → ℝ) :
    apBlockMatrix lam dt εMe L0 Lne LTe *ᵥ Matrix.vec3 neNext κNext φNext =
        apRhsVec dt niNext neTilde 0 0 0 ↔
      twoStepAPMatrix lam dt εMe L0 Lne LTe *ᵥ Sum.elim neNext φNext =
        Sum.elim niNext (-(εMe / dt ^ 2) • neTilde) ∧
      L0 *ᵥ κNext = (dt ^ 2)⁻¹ • (neTilde - neNext) := by
  rw [apBlockMatrix_mulVec_vec3_eq_iff, twoStepAPMatrix, Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, add_zero, one_mulVec, smul_mulVec, sub_mulVec,
    neg_mulVec, neg_smul, sum_elim_eq_iff]
  have hκ_iff : (dt ^ 2)⁻¹ • neNext + L0 *ᵥ κNext = (dt ^ 2)⁻¹ • neTilde ↔
      L0 *ᵥ κNext = (dt ^ 2)⁻¹ • (neTilde - neNext) := by
    rw [smul_sub]; exact ⟨eq_sub_of_add_eq', fun h ↦ by rw [h, add_sub_cancel]⟩
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, ?_⟩, hκ_iff.mp h2⟩, fun ⟨⟨h1, h2⟩, hκ⟩ ↦ ⟨h1, hκ_iff.mpr hκ, ?_⟩⟩
  · have hκ := hκ_iff.mp h2; ext i; have hi := congrFun h3 i; have hκi := congrFun hκ i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul,
      div_eq_mul_inv] at hi hκi ⊢; rw [hκi] at hi; nlinarith
  · ext i; have hi := congrFun h2 i; have hκi := congrFun hκ i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul,
      div_eq_mul_inv] at hi hκi ⊢; rw [hκi]; nlinarith
/-- Uniform invertibility of `twoStepAPMatrix` across all regimes when `L0` and `Lne` are SPD. -/
theorem isUnit_twoStepAPMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (lam dt : ℝ) {εMe Te : ℝ}
    {L0 Lne : Matrix ι ι ℝ} (hL0 : L0.PosDef) (hLne : Lne.PosDef) (hTe : 0 ≤ Te) (hε : 0 ≤ εMe) :
    IsUnit (twoStepAPMatrix lam dt εMe L0 Lne (Te • L0)) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]; intro u v huv
  have hdiff := sub_eq_zero.mpr huv; rw [← mulVec_sub] at hdiff
  let ne := fun i ↦ (u - v) (Sum.inl i); let φ := fun i ↦ (u - v) (Sum.inr i)
  have huv_el : Sum.elim ne φ = u - v := by ext (i | i) <;> rfl
  let κ := L0⁻¹ *ᵥ (-(dt ^ 2)⁻¹ • ne)
  have hκ : L0 *ᵥ κ = (dt ^ 2)⁻¹ • ((0 : ι → ℝ) - ne) := by
    simp only [κ, zero_sub, neg_smul, smul_neg, mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (L0.isUnit_iff_isUnit_det.mp hL0.isUnit), one_mulVec]
  have hstep : twoStepAPMatrix lam dt εMe L0 Lne (Te • L0) *ᵥ Sum.elim ne φ =
      Sum.elim (0 : ι → ℝ) (-(εMe / dt ^ 2) • (0 : ι → ℝ)) := by
    rw [huv_el, hdiff]; ext (i | i) <;> simp
  have hap := (twoStepAP_iff_apBlockMatrix lam dt εMe L0 Lne (Te • L0) ne κ φ 0 0).mpr ⟨hstep, hκ⟩
  simp only [apRhsVec, add_zero, smul_zero, Matrix.vec3_zero] at hap
  have h0 := apBlockMatrix_mulVec_injective lam dt hL0 hLne hTe hε (hap.trans (mulVec_zero _).symm)
  rcases Matrix.vec3_eq_zero_iff.mp h0 with ⟨hne, _, hφ⟩
  exact sub_eq_zero.mp (by rw [← huv_el, hne, hφ]; ext (i | i) <;> rfl)
/-- Step-1 `2 × 2` block matrix with positive `+(εMe / dt²) • 1 - LTe` lower-left coupling. -/
noncomputable def twoStepAPPrintedMatrix {ι : Type*} [DecidableEq ι] (lam dt εMe : ℝ)
    (L0 Lne LTe : Matrix ι ι ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks 1 (lam ^ 2 • L0) ((εMe / dt ^ 2) • 1 - LTe) Lne
/-- For `dt ≠ 0`, `ε_{M,e} ≠ 0`, `neNext ≠ neTilde`, `twoStepAPPrintedMatrix` disagrees with AP. -/
theorem twoStepAPPrinted_ne_of_apBlockMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ℝ) {dt εMe : ℝ} (hdt : dt ≠ 0) (hε : εMe ≠ 0) (L0 Lne LTe : Matrix ι ι ℝ)
    {neNext κNext φNext niNext neTilde : ι → ℝ} (hne : neNext ≠ neTilde)
    (hap : apBlockMatrix lam dt εMe L0 Lne LTe *ᵥ Matrix.vec3 neNext κNext φNext =
      apRhsVec dt niNext neTilde 0 0 0) :
    twoStepAPPrintedMatrix lam dt εMe L0 Lne LTe *ᵥ Sum.elim neNext φNext ≠
      Sum.elim niNext ((εMe / dt ^ 2) • neTilde) := fun hprint ↦ by
  have hrep := ((twoStepAP_iff_apBlockMatrix lam dt εMe L0 Lne LTe
    neNext κNext φNext niNext neTilde).mp hap).1
  simp only [twoStepAPMatrix, twoStepAPPrintedMatrix, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl,
    Sum.elim_comp_inr, sum_elim_eq_iff] at hrep hprint
  refine hne (funext fun i ↦ ?_); have hri := congrFun hrep.2 i; have hpi := congrFun hprint.2 i
  simp only [sub_mulVec, neg_mulVec, smul_mulVec, one_mulVec, neg_smul, Pi.add_apply, Pi.sub_apply,
    Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hri hpi
  have hdiff : 2 * ((εMe / dt ^ 2) * (neNext i - neTilde i)) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left two_ne_zero))
    |>.resolve_left (div_ne_zero hε (pow_ne_zero 2 hdt)))
private lemma negParallelLaplacianMatrix_one_two_mulVec (ψ : Fin 1 × Fin 2 → ℝ) :
    (negParallelLaplacianMatrix 1 2 1 *ᵥ ψ) (0, 0) = ψ (0, 0) - ψ (0, 1) ∧
      (negParallelLaplacianMatrix 1 2 1 *ᵥ ψ) (0, 1) = -ψ (0, 0) + 2 * ψ (0, 1) := by
  refine ⟨?_, ?_⟩
  · change (negParallelLaplacianMatrix 1 2 1 *ᵥ ψ) (0, ⟨0, by omega⟩) =
      ψ (0, ⟨0, by omega⟩) - ψ (0, ⟨1, by omega⟩)
    rw [negParallelLaplacianMatrix_mulVec, Pi.neg_apply, staggeredDivY_extendZeroBottomFlux]
    simp only [dite_true, staggeredActiveGradY_apply, show (0 : ℕ) + 1 < 2 by omega]; ring
  · change (negParallelLaplacianMatrix 1 2 1 *ᵥ ψ) (0, ⟨1, by omega⟩) =
      -ψ (0, ⟨0, by omega⟩) + 2 * ψ (0, ⟨1, by omega⟩)
    rw [negParallelLaplacianMatrix_mulVec, Pi.neg_apply, staggeredDivY_extendZeroBottomFlux]
    simp only [Nat.one_ne_zero, dite_false, staggeredActiveGradY_apply, show ¬ (1 + 1 < 2) by omega,
      show (1 - 1 : ℕ) + 1 < 2 by omega, dite_true, div_one]; ring
/-- Multi-cell staggered-grid counterexample (`Nx = 1, Ny = 2, dy = dt = Te = neFace = lam = 1`)
where `twoStepAPPrintedMatrix` is singular at `ε_{M,e} = (5 - √5) / 2 > 0` and disagrees with AP. -/
theorem not_equivalent_and_not_isUnit_twoStepAPPrinted :
    let L0 := negParallelLaplacianMatrix 1 2 1; let LTe := negTempParallelLaplacianMatrix 1 2 1 1
    let Lne := negWeightedParallelLaplacianMatrix 1 2 1 (fun _ ↦ (1 : ℝ))
    ∃ εMe : ℝ, 0 < εMe ∧ ¬ IsUnit (twoStepAPPrintedMatrix 1 1 εMe L0 Lne LTe) ∧
      (twoStepAPPrintedMatrix 1 1 εMe L0 Lne LTe).det = 0 ∧
      let u := apSolve 1 1 εMe L0 Lne LTe (apRhsVec 1 0 (fun _ ↦ 1) 0 0 0)
      let neNext := fun p ↦ u (Sum.inl (Sum.inl p)); let φNext := fun p ↦ u (Sum.inr p)
      apBlockMatrix 1 1 εMe L0 Lne LTe *ᵥ u = apRhsVec 1 0 (fun _ ↦ 1) 0 0 0 ∧
        twoStepAPPrintedMatrix 1 1 εMe L0 Lne LTe *ᵥ Sum.elim neNext φNext ≠
          Sum.elim (0 : Fin 1 × Fin 2 → ℝ) ((εMe / 1 ^ 2) • fun _ ↦ (1 : ℝ)) := by
  intro L0 LTe Lne
  have hLne : Lne = L0 := Matrix.mulVec_injective (funext fun ψ ↦ by simp [Lne, L0])
  have hLTe1 : LTe = (1 : ℝ) • L0 := negTempParallelLaplacianMatrix_eq_smul 1 2 1 1
  have hLTe : LTe = L0 := hLTe1.trans (one_smul _ _)
  let μ : ℝ := (3 - Real.sqrt 5) / 2; let εMe : ℝ := 1 + μ
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hμ_quad : μ ^ 2 - 3 * μ + 1 = 0 := by dsimp [μ]; nlinarith [hsq5]
  have hε_pos : 0 < εMe := by dsimp [εMe, μ]; nlinarith [Real.sqrt_nonneg 5, hsq5]
  let φ0 : Fin 1 × Fin 2 → ℝ := fun p ↦ if p.2 = 0 then 1 else 1 - μ
  have hL0φ0 : L0 *ᵥ φ0 = μ • φ0 := by
    have ⟨hc0, hc1⟩ := negParallelLaplacianMatrix_one_two_mulVec φ0
    ext ⟨i, j⟩; fin_cases i; fin_cases j <;> dsimp [L0]
    · rw [hc0]; simp [φ0]
    · rw [hc1, show φ0 (0, 0) = 1 from rfl, show φ0 (0, 1) = 1 - μ by simp [φ0]]; nlinarith
  let ne0 : Fin 1 × Fin 2 → ℝ := -(μ • φ0)
  have hker : twoStepAPPrintedMatrix 1 1 εMe L0 Lne LTe *ᵥ Sum.elim ne0 φ0 = 0 := by
    rw [hLne, hLTe, twoStepAPPrintedMatrix, Matrix.fromBlocks_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, one_pow, one_smul, div_one, one_mulVec,
      sub_mulVec, smul_mulVec]
    have hb2 : (εMe • ne0 - L0 *ᵥ ne0) + L0 *ᵥ φ0 = 0 := by
      rw [show L0 *ᵥ ne0 = -(μ • (μ • φ0)) by simp [ne0, mulVec_neg, mulVec_smul, hL0φ0], hL0φ0]
      ext p; simp only [ne0, εMe, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply,
        Pi.zero_apply, smul_eq_mul]; ring
    rw [show ne0 + L0 *ᵥ φ0 = 0 by simp [ne0, hL0φ0], hb2]; ext (p | p) <;> rfl
  have hnot_unit : ¬ IsUnit (twoStepAPPrintedMatrix 1 1 εMe L0 Lne LTe) := fun hu ↦ by
    have h0 := congrFun (Matrix.mulVec_injective_of_isUnit hu (hker.trans (mulVec_zero _).symm))
      (Sum.inr (0, 0)); simp [φ0] at h0
  have hdet0 : (twoStepAPPrintedMatrix 1 1 εMe L0 Lne LTe).det = 0 := by
    by_contra hne0; exact hnot_unit ((twoStepAPPrintedMatrix 1 1 εMe L0 Lne LTe)
      |>.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hne0))
  have hL0_pos : L0.PosDef := posDef_negParallelLaplacianMatrix one_ne_zero
  have hUnitAP : IsUnit (apBlockMatrix 1 1 εMe L0 Lne LTe) := by
    rw [hLne, hLTe1]; exact isUnit_apBlockMatrix 1 1 hL0_pos hL0_pos zero_le_one hε_pos.le
  let b := @apRhsVec (Fin 1 × Fin 2) 1 0 (fun _ ↦ 1) 0 0 0; let u := apSolve 1 1 εMe L0 Lne LTe b
  have hap : apBlockMatrix 1 1 εMe L0 Lne LTe *ᵥ u = b := apBlockMatrix_mulVec_apSolve hUnitAP b
  let neNext := fun p ↦ u (Sum.inl (Sum.inl p)); let κNext := fun p ↦ u (Sum.inl (Sum.inr p))
  let φNext := fun p ↦ u (Sum.inr p)
  have hap_vec : apBlockMatrix 1 1 εMe L0 Lne LTe *ᵥ Matrix.vec3 neNext κNext φNext = b :=
    Matrix.vec3_surjective u ▸ hap
  have hne_tilde : neNext ≠ fun _ ↦ (1 : ℝ) := fun heq ↦ by
    rcases (apBlockMatrix_mulVec_vec3_eq_iff 1 1 εMe L0 Lne LTe
      neNext κNext φNext 0 (fun _ ↦ 1) 0 0 0).mp hap_vec with ⟨h1, h2, h3⟩
    rw [heq] at h1 h2 h3; rw [hLne, hLTe] at h3
    simp only [one_pow, one_smul, inv_one, add_zero] at h1 h2
    have hL0κ : L0 *ᵥ κNext = 0 := funext fun p ↦ by
      have hp := congrFun h2 p; simp only [Pi.add_apply] at hp; simp only [Pi.zero_apply]; linarith
    rw [eq_neg_of_add_eq_zero_right h1, hL0κ, smul_zero, add_zero] at h3
    have h00 := congrFun h3 (0, 0); simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at h00
    dsimp [L0] at h00; linarith [(negParallelLaplacianMatrix_one_two_mulVec (fun _ ↦ (1 : ℝ))).1]
  exact ⟨εMe, hε_pos, hnot_unit, hdet0, hap,
    twoStepAPPrinted_ne_of_apBlockMatrix 1 one_ne_zero hε_pos.ne' L0 Lne LTe hne_tilde hap_vec⟩

attribute [nolint defsWithUnderscore]
  AuxKappaGradEq apBlockMatrix apRhsVec apParallelMomentumNext apEliminatedPhiMatrix apSolve
  apKappaSol apMomentumSol TwoSpeciesAPSystemEq twoSpeciesAPApply apPerpMomentumNext
  twoStepAPMatrix twoStepAPPrintedMatrix
end Papers.arxiv_2502_19436
