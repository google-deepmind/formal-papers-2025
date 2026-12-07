module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anant A. Joshi, Saviz Mowlavi, Mouhacine
   Benosman, "A Dual Ensemble Kalman Filter Approach to Robust Control of Nonlinear Systems: An
   Application to Partial Differential Equations", arXiv:2508.21684,
   https://arxiv.org/abs/2508.21684v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Filtering.EnsembleFilter
public import Papers.arxiv_2508_21684.Helpers

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Forced PDE Discretization, DMDc Projection, and Dual EnKF

Formalization of Section IV (forced PDE spatial discretization, `L²([0, L])` actuator basis energy
decomposition, matched input disturbance dissipation, DMDc orthogonal projection, Burgers
convection skew-symmetry, and viscous energy balance) and Appendix A (Dual EnKF empirical
centering, linear cross-covariance specialization, and sign-corrected Algorithm 2 Hamiltonian
minimizer recovery) of:
Anant A. Joshi, Saviz Mowlavi, and Mouhacine Benosman, *A Dual Ensemble Kalman Filter Approach to
Robust Control of Nonlinear Systems: An Application to Partial Differential Equations*,
`arXiv:2508.21684`.

## Main declarations

- Definitions: `l2EnergyOnInterval`, `actuatorBasisIndicator`,
  `discretizedControlInput`, `DiscretizedPDEModel`, `DiscretizedPDEModel.toMatchedControlAffine`,
  `IsDMDcProjection`, `dmdcEncode`, `dmdcDecode`, `linearEnKFGain`, `nonlinearEnKFCrossCov`.
- Forced PDE discretization and DMDc: `actuatorBasisIndicator_disjoint_support`,
  `l2EnergyOnInterval_discretizedControlInput`, `matched_control_disturbance_dissipation`,
  `dmdc_encode_decode`, `dmdc_orthogonal_decomposition`, `burgers_convection_integral_zero`,
  `forced_pde_l2_energy_dissipation`.
- Dual EnKF statistics and Algorithm 2:
  `sum_sub_ensembleMean_eq_zero`, `nonlinearEnKFCrossCov_linear_eq`,
  `algHamiltonianMinimizer_linear_eq`, `algHamiltonianMinimizer_nonlinear_eq`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2508.21684v1`):
- Section IV (`main.tex:468-600`): `l2EnergyOnInterval`, `actuatorBasisIndicator`,
  `discretizedControlInput`, `dmdcEncode`, `dmdcDecode`,
  `actuatorBasisIndicator_disjoint_support`, `l2EnergyOnInterval_discretizedControlInput`,
  `matched_control_disturbance_dissipation`, `dmdc_encode_decode`,
  `dmdc_orthogonal_decomposition`, `burgers_convection_integral_zero`,
  `forced_pde_l2_energy_dissipation`.
- Appendix A (`main.tex:724-781`): `linearEnKFGain`,
  `nonlinearEnKFCrossCov`, `sum_sub_ensembleMean_eq_zero`, `nonlinearEnKFCrossCov_linear_eq`,
  `algHamiltonianMinimizer_linear_eq`, `algHamiltonianMinimizer_nonlinear_eq`.

## Formalization notes

See `Papers/arxiv_2508_21684/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2508_21684/Counterexamples.lean` regarding the sign omission in Algorithm 2
(Algorithm 2, `main.tex:775`).
-/

public section

open Filter MeasureTheory Set
open scoped Matrix Topology

namespace Papers.arxiv_2508_21684

/-! ### 1. PDE Discretization, DMDc Projection, and Dual EnKF Definitions -/

section PDEAndEnKFDefs

/-- Squared `L²([0, L])` energy `∫ y in 0..L, (z y)^2`. -/
noncomputable def l2EnergyOnInterval (L : ℝ) (z : ℝ → ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..L, (z y) ^ 2

/-- Definitional formula for `l2EnergyOnInterval`. -/
theorem l2EnergyOnInterval_def (L : ℝ) (z : ℝ → ℝ) :
    l2EnergyOnInterval L z = ∫ y in (0 : ℝ)..L, (z y) ^ 2 := by rfl

/-- Piecewise-constant actuator basis function `χ_j(y)` supported on `[j L / m, (j + 1) L / m]`. -/
noncomputable def actuatorBasisIndicator (L : ℝ) (m : ℕ) (j : Fin m) (y : ℝ) : ℝ :=
  Set.indicator
    (Set.Icc ((j : ℝ) * L / (m : ℝ)) (((j : ℕ) + 1 : ℝ) * L / (m : ℝ)))
    (fun _ ↦ (1 : ℝ)) y

/-- Definitional formula for `actuatorBasisIndicator`. -/
theorem actuatorBasisIndicator_def (L : ℝ) (m : ℕ) (j : Fin m) (y : ℝ) :
    actuatorBasisIndicator L m j y =
      Set.indicator
        (Set.Icc ((j : ℝ) * L / (m : ℝ)) (((j : ℕ) + 1 : ℝ) * L / (m : ℝ)))
        (fun _ ↦ (1 : ℝ)) y := by rfl

/-- Reconstructed spatial forcing `ω(y) = ∑ j, χ_j(y) * U_j`. -/
noncomputable def discretizedControlInput {m : ℕ} (L : ℝ) (U : Fin m → ℝ) (y : ℝ) : ℝ :=
  ∑ j : Fin m, actuatorBasisIndicator L m j y * U j

/-- Definitional formula for `discretizedControlInput`. -/
theorem discretizedControlInput_def {m : ℕ} (L : ℝ) (U : Fin m → ℝ) (y : ℝ) :
    discretizedControlInput L U y = ∑ j : Fin m, actuatorBasisIndicator L m j y * U j := by rfl

/-- Reduced-order state projection `x = Φ *ᵥ z_p`. -/
def dmdcEncode {n p : Type*} [Fintype p] (Phi : Matrix n p ℝ) (z : p → ℝ) : n → ℝ :=
  Phi *ᵥ z

/-- Definitional formula for `dmdcEncode`. -/
theorem dmdcEncode_def {n p : Type*} [Fintype p] (Phi : Matrix n p ℝ) (z : p → ℝ) :
    dmdcEncode Phi z = Phi *ᵥ z := by rfl

/-- Evaluation of `dmdcEncode`. -/
@[simp] lemma dmdcEncode_apply {n p : Type*} [Fintype p]
    (Phi : Matrix n p ℝ) (z : p → ℝ) :
    dmdcEncode Phi z = Phi *ᵥ z := by rfl

/-- Full-state reconstruction `z_p = Φᵀ *ᵥ x` from reduced coordinates `x`. -/
def dmdcDecode {n p : Type*} [Fintype n] (Phi : Matrix n p ℝ) (x : n → ℝ) : p → ℝ :=
  Phiᵀ *ᵥ x

/-- Definitional formula for `dmdcDecode`. -/
theorem dmdcDecode_def {n p : Type*} [Fintype n] (Phi : Matrix n p ℝ) (x : n → ℝ) :
    dmdcDecode Phi x = Phiᵀ *ᵥ x := by rfl

/-- Evaluation of `dmdcDecode`. -/
@[simp] lemma dmdcDecode_apply {n p : Type*} [Fintype n]
    (Phi : Matrix n p ℝ) (x : n → ℝ) :
    dmdcDecode Phi x = Phiᵀ *ᵥ x := by rfl

/-- Linear Dual EnKF gain `L^{(N)} = centeredEnsembleCov Y * Cᵀ`. -/
noncomputable def linearEnKFGain {n n₁ : Type*} [Fintype n] {N : ℕ}
    (C : Matrix n₁ n ℝ) (Y : Fin N → (n → ℝ)) : Matrix n n₁ ℝ :=
  ProbabilityTheory.centeredEnsembleCov Y * Cᵀ

/-- Definitional formula for `linearEnKFGain`. -/
theorem linearEnKFGain_def {n n₁ : Type*} [Fintype n] {N : ℕ}
    (C : Matrix n₁ n ℝ) (Y : Fin N → (n → ℝ)) :
    linearEnKFGain C Y = ProbabilityTheory.centeredEnsembleCov Y * Cᵀ := by rfl

/-- Evaluation of `linearEnKFGain`. -/
@[simp] lemma linearEnKFGain_apply {n n₁ : Type*} [Fintype n] {N : ℕ}
    (C : Matrix n₁ n ℝ) (Y : Fin N → (n → ℝ)) :
    linearEnKFGain C Y = ProbabilityTheory.centeredEnsembleCov Y * Cᵀ := by rfl

/-- Nonlinear Dual EnKF empirical cross-covariance gain
`K^{(N)} = (1 / (N - 1)) ∑ j, (Y^j - n̂^{(N)}) (c(Y^j) - ĉ^{(N)})ᵀ`. -/
noncomputable def nonlinearEnKFCrossCov {n n₁ : Type*} {N : ℕ}
    (c : (n → ℝ) → (n₁ → ℝ)) (Y : Fin N → (n → ℝ)) : Matrix n n₁ ℝ :=
  (((N : ℝ) - 1)⁻¹) •
    ∑ j : Fin N, Matrix.vecMulVec (Y j - ProbabilityTheory.ensembleMean Y)
      (c (Y j) - ProbabilityTheory.ensembleMean (fun k ↦ c (Y k)))

/-- Definitional formula for `nonlinearEnKFCrossCov`. -/
theorem nonlinearEnKFCrossCov_def {n n₁ : Type*} {N : ℕ}
    (c : (n → ℝ) → (n₁ → ℝ)) (Y : Fin N → (n → ℝ)) :
    nonlinearEnKFCrossCov c Y =
      (((N : ℝ) - 1)⁻¹) •
        ∑ j : Fin N, Matrix.vecMulVec (Y j - ProbabilityTheory.ensembleMean Y)
          (c (Y j) - ProbabilityTheory.ensembleMean (fun k ↦ c (Y k))) := by rfl

end PDEAndEnKFDefs

/-! ### 2. PDE Discretization, Matched Disturbances, and DMDc Projection -/

section PDEAndDMDc

/-- Distinct actuator basis indicators `χ_j` (`j ≠ i`) vanish simultaneously on open subintervals
`((i : ℝ) * L / m, ((i : ℕ) + 1 : ℝ) * L / m)` when `0 < L`. -/
theorem actuatorBasisIndicator_disjoint_support {L : ℝ} (hL : 0 < L) {m : ℕ}
    {i j : Fin m} (hij : j ≠ i) {y : ℝ}
    (hy : y ∈ Ioo ((i : ℝ) * L / (m : ℝ)) (((i : ℕ) + 1 : ℝ) * L / (m : ℝ))) :
    actuatorBasisIndicator L m j y = 0 := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by
    rintro rfl; exact Fin.elim0 i))
  rw [actuatorBasisIndicator_def, Set.indicator_of_notMem]
  simp only [Set.mem_Icc, not_and_or, not_le]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · right
    have hle : ((j : ℕ) + 1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    have hdiv : ((j : ℕ) + 1 : ℝ) * L / (m : ℝ) ≤ (i : ℝ) * L / (m : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle hL.le) hm.le
    exact lt_of_le_of_lt hdiv hy.1
  · left
    have hle : ((i : ℕ) + 1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    have hdiv : ((i : ℕ) + 1 : ℝ) * L / (m : ℝ) ≤ (j : ℝ) * L / (m : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle hL.le) hm.le
    exact lt_of_lt_of_le hy.2 hdiv

/-- Exact `L²([0, L])` energy of the piecewise-constant spatial control input
`ω(y) = ∑ j, χ_j(y) U_j`:
`l2EnergyOnInterval L (discretizedControlInput L U) = (L / m) * ∑ j, (U j)^2`. -/
theorem l2EnergyOnInterval_discretizedControlInput {L : ℝ} (hL : 0 < L) {m : ℕ}
    (U : Fin m → ℝ) :
    l2EnergyOnInterval L (discretizedControlInput L U) =
      (L / (m : ℝ)) * ∑ j : Fin m, (U j) ^ 2 := by
  by_cases hm0 : m = 0
  · subst hm0
    simp [l2EnergyOnInterval_def, discretizedControlInput_def]
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
    let f : ℕ → ℝ := fun k ↦ (k : ℝ) * L / (m : ℝ)
    have hf0 : f 0 = 0 := by simp [f]
    have hfm : f m = L := by
      dsimp only [f]
      field_simp [hm_pos.ne']
    have hint_all : IntervalIntegrable
        (fun y ↦ (discretizedControlInput L U y) ^ 2) volume 0 L := by
      let C_bound : ℝ := ∑ j : Fin m, |U j|
      refine MeasureTheory.IntegrableOn.intervalIntegrable ?_
      refine Measure.integrableOn_of_bounded (M := C_bound ^ 2)
        (measure_Icc_lt_top.ne)
        (by
          have hmeas : Measurable (fun y ↦ (discretizedControlInput L U y) ^ 2) := by
            refine Measurable.pow_const ?_ 2
            refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
            exact (measurable_const.indicator measurableSet_Icc).mul_const (U j)
          exact hmeas.aestronglyMeasurable) ?_
      filter_upwards with y
      rw [Real.norm_eq_abs, abs_sq]
      have habs : |discretizedControlInput L U y| ≤ C_bound := by
        rw [discretizedControlInput_def]
        dsimp only [C_bound]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, actuatorBasisIndicator_def, Set.indicator_apply]
        split_ifs
        · simp
        · simp
      have hsq : |discretizedControlInput L U y| ^ 2 ≤ C_bound ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) habs 2
      simpa [sq_abs] using hsq
    have hint_step : ∀ k < m,
        IntervalIntegrable
          (fun y ↦ (discretizedControlInput L U y) ^ 2) volume (f k) (f (k + 1)) := by
      intro k hk
      refine hint_all.mono_set ?_
      rw [uIcc_of_le (by
        dsimp only [f]
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hL.le) hm_pos.le
        exact_mod_cast Nat.le_succ k),
        uIcc_of_le hL.le]
      refine Set.Icc_subset_Icc ?_ ?_
      · dsimp only [f]
        positivity
      · dsimp only [f]
        rw [div_le_iff₀ hm_pos, mul_comm L (m : ℝ)]
        refine mul_le_mul_of_nonneg_right ?_ hL.le
        exact_mod_cast hk
    have hsplit :
        ∫ y in (0 : ℝ)..L, (discretizedControlInput L U y) ^ 2 =
          ∑ k ∈ Finset.range m, ∫ y in f k..f (k + 1), (discretizedControlInput L U y) ^ 2 := by
      have hadj := intervalIntegral.sum_integral_adjacent_intervals (a := f) (n := m) hint_step
      rw [hf0, hfm] at hadj
      exact hadj.symm
    rw [l2EnergyOnInterval_def, hsplit, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have ha_le_b : f j.1 ≤ f (j.1 + 1) := by
      dsimp only [f]
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hL.le) hm_pos.le
      exact_mod_cast Nat.le_succ j.1
    have hcongr :
        ∫ y in f j.1..f (j.1 + 1), (discretizedControlInput L U y) ^ 2 =
          ∫ y in f j.1..f (j.1 + 1), (U j) ^ 2 := by
      refine intervalIntegral.integral_congr_ae ?_
      have hae : ∀ᵐ y ∂volume, y ≠ f j.1 ∧ y ≠ f (j.1 + 1) :=
        (ae_iff.mpr (by simp [measure_singleton])).and (ae_iff.mpr (by simp [measure_singleton]))
      filter_upwards [hae] with y hy hyIoc
      rw [Set.uIoc_of_le ha_le_b] at hyIoc
      have hyIoo : y ∈ Ioo (f j.1) (f (j.1 + 1)) :=
        ⟨hyIoc.1, lt_of_le_of_ne hyIoc.2 hy.2⟩
      dsimp only [f] at hyIoo
      push_cast at hyIoo
      have hval : discretizedControlInput L U y = U j := by
        rw [discretizedControlInput_def]
        rw [Finset.sum_eq_single j]
        · rw [actuatorBasisIndicator_def, Set.indicator_of_mem (Ioo_subset_Icc_self hyIoo),
            one_mul]
        · intro k _ hkj
          rw [actuatorBasisIndicator_disjoint_support hL hkj hyIoo, zero_mul]
        · intro hj_mem
          exact absurd (Finset.mem_univ j) hj_mem
      rw [hval]
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
    dsimp only [f]
    field_simp [hm_pos.ne']
    push_cast
    ring

/-- For a spatially discretized PDE `z' + F(z) = B (ū(z) + u_d(t, z) + d(t, z))` with matched
input disturbance (`pde.toMatchedControlAffine d`), the robustifying term `u_d` aligned with
`Bᵀ ∇V(z)` guarantees dissipation without requiring full row rank on `B`
(Eq. (8), `main.tex:481`, Remark 1, Remark 4). -/
theorem matched_control_disturbance_dissipation {p m : Type*} [Fintype p] [Fintype m]
    (pde : DiscretizedPDEModel p m) (ubar : (p → ℝ) → (m → ℝ))
    (gradV : (p → ℝ) → (p → ℝ)) (lam : ℝ → (p → ℝ) → ℝ)
    (d : ℝ → (p → ℝ) → (m → ℝ)) (t : ℝ) (z : p → ℝ) :
    let sys := pde.toMatchedControlAffine d
    let u_d : ℝ → (p → ℝ) → (m → ℝ) := fun τ w ↦
      if pde.Bᵀ *ᵥ gradV w = 0 then 0
      else -(lam τ w / euclidNorm (pde.Bᵀ *ᵥ gradV w)) • (pde.Bᵀ *ᵥ gradV w)
    gradV z ⬝ᵥ (sys.a z + sys.b z *ᵥ (ubar z + u_d t z) + sys.d t z) ≤
      gradV z ⬝ᵥ (-pde.F z + pde.B *ᵥ ubar z) +
        (euclidNorm (d t z) - lam t z) * euclidNorm (pde.Bᵀ *ᵥ gradV z) := by
  intro sys u_d
  dsimp only [sys]
  rw [DiscretizedPDEModel.toMatchedControlAffine_def]
  set w : m → ℝ := pde.Bᵀ *ᵥ gradV z
  have hadj : ∀ v : m → ℝ, gradV z ⬝ᵥ (pde.B *ᵥ v) = w ⬝ᵥ v := fun v ↦ by
    rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, dotProduct_comm]
  have hexp :
      gradV z ⬝ᵥ (-pde.F z + pde.B *ᵥ (ubar z + u_d t z) + pde.B *ᵥ d t z) =
        gradV z ⬝ᵥ (-pde.F z + pde.B *ᵥ ubar z) + w ⬝ᵥ u_d t z + w ⬝ᵥ d t z := by
    simp only [Matrix.mulVec_add, dotProduct_add, hadj]
    ring
  rw [hexp]
  by_cases hw : w = 0
  · simp [u_d, w, hw]
  · have hwnorm_ne : euclidNorm w ≠ 0 := (euclidNorm_eq_zero_iff w).not.mpr hw
    have hud : u_d t z = -(lam t z / euclidNorm w) • w := by
      simp [u_d, w, hw]
    have h1 : w ⬝ᵥ u_d t z = -lam t z * euclidNorm w := by
      rw [hud, dotProduct_smul, smul_eq_mul, ← euclidNorm_sq]
      field_simp [hwnorm_ne]
    have h2 : w ⬝ᵥ d t z ≤ euclidNorm (d t z) * euclidNorm w := by
      simpa [mul_comm] using dotProduct_le_euclidNorm w (d t z)
    linarith

/-- Encoding after decoding recovers the reduced DMDc state `Φ (Φᵀ x) = x`. -/
theorem dmdc_encode_decode {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n]
    {Phi : Matrix n p ℝ} (hPhi : IsDMDcProjection Phi) (x : n → ℝ) :
    dmdcEncode Phi (dmdcDecode Phi x) = x := by
  simp only [dmdcEncode_apply, dmdcDecode_apply, Matrix.mulVec_mulVec, hPhi.orthonormal_rows,
    Matrix.one_mulVec]

/-- Orthogonal Pythagoras decomposition `‖z‖² = ‖Φ z‖² + ‖z - Φᵀ Φ z‖²` induced by a DMDc
projection matrix `Φ`. -/
theorem dmdc_orthogonal_decomposition {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n]
    {Phi : Matrix n p ℝ} (hPhi : IsDMDcProjection Phi) (z : p → ℝ) :
    euclidNorm z ^ 2 =
      euclidNorm (dmdcEncode Phi z) ^ 2 +
        euclidNorm (z - dmdcDecode Phi (dmdcEncode Phi z)) ^ 2 := by
  let x : n → ℝ := dmdcEncode Phi z
  let zproj : p → ℝ := dmdcDecode Phi x
  have hzproj_z : zproj ⬝ᵥ z = x ⬝ᵥ x := by
    dsimp only [zproj, x]
    rw [dmdcDecode_apply, dmdcEncode_apply, dotProduct_comm, Matrix.dotProduct_mulVec,
      dotProduct_comm, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
  have hzproj_self : zproj ⬝ᵥ zproj = x ⬝ᵥ x := by
    dsimp only [zproj]
    rw [dmdcDecode_apply, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.transpose_transpose, Matrix.mulVec_mulVec, hPhi.orthonormal_rows,
      Matrix.one_mulVec]
  rw [euclidNorm_sq, euclidNorm_sq, euclidNorm_sq]
  change z ⬝ᵥ z = x ⬝ᵥ x + (z - zproj) ⬝ᵥ (z - zproj)
  simp only [sub_dotProduct, dotProduct_sub]
  rw [dotProduct_comm z zproj, hzproj_z, hzproj_self]
  ring

/-- Vanishing of the Burgers nonlinear convection integral `∫₀ᴸ z(y)² z'(y) dy = 0` under
homogeneous Dirichlet boundary conditions `z(0) = z(L) = 0` (`main.tex:538`). -/
theorem burgers_convection_integral_zero {L : ℝ} (hL : 0 < L) {z dz : ℝ → ℝ}
    (hz_cont : ContinuousOn z (Icc 0 L))
    (hz_deriv : ∀ y ∈ Ioo 0 L, HasDerivAt z (dz y) y)
    (hdz_int : IntervalIntegrable dz volume 0 L)
    (hz0 : z 0 = 0) (hzL : z L = 0) :
    ∫ y in (0 : ℝ)..L, (z y) ^ 2 * dz y = 0 := by
  let F : ℝ → ℝ := fun y ↦ (1 / 3 : ℝ) * (z y) ^ 3
  have hF_cont : ContinuousOn F (Icc 0 L) := continuousOn_const.mul (hz_cont.pow 3)
  have hF_deriv : ∀ y ∈ Ioo 0 L, HasDerivAt F ((z y) ^ 2 * dz y) y := by
    intro y hy
    have h1 := ((hz_deriv y hy).pow 3).const_mul (1 / 3 : ℝ)
    convert h1 using 1
    ring
  have hint : IntervalIntegrable (fun y ↦ (z y) ^ 2 * dz y) volume 0 L := by
    refine hdz_int.continuousOn_mul ?_
    rw [uIcc_of_le (le_of_lt hL)]
    exact hz_cont.pow 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (le_of_lt hL) hF_cont hF_deriv hint]
  simp [F, hz0, hzL]

/-- `L²([0, L])` energy balance for forced viscous PDEs on `[0, L]` with homogeneous Dirichlet
boundary conditions `z(0) = z(L) = 0`:
`∫₀ᴸ z(ν z'' + ω) dy = -ν ∫₀ᴸ (z')² dy + ∫₀ᴸ z ω dy`. -/
theorem forced_pde_l2_energy_dissipation {L : ℝ} (hL : 0 < L) (nu : ℝ)
    {z dz d2z omega : ℝ → ℝ}
    (hz_cont : ContinuousOn z (Icc 0 L))
    (hdz_cont : ContinuousOn dz (Icc 0 L))
    (hz_deriv : ∀ y ∈ Ioo 0 L, HasDerivAt z (dz y) y)
    (hdz_deriv : ∀ y ∈ Ioo 0 L, HasDerivAt dz (d2z y) y)
    (hd2z_int : IntervalIntegrable d2z volume 0 L)
    (homega_int : IntervalIntegrable omega volume 0 L)
    (hz0 : z 0 = 0) (hzL : z L = 0) :
    ∫ y in (0 : ℝ)..L, z y * (nu * d2z y + omega y) =
      -nu * (∫ y in (0 : ℝ)..L, (dz y) ^ 2) + ∫ y in (0 : ℝ)..L, z y * omega y := by
  have hz_uIcc : ContinuousOn z (uIcc 0 L) := by rwa [uIcc_of_le (le_of_lt hL)]
  have hdz_uIcc : ContinuousOn dz (uIcc 0 L) := by rwa [uIcc_of_le (le_of_lt hL)]
  have hdz2_int : IntervalIntegrable (fun y ↦ (dz y) ^ 2) volume 0 L :=
    (hdz_uIcc.pow 2).intervalIntegrable
  have hzd2z_int : IntervalIntegrable (fun y ↦ z y * d2z y) volume 0 L :=
    hd2z_int.continuousOn_mul hz_uIcc
  have hzomega_int : IntervalIntegrable (fun y ↦ z y * omega y) volume 0 L :=
    homega_int.continuousOn_mul hz_uIcc
  have hibp : ∫ y in (0 : ℝ)..L, ((dz y) ^ 2 + z y * d2z y) = 0 := by
    have hF_cont : ContinuousOn (fun y ↦ z y * dz y) (Icc 0 L) := hz_cont.mul hdz_cont
    have hF_deriv :
        ∀ y ∈ Ioo 0 L, HasDerivAt (fun s ↦ z s * dz s) ((dz y) ^ 2 + z y * d2z y) y := by
      intro y hy
      convert (hz_deriv y hy).mul (hdz_deriv y hy) using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (le_of_lt hL) hF_cont hF_deriv
      (hdz2_int.add hzd2z_int)]
    simp [hz0, hzL]
  rw [intervalIntegral.integral_add hdz2_int hzd2z_int] at hibp
  have hmul : ∫ y in (0 : ℝ)..L, z y * d2z y = - ∫ y in (0 : ℝ)..L, (dz y) ^ 2 := by linarith
  have h_eq :
      (fun y ↦ z y * (nu * d2z y + omega y)) =
        fun y ↦ nu * (z y * d2z y) + z y * omega y := by
    ext y
    ring
  rw [h_eq, intervalIntegral.integral_add (hzd2z_int.const_mul nu) hzomega_int,
    intervalIntegral.integral_const_mul, hmul]
  ring

end PDEAndDMDc

/-! ### 3. Dual EnKF Statistics and Algorithm 2 Hamiltonian Minimization -/

section DualEnKF

/-- Sample deviations from `ProbabilityTheory.ensembleMean` sum to zero for `N > 0`. -/
theorem sum_sub_ensembleMean_eq_zero {n : Type*} {N : ℕ} (hN : 0 < N)
    (Y : Fin N → (n → ℝ)) :
    ∑ j : Fin N, (Y j - ProbabilityTheory.ensembleMean Y) = 0 := by
  ext i
  simpa using ProbabilityTheory.sum_ensembleAnomalyMatrix_eq_zero hN Y i

/-- For a linear observation map `c(y) = C *ᵥ y`, the nonlinear Dual EnKF cross-covariance gain
reduces to `(N / (N - 1))` times the linear Dual EnKF gain
`L^{(N)} = centeredEnsembleCov Y * Cᵀ`. -/
theorem nonlinearEnKFCrossCov_linear_eq {n n₁ : Type*} [Fintype n] {N : ℕ}
    (C : Matrix n₁ n ℝ) (Y : Fin N → (n → ℝ)) :
    ((N : ℝ) - 1) • nonlinearEnKFCrossCov (fun y ↦ C *ᵥ y) Y =
      (N : ℝ) • linearEnKFGain C Y := by
  rw [nonlinearEnKFCrossCov_def, linearEnKFGain_def]
  by_cases hN0 : N = 0
  · subst hN0
    simp
  · by_cases hN1 : N = 1
    · subst hN1
      ext i j
      simp [ProbabilityTheory.centeredEnsembleCov_apply, ProbabilityTheory.ensembleMean_apply,
        Matrix.mul_apply]
    · have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
      have hNm1_ne : (N : ℝ) - 1 ≠ 0 := by
        intro h
        have h1 : (N : ℝ) = (1 : ℕ) := by simpa using sub_eq_zero.mp h
        exact hN1 (Nat.cast_injective h1)
      have hmean_lin :
          ProbabilityTheory.ensembleMean (fun k ↦ C *ᵥ Y k) =
            C *ᵥ ProbabilityTheory.ensembleMean Y := by
        ext r
        simp only [ProbabilityTheory.ensembleMean_apply, Matrix.mulVec, dotProduct,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        field_simp [hN_ne]
      rw [hmean_lin]
      ext i l
      simp only [Matrix.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hNm1_ne,
        Matrix.mul_apply, ProbabilityTheory.centeredEnsembleCov_apply,
        Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.sub_apply,
        Matrix.transpose_apply, Matrix.mulVec, dotProduct, ← Matrix.mulVec_sub]
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      field_simp [hN_ne]

/-- For symmetric invertible `R`, the sign-corrected Algorithm 2 simulator query formula recovers
the exact linear Hamiltonian minimizer `-(K *ᵥ x) = -(R⁻¹ Bᵀ P_N x)`. -/
theorem algHamiltonianMinimizer_linear_eq {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    {R : Matrix m m ℝ} (hR_symm : R.IsSymm) (hR_unit : IsUnit R)
    (P_N : Matrix n n ℝ) (x : n → ℝ) :
    algHamiltonianMinimizer (linearSimHamiltonian A B Q R P_N x) R =
      -(Matrix.careGain B R P_N *ᵥ x) := by
  have hRinv_symm : R⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hR_symm.eq]
  have hdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR_unit
  have hRRinv : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hdet
  rw [Matrix.careGain_def]
  ext i
  simp only [algHamiltonianMinimizer_apply, linearSimHamiltonian_apply, linearSimulator_apply,
    Matrix.mulVec_zero, add_zero, dotProduct_zero, Pi.neg_apply, ← Matrix.mulVec_mulVec]
  have h1 :
      (P_N *ᵥ x) ⬝ᵥ (A *ᵥ x + B *ᵥ (R⁻¹ *ᵥ Pi.single i 1)) =
        (P_N *ᵥ x) ⬝ᵥ (A *ᵥ x) + (R⁻¹ *ᵥ (Bᵀ *ᵥ (P_N *ᵥ x))) i := by
    rw [dotProduct_add]
    congr 1
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hRinv_symm.eq,
      dotProduct_single, mul_one]
  have h2 :
      (R⁻¹ *ᵥ Pi.single i 1) ⬝ᵥ (R *ᵥ (R⁻¹ *ᵥ Pi.single i 1)) = R⁻¹ i i := by
    rw [Matrix.mulVec_mulVec, hRRinv, Matrix.one_mulVec, dotProduct_single, mul_one,
      Matrix.mulVec_single_one]
    rfl
  rw [h1, h2]
  ring

/-- For symmetric invertible `R`, the sign-corrected Algorithm 2 simulator query formula recovers
the exact nonlinear Hamiltonian minimizer `-(R⁻¹ b(x)ᵀ ∇φ_N(x))`. -/
theorem algHamiltonianMinimizer_nonlinear_eq {n m : Type*}
    [Fintype n] [Fintype m] [DecidableEq m]
    (a : (n → ℝ) → (n → ℝ)) (b : (n → ℝ) → Matrix n m ℝ) (c : (n → ℝ) → ℝ)
    {R : Matrix m m ℝ} (hR_symm : R.IsSymm) (hR_unit : IsUnit R)
    (gradPhi_N : (n → ℝ) → (n → ℝ)) (x : n → ℝ) :
    algHamiltonianMinimizer (nonlinearSimHamiltonian a b c R gradPhi_N x) R =
      -(R⁻¹ *ᵥ ((b x)ᵀ *ᵥ gradPhi_N x)) := by
  have hRinv_symm : R⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hR_symm.eq]
  have hdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR_unit
  have hRRinv : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hdet
  ext i
  simp only [algHamiltonianMinimizer_apply, nonlinearSimHamiltonian_apply,
    nonlinearSimulator_apply, nonlinearRunningCost_apply, Matrix.mulVec_zero, add_zero,
    zero_dotProduct, Pi.neg_apply]
  have h1 :
      gradPhi_N x ⬝ᵥ (a x + b x *ᵥ (R⁻¹ *ᵥ Pi.single i 1)) =
        gradPhi_N x ⬝ᵥ a x + (R⁻¹ *ᵥ ((b x)ᵀ *ᵥ gradPhi_N x)) i := by
    rw [dotProduct_add, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hRinv_symm.eq,
      dotProduct_single, mul_one]
  have h2 :
      (R⁻¹ *ᵥ Pi.single i 1) ⬝ᵥ (R *ᵥ (R⁻¹ *ᵥ Pi.single i 1)) = R⁻¹ i i := by
    rw [Matrix.mulVec_mulVec, hRRinv, Matrix.one_mulVec, dotProduct_single, mul_one,
      Matrix.mulVec_single_one]
    rfl
  rw [h1, h2]
  ring

end DualEnKF

end Papers.arxiv_2508_21684
