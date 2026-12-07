module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastián Roca-Jerat, Juan Román-Roche, "A
   genetic algorithm to generate maximally orthogonal frames in complex space", arXiv:2504.21084
   (v2), https://arxiv.org/abs/2504.21084v2, DOI: https://doi.org/10.1088/2632-2153/adf53d.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_21084.Defs
public import PaperLib.Analysis.Matrix.NumericalRangeTwo

/-!
# Bloch Sphere Isomorphism (`d = 2`) and the Thomson Problem

This module formalizes Section 2.2.6 (line 274) and Section 3.1 (Eq. (17)) from Sebastián
Roca-Jerat and Juan Román-Roche, *A genetic algorithm to generate maximally orthogonal frames in
complex space* (`arXiv:2504.21084v2` / `main_v2.tex`), proved under standard Lean axioms:

- **Bloch sphere map (`d = 2`) & canonical bridges**: `blochVector : ℂ^2 → ℝ^3` sending
  `(φ₀, φ₁) ∈ ℂ^2` to `(2 Re(φ₀ φ₁*), 2 Im(φ₀ φ₁*), |φ₀|^2 - |φ₁|^2) ∈ ℝ^3`, bridged directly
  via the orthogonal permutation `blochMapIso` to `Matrix.blochMap` and `Matrix.blochProjEquiv`
  (`PaperLib.Analysis.Matrix.NumericalRangeTwo`).
- **Isometry between trace/chordal distance and Euclidean distance (Section 2.2.6)**:
  `‖blochVector φ - blochVector ψ‖ = vecChordalDistance φ ψ` for unit vectors `φ, ψ ∈ ℂ^2`.
- **Thomson problem equivalence (Section 3.1, Eq. (17))**: for pairwise distinct sphere
  configurations (`Function.Injective r`), `IsThomsonMinimizer` minimizes `thomsonEnergy`
  (`∑_{i ≠ j} ‖r_i - r_j‖⁻¹`), matching `rieszEnergy 1 Φ` over pairwise non-collinear unit-norm
  tuples (`∀ i ≠ j, overlap (Φ i) (Φ j) < 1`, equivalently `coherence Φ < 1`) and connecting
  directly to `IsMaximallyOrthogonalFrame` for the `ε`-truncated Riesz `1`-energy
  (`isThomsonMinimizer_of_isMOF_truncatedRieszEnergy`).
- **Exact `N = 2` minimum**: `isThomsonMinimizer_antipodal_poles` proves that antipodal poles
  `(N, S)` form an `N = 2` Thomson minimizer on `S^2` with minimum energy `1`.
-/

public section

namespace Papers.arxiv_2504_21084

open PaperLib
open scoped BigOperators InnerProductSpace RealInnerProductSpace

/-! ### Bloch Vector Map and Canonical Upstream Bridges -/

/-- Bloch vector representation of a qubit state `φ ∈ ℂ^2` in `ℝ^3`:
`r(φ) = (2 Re(φ₀ φ₁*), 2 Im(φ₀ φ₁*), |φ₀|^2 - |φ₁|^2)`. -/
noncomputable def blochVector (φ : ComplexSpace 2) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![2 * (φ 0 * star (φ 1)).re,
    2 * (φ 0 * star (φ 1)).im,
    Complex.normSq (φ 0) - Complex.normSq (φ 1)]

theorem blochVector_def (φ : ComplexSpace 2) :
    blochVector φ =
      WithLp.toLp 2 ![2 * (φ 0 * star (φ 1)).re,
        2 * (φ 0 * star (φ 1)).im,
        Complex.normSq (φ 0) - Complex.normSq (φ 1)] := by rfl

@[simp]
theorem blochVector_apply_zero (φ : ComplexSpace 2) :
    blochVector φ 0 = 2 * (φ 0 * star (φ 1)).re := by
  simp [blochVector_def]

@[simp]
theorem blochVector_apply_one (φ : ComplexSpace 2) :
    blochVector φ 1 = 2 * (φ 0 * star (φ 1)).im := by
  simp [blochVector_def]

@[simp]
theorem blochVector_apply_two (φ : ComplexSpace 2) :
    blochVector φ 2 = Complex.normSq (φ 0) - Complex.normSq (φ 1) := by
  simp [blochVector_def]

private theorem norm_sq_complexSpace2 (φ : ComplexSpace 2) :
    ‖φ‖ ^ 2 = Complex.normSq (φ 0) + Complex.normSq (φ 1) := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Complex.normSq_eq_norm_sq]

private theorem norm_sq_euclidean3 (r : EuclideanSpace ℝ (Fin 3)) :
    ‖r‖ ^ 2 = r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

/-- Orthogonal coordinate equivalence `(z, x, -y) ↦ (x, y, z)` on `ℝ^3` aligning
`Matrix.blochMap` (`NumericalRangeTwo`) with `blochVector`. -/
noncomputable def blochMapIso : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun r := WithLp.toLp 2 ![r 1, -r 2, r 0]
  invFun s := WithLp.toLp 2 ![s 2, s 0, -s 1]
  map_add' r s := by ext i; fin_cases i <;> simp; ring
  map_smul' c r := by ext i; fin_cases i <;> simp
  left_inv r := by ext i; fin_cases i <;> simp
  right_inv s := by ext i; fin_cases i <;> simp
  norm_map' r := by
    change ‖WithLp.toLp 2 ![r 1, -r 2, r 0]‖ = ‖r‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_euclidean3, norm_sq_euclidean3]
    simp
    ring

@[simp]
theorem blochMapIso_apply (r : EuclideanSpace ℝ (Fin 3)) :
    blochMapIso r = WithLp.toLp 2 ![r 1, -r 2, r 0] := by rfl

/-- Exact bridge between `blochVector` and `Matrix.blochMap`
(`PaperLib.Analysis.Matrix.NumericalRangeTwo`). -/
theorem blochVector_eq_blochMapIso (φ : ComplexSpace 2) :
    blochVector φ = blochMapIso (Matrix.blochMap φ) := by
  ext i
  fin_cases i
  · simp [Matrix.blochMap_def, Complex.sq_norm]
  · simp [Matrix.blochMap_def, Complex.sq_norm]; ring
  · simp [Matrix.blochMap_def, Complex.sq_norm]

/-- Exact bridge between `blochVector` on unit rays and `Matrix.blochProjEquiv`
(`PaperLib.Analysis.Matrix.NumericalRangeTwo`). -/
theorem blochVector_eq_blochProjEquiv {φ : ComplexSpace 2} (hφ : ‖φ‖ = 1) (hφ0 : φ ≠ 0) :
    blochVector φ =
      blochMapIso (Matrix.blochProjEquiv (Projectivization.mk ℂ φ hφ0) :
        EuclideanSpace ℝ (Fin 3)) := by
  rw [Matrix.blochProjEquiv_mk hφ hφ0, blochVector_eq_blochMapIso]

/-- The Euclidean norm squared of `blochVector φ` equals `‖φ‖ ^ 4`. -/
theorem norm_blochVector_sq (φ : ComplexSpace 2) :
    ‖blochVector φ‖ ^ 2 = ‖φ‖ ^ 4 := by
  rw [blochVector_eq_blochMapIso, blochMapIso.norm_map, Matrix.norm_sq_blochMap]

/-- Any unit vector in `ℂ^2` maps onto the unit sphere `S^2 ⊂ ℝ^3`. -/
theorem norm_blochVector_eq_one {φ : ComplexSpace 2} (hφ : ‖φ‖ = 1) :
    ‖blochVector φ‖ = 1 := by
  rw [blochVector_eq_blochMapIso, blochMapIso.norm_map, Matrix.norm_blochMap_of_norm_eq_one hφ]

/-- Global `U(1)` phase invariance of the Bloch vector map. -/
theorem blochVector_smul_unit (φ : ComplexSpace 2) {c : ℂ} (hc : ‖c‖ = 1) :
    blochVector (c • φ) = blochVector φ := by
  simp only [blochVector_eq_blochMapIso, Matrix.blochMap_smul_of_norm_eq_one hc]

/-- Inner product of two Bloch vectors of unit states:
`⟪r(φ), r(ψ)⟫_ℝ = 2 |⟨φ | ψ⟩|^2 - 1`. -/
theorem inner_blochVector {φ ψ : ComplexSpace 2} (hφ : ‖φ‖ = 1) (hψ : ‖ψ‖ = 1) :
    ⟪blochVector φ, blochVector ψ⟫_ℝ = 2 * overlap φ ψ ^ 2 - 1 := by
  have hφ_norm : Complex.normSq (φ 0) + Complex.normSq (φ 1) = 1 := by
    rw [← norm_sq_complexSpace2, hφ, one_pow]
  have hψ_norm : Complex.normSq (ψ 0) + Complex.normSq (ψ 1) = 1 := by
    rw [← norm_sq_complexSpace2, hψ, one_pow]
  have h_inner : ⟪φ, ψ⟫_ℂ = star (φ 0) * ψ 0 + star (φ 1) * ψ 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, ← Complex.star_def, mul_comm]
  have hov_sq : overlap φ ψ ^ 2 = Complex.normSq (star (φ 0) * ψ 0 + star (φ 1) * ψ 1) := by
    rw [overlap_def, h_inner, Complex.sq_norm]
  have hpoly :
      ⟪blochVector φ, blochVector ψ⟫_ℝ =
        2 * overlap φ ψ ^ 2 -
          (Complex.normSq (φ 0) + Complex.normSq (φ 1)) *
            (Complex.normSq (ψ 0) + Complex.normSq (ψ 1)) := by
    rw [PiLp.inner_apply, Fin.sum_univ_three, hov_sq]
    simp only [RCLike.inner_apply, conj_trivial, blochVector_apply_zero, blochVector_apply_one,
      blochVector_apply_two, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  rw [hpoly, hφ_norm, hψ_norm, mul_one]

/-- **Section 2.2.6 (line 274)**: for unit vectors `φ, ψ ∈ ℂ^2`, the Euclidean distance between
their Bloch vectors equals their trace/chordal distance `D(|φ⟩, |ψ⟩) = 2 √(1 - |⟨φ | ψ⟩|^2)`. -/
theorem norm_blochVector_sub_eq_vecChordalDistance {φ ψ : ComplexSpace 2}
    (hφ : ‖φ‖ = 1) (hψ : ‖ψ‖ = 1) :
    ‖blochVector φ - blochVector ψ‖ = vecChordalDistance φ ψ := by
  rw [vecChordalDistance_def, chordalDistance_def]
  have hnonneg_lhs : 0 ≤ ‖blochVector φ - blochVector ψ‖ := norm_nonneg _
  have hnonneg_rhs : 0 ≤ 2 * Real.sqrt (1 - overlap φ ψ ^ 2) :=
    mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  rw [← sq_eq_sq₀ hnonneg_lhs hnonneg_rhs]
  have hov_le : overlap φ ψ ≤ 1 := overlap_le_one hφ hψ
  have hov_sq_le : overlap φ ψ ^ 2 ≤ 1 := by nlinarith [overlap_nonneg φ ψ]
  rw [norm_sub_sq_real, norm_blochVector_eq_one hφ, norm_blochVector_eq_one hψ,
    inner_blochVector hφ hψ, mul_pow, Real.sq_sqrt (by linarith)]
  ring

/-! ### Surjectivity onto `S^2` and Phase-Orbit Fibers (`ℂP^1 ≅ S^2`) -/

/-- Surjectivity of `blochVector` from the unit sphere of `ℂ^2` onto the unit sphere `S^2 ⊂ ℝ^3`
(via `Matrix.blochProjEquiv`). -/
theorem blochVector_surjective_sphere :
    ∀ r : EuclideanSpace ℝ (Fin 3), ‖r‖ = 1 →
      ∃ φ : ComplexSpace 2, ‖φ‖ = 1 ∧ blochVector φ = r := by
  intro r hr
  let s : EuclideanSpace ℝ (Fin 3) := blochMapIso.symm r
  have hs : s ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    simpa [s] using hr
  let p := Matrix.blochProjEquiv.symm ⟨s, hs⟩
  refine ⟨p.unitRep, p.norm_unitRep, ?_⟩
  have hmk :
      (Matrix.blochProjEquiv (Projectivization.mk ℂ p.unitRep p.unitRep_ne_zero) :
        EuclideanSpace ℝ (Fin 3)) = Matrix.blochMap p.unitRep :=
    Matrix.blochProjEquiv_mk p.norm_unitRep p.unitRep_ne_zero
  rw [p.mk_unitRep] at hmk
  have heq : Matrix.blochMap p.unitRep = s := by
    have hp : Matrix.blochProjEquiv p = ⟨s, hs⟩ := Matrix.blochProjEquiv.apply_symm_apply ⟨s, hs⟩
    simpa [hp] using hmk.symm
  rw [blochVector_eq_blochMapIso, heq]
  exact blochMapIso.apply_symm_apply r

/-- Two unit vectors in `ℂ^2` have the same Bloch vector if and only if they differ by a global
`U(1)` phase (`ℂP^1 ≅ S^2`, via `Matrix.blochMap_eq_iff_exists_norm_one`). -/
theorem blochVector_eq_iff_exists_phase {φ ψ : ComplexSpace 2}
    (hφ : ‖φ‖ = 1) (hψ : ‖ψ‖ = 1) :
    blochVector φ = blochVector ψ ↔ ∃ c : ℂ, ‖c‖ = 1 ∧ ψ = c • φ := by
  simp only [blochVector_eq_blochMapIso]
  rw [blochMapIso.injective.eq_iff, Matrix.blochMap_eq_iff_exists_norm_one hφ hψ]

/-- Orthogonal unit states in `ℂ^2` correspond to antipodal points on the Bloch sphere. -/
theorem blochVector_eq_neg_iff_orthogonal {φ ψ : ComplexSpace 2}
    (hφ : ‖φ‖ = 1) (hψ : ‖ψ‖ = 1) :
    blochVector ψ = -blochVector φ ↔ ⟪φ, ψ⟫_ℂ = 0 := by
  constructor
  · intro hneg
    have hin : ⟪blochVector φ, blochVector ψ⟫_ℝ = -1 := by
      rw [hneg, inner_neg_right, real_inner_self_eq_norm_sq, norm_blochVector_eq_one hφ, one_pow]
    have h2 := inner_blochVector hφ hψ
    rw [hin] at h2
    have hov : overlap φ ψ = 0 := by nlinarith [overlap_nonneg φ ψ]
    rwa [overlap_def, norm_eq_zero] at hov
  · intro horth
    have hin : ⟪blochVector φ, blochVector ψ⟫_ℝ = -1 := by
      rw [inner_blochVector hφ hψ, overlap_def, horth, norm_zero]
      norm_num
    have hsum : ‖blochVector ψ + blochVector φ‖ ^ 2 = 0 := by
      rw [norm_add_sq_real, norm_blochVector_eq_one hψ, norm_blochVector_eq_one hφ,
        real_inner_comm, hin]
      norm_num
    exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hsum))

/-! ### Computational Basis States (North and South Poles) -/

/-- Computational basis state `|0⟩ = (1, 0) ∈ ℂ^2`. -/
@[expose] noncomputable def ketZero : ComplexSpace 2 :=
  WithLp.toLp 2 ![(1 : ℂ), (0 : ℂ)]

/-- Computational basis state `|1⟩ = (0, 1) ∈ ℂ^2`. -/
@[expose] noncomputable def ketOne : ComplexSpace 2 :=
  WithLp.toLp 2 ![(0 : ℂ), (1 : ℂ)]

theorem norm_ketZero : ‖ketZero‖ = 1 := by
  have hsq : ‖ketZero‖ ^ 2 = 1 := by
    rw [norm_sq_complexSpace2]
    simp [ketZero]
  nlinarith [norm_nonneg ketZero]

theorem norm_ketOne : ‖ketOne‖ = 1 := by
  have hsq : ‖ketOne‖ ^ 2 = 1 := by
    rw [norm_sq_complexSpace2]
    simp [ketOne]
  nlinarith [norm_nonneg ketOne]

theorem blochVector_ketZero :
    blochVector ketZero = WithLp.toLp 2 ![(0 : ℝ), 0, 1] := by
  ext i
  fin_cases i <;> simp [ketZero]

theorem blochVector_ketOne :
    blochVector ketOne = WithLp.toLp 2 ![(0 : ℝ), 0, -1] := by
  ext i
  fin_cases i <;> simp [ketOne]

/-! ### Section 3.1: Equivalence with the Thomson Problem -/

/-- A configuration of `N` points on the unit sphere `S^2 ⊂ ℝ^3`. -/
def IsSphereConfiguration {N : ℕ} (r : Fin N → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ i : Fin N, ‖r i‖ = 1

theorem isSphereConfiguration_def {N : ℕ} (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    IsSphereConfiguration r = ∀ i : Fin N, ‖r i‖ = 1 := by rfl

@[simp]
theorem isSphereConfiguration_iff {N : ℕ} {r : Fin N → EuclideanSpace ℝ (Fin 3)} :
    IsSphereConfiguration r ↔ ∀ i : Fin N, ‖r i‖ = 1 := Iff.rfl

theorem isSphereConfiguration_blochVector {N : ℕ} {Φ : Fin N → ComplexSpace 2}
    (hΦ : IsUnitNormVectors Φ) :
    IsSphereConfiguration (fun i => blochVector (Φ i)) :=
  fun i => norm_blochVector_eq_one (hΦ.norm_eq_one i)

theorem exists_unitNormVectors_blochVector_eq {N : ℕ}
    {r : Fin N → EuclideanSpace ℝ (Fin 3)} (hr : IsSphereConfiguration r) :
    ∃ Φ : Fin N → ComplexSpace 2,
      IsUnitNormVectors Φ ∧ ∀ i : Fin N, blochVector (Φ i) = r i := by
  choose Φ hΦ_norm hΦ_eq using fun i => blochVector_surjective_sphere (r i) (hr i)
  exact ⟨Φ, isUnitNormVectors_iff.mpr hΦ_norm, hΦ_eq⟩

/-- Electrostatic Thomson energy `E = ∑_{i ≠ j} ‖r_i - r_j‖⁻¹` (Section 3.1, Eq. (17)). -/
noncomputable def thomsonEnergy {N : ℕ} (r : Fin N → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, (‖r i - r j‖)⁻¹

theorem thomsonEnergy_def {N : ℕ} (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    thomsonEnergy r =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, (‖r i - r j‖)⁻¹ := by rfl

@[simp]
theorem thomsonEnergy_nonneg {N : ℕ} (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    0 ≤ thomsonEnergy r := by
  rw [thomsonEnergy_def]
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  exact inv_nonneg.mpr (norm_nonneg _)

/-- Global minimizer of the `N`-electron Thomson problem on `S^2` (Section 3.1): a configuration
of `N` pairwise distinct points on `S^2` (`Function.Injective r`, avoiding the `0⁻¹ = 0`
coincident-electron degeneracy) minimizing `thomsonEnergy` among all pairwise distinct sphere
configurations. -/
def IsThomsonMinimizer {N : ℕ} (r : Fin N → EuclideanSpace ℝ (Fin 3)) : Prop :=
  IsSphereConfiguration r ∧ Function.Injective r ∧
    ∀ r' : Fin N → EuclideanSpace ℝ (Fin 3),
      IsSphereConfiguration r' → Function.Injective r' →
        thomsonEnergy r ≤ thomsonEnergy r'

theorem isThomsonMinimizer_def {N : ℕ} (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    IsThomsonMinimizer r =
      (IsSphereConfiguration r ∧ Function.Injective r ∧
        ∀ r' : Fin N → EuclideanSpace ℝ (Fin 3),
          IsSphereConfiguration r' → Function.Injective r' →
            thomsonEnergy r ≤ thomsonEnergy r') := by rfl

@[simp]
theorem isThomsonMinimizer_iff {N : ℕ} {r : Fin N → EuclideanSpace ℝ (Fin 3)} :
    IsThomsonMinimizer r ↔
      IsSphereConfiguration r ∧ Function.Injective r ∧
        ∀ r' : Fin N → EuclideanSpace ℝ (Fin 3),
          IsSphereConfiguration r' → Function.Injective r' →
            thomsonEnergy r ≤ thomsonEnergy r' := Iff.rfl

/-- **Section 3.1 (Eq. (17))**: under the Bloch sphere map `r_i = blochVector (Φ i)`, the Thomson
energy of `N` points on `S^2` equals the projective Riesz `1`-energy `RE_1(Φ)` in `ℂ^2`. -/
theorem thomsonEnergy_blochVector_eq_rieszEnergy {N : ℕ}
    {Φ : Fin N → ComplexSpace 2} (hΦ : IsUnitNormVectors Φ) :
    thomsonEnergy (fun i => blochVector (Φ i)) = rieszEnergy 1 Φ := by
  rw [thomsonEnergy_def, rieszEnergy_def]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [norm_blochVector_sub_eq_vecChordalDistance (hΦ.norm_eq_one i) (hΦ.norm_eq_one j),
    vecChordalDistance_def, Real.rpow_neg_one]

/-- For unit-norm vectors `Φ : Fin N → ℂ^2`, `coherence Φ < 1` holds if and only if all
distinct pairs have overlap `< 1`. -/
theorem coherence_lt_one_iff_pairwise_overlap_lt_one {N : ℕ}
    {Φ : Fin N → ComplexSpace 2} :
    coherence Φ < 1 ↔ ∀ i j : Fin N, i ≠ j → overlap (Φ i) (Φ j) < 1 := by
  by_cases hN : 2 ≤ N
  · constructor
    · intro h i j hij
      exact (overlap_le_coherence Φ hij).trans_lt h
    · intro h
      obtain ⟨i, j, hij, heq⟩ := exists_pair_overlap_eq_coherence hN Φ
      simpa [heq] using h i j hij
  · have hsub : Subsingleton (Fin N) := ⟨fun a b => by omega⟩
    have hcoh0 : coherence Φ = 0 := by
      rw [coherence_eq_finiteFrame]
      exact FiniteFrame.coherence_eq_zero_of_card_le_one (by simpa using (by omega : N ≤ 1)) Φ
    simp only [hcoh0, zero_lt_one, true_iff]
    intro i j hij
    exact False.elim (hij (Subsingleton.elim i j))

/-- For unit vectors `Φ : Fin N → ℂ^2`, their Bloch images are pairwise distinct if and only if
all distinct pairs have overlap `< 1` (equivalently `coherence Φ < 1`). -/
theorem injective_blochVector_iff_pairwise_overlap_lt_one {N : ℕ}
    {Φ : Fin N → ComplexSpace 2} (hΦ : IsUnitNormVectors Φ) :
    Function.Injective (fun i => blochVector (Φ i)) ↔
      ∀ i j : Fin N, i ≠ j → overlap (Φ i) (Φ j) < 1 := by
  constructor
  · intro hinj i j hij
    have hne : blochVector (Φ i) ≠ blochVector (Φ j) := fun h => hij (hinj h)
    have hnov : overlap (Φ i) (Φ j) ≠ 1 := by
      intro hov
      obtain ⟨c, hc, hce⟩ :=
        (overlap_eq_one_iff (hΦ.norm_eq_one i) (hΦ.norm_eq_one j)).mp hov
      exact hne ((blochVector_eq_iff_exists_phase (hΦ.norm_eq_one i)
        (hΦ.norm_eq_one j)).mpr ⟨c, hc, hce⟩)
    exact lt_of_le_of_ne (overlap_le_one (hΦ.norm_eq_one i) (hΦ.norm_eq_one j)) hnov
  · intro hlt i j heq
    by_contra hij
    obtain ⟨c, hc, hce⟩ :=
      (blochVector_eq_iff_exists_phase (hΦ.norm_eq_one i) (hΦ.norm_eq_one j)).mp heq
    have hov : overlap (Φ i) (Φ j) = 1 :=
      (overlap_eq_one_iff (hΦ.norm_eq_one i) (hΦ.norm_eq_one j)).mpr ⟨c, hc, hce⟩
    exact (hlt i j hij).ne hov

/-- For unit vectors `Φ : Fin N → ℂ^2`, `coherence Φ < 1` if and only if their Bloch sphere
images `i ↦ blochVector (Φ i)` are pairwise distinct. -/
theorem coherence_lt_one_iff_injective_blochVector {N : ℕ}
    {Φ : Fin N → ComplexSpace 2} (hΦ : IsUnitNormVectors Φ) :
    coherence Φ < 1 ↔ Function.Injective (fun i => blochVector (Φ i)) :=
  coherence_lt_one_iff_pairwise_overlap_lt_one.trans
    (injective_blochVector_iff_pairwise_overlap_lt_one hΦ).symm

/-- **Section 3.1**: for a unit-norm `N`-tuple `Φ` in `ℂ^2`, its Bloch sphere image
`r_i = blochVector (Φ i)` is a global minimizer of the `N`-electron Thomson problem on `S^2`
(over distinct electrons) if and only if `Φ` has pairwise non-collinear rays
(`∀ i ≠ j, overlap (Φ i) (Φ j) < 1`, corresponding to the left limit `D(1)⁻¹ = +∞` in Eq. (7))
and minimizes `RE_1` among all pairwise non-collinear unit-norm `N`-tuples in `ℂ^2`. -/
theorem isThomsonMinimizer_blochVector_iff_isMOF {N : ℕ}
    {Φ : Fin N → ComplexSpace 2} (hΦ : IsUnitNormVectors Φ) :
    IsThomsonMinimizer (fun i => blochVector (Φ i)) ↔
      (∀ i j : Fin N, i ≠ j → overlap (Φ i) (Φ j) < 1) ∧
        ∀ Ψ : Fin N → ComplexSpace 2,
          IsUnitNormVectors Ψ → (∀ i j : Fin N, i ≠ j → overlap (Ψ i) (Ψ j) < 1) →
            rieszEnergy 1 Φ ≤ rieszEnergy 1 Ψ := by
  rw [isThomsonMinimizer_iff, ← injective_blochVector_iff_pairwise_overlap_lt_one hΦ]
  constructor
  · rintro ⟨_, hinj, hmin⟩
    refine ⟨hinj, fun Ψ hΨ hdist => ?_⟩
    have hinjΨ : Function.Injective (fun i => blochVector (Ψ i)) :=
      (injective_blochVector_iff_pairwise_overlap_lt_one hΨ).mpr hdist
    have hle := hmin (fun i => blochVector (Ψ i)) (isSphereConfiguration_blochVector hΨ) hinjΨ
    rwa [thomsonEnergy_blochVector_eq_rieszEnergy hΦ,
      thomsonEnergy_blochVector_eq_rieszEnergy hΨ] at hle
  · rintro ⟨hinj, hmin⟩
    refine ⟨isSphereConfiguration_blochVector hΦ, hinj, fun r' hr' hinj' => ?_⟩
    obtain ⟨Ψ, hΨ, hΨ_eq⟩ := exists_unitNormVectors_blochVector_eq hr'
    have hfun : (fun i => blochVector (Ψ i)) = r' := funext hΨ_eq
    have hinjΨ : Function.Injective (fun i => blochVector (Ψ i)) := hfun.symm ▸ hinj'
    have hdistΨ : ∀ i j : Fin N, i ≠ j → overlap (Ψ i) (Ψ j) < 1 :=
      (injective_blochVector_iff_pairwise_overlap_lt_one hΨ).mp hinjΨ
    have hle : rieszEnergy 1 Φ ≤ rieszEnergy 1 Ψ := hmin Ψ hΨ hdistΨ
    rwa [← thomsonEnergy_blochVector_eq_rieszEnergy hΦ,
      ← thomsonEnergy_blochVector_eq_rieszEnergy hΨ, hfun] at hle

/-- Coherence-form version of `isThomsonMinimizer_blochVector_iff_isMOF`. -/
theorem isThomsonMinimizer_blochVector_iff_coherence_lt_one {N : ℕ}
    {Φ : Fin N → ComplexSpace 2} (hΦ : IsUnitNormVectors Φ) :
    IsThomsonMinimizer (fun i => blochVector (Φ i)) ↔
      coherence Φ < 1 ∧
        ∀ Ψ : Fin N → ComplexSpace 2,
          IsUnitNormVectors Ψ → coherence Ψ < 1 → rieszEnergy 1 Φ ≤ rieszEnergy 1 Ψ := by
  rw [isThomsonMinimizer_blochVector_iff_isMOF hΦ, coherence_lt_one_iff_pairwise_overlap_lt_one]
  refine and_congr_right fun _ => forall_congr' fun Ψ => forall_congr' fun _ => ?_
  rw [coherence_lt_one_iff_pairwise_overlap_lt_one]

/-- Every maximally orthogonal frame `Φ` in `ℂ^2` for the `ε`-truncated projective Riesz
`1`-energy (`0 < ε < 1`) whose coherence satisfies `coherence Φ ≤ 1 - ε` induces a global
`N`-electron Thomson minimizer `blochVector ∘ Φ` on `S^2`. -/
theorem isThomsonMinimizer_of_isMOF_truncatedRieszEnergy {N : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) {Φ : Fin N → ComplexSpace 2} (hcoh : coherence Φ ≤ 1 - ε)
    (hmof : IsMaximallyOrthogonalFrame
      (fun x => (chordalDistance (min x (1 - ε))) ^ (-(1 : ℝ))) Φ) :
    IsThomsonMinimizer (fun i => blochVector (Φ i)) := by
  rw [isMaximallyOrthogonalFrame_iff] at hmof
  obtain ⟨hΦ, hmin⟩ := hmof
  have hcoh_lt : coherence Φ < 1 := hcoh.trans_lt (by linarith)
  rw [isThomsonMinimizer_blochVector_iff_coherence_lt_one hΦ]
  refine ⟨hcoh_lt, fun Ψ hΨ hΨ_lt => ?_⟩
  have hΦ_trunc : rieszEnergy 1 Φ = truncatedRieszEnergy ε 1 Φ := by
    rw [rieszEnergy_def, truncatedRieszEnergy_def]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    have hle : overlap (Φ i) (Φ j) ≤ 1 - ε := (overlap_le_coherence Φ hij).trans hcoh
    rw [min_eq_left hle]
  have hΨ_trunc : truncatedRieszEnergy ε 1 Ψ ≤ rieszEnergy 1 Ψ := by
    rw [truncatedRieszEnergy_def, rieszEnergy_def]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    set x := overlap (Ψ i) (Ψ j)
    have hx_lt : x < 1 := (overlap_le_coherence Ψ hij).trans_lt hΨ_lt
    have hx_nn : 0 ≤ x := overlap_nonneg _ _
    have hD_pos : 0 < chordalDistance x := chordalDistance_pos_of_lt_one hx_nn hx_lt
    have hmin_nn : 0 ≤ min x (1 - ε) := le_min hx_nn (by linarith)
    have hmin_le : min x (1 - ε) ≤ x := min_le_left _ _
    have hmin_sq : (min x (1 - ε)) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hmin_nn hmin_le 2
    have hD_le : chordalDistance x ≤ chordalDistance (min x (1 - ε)) := by
      rw [chordalDistance_def, chordalDistance_def]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by norm_num)
    exact Real.rpow_le_rpow_of_nonpos hD_pos hD_le (by norm_num)
  have htrunc_le : truncatedRieszEnergy ε 1 Φ ≤ truncatedRieszEnergy ε 1 Ψ := by
    simpa only [truncatedRieszEnergy_def, overlapEnergy_def] using hmin Ψ hΨ
  linarith

/-! ### Exact `N = 2` Thomson Minimum -/

/-- Exact `N = 2` Thomson lower bound: any two distinct points on `S^2` have Thomson energy at
least `1`. -/
theorem one_le_thomsonEnergy_two {r : Fin 2 → EuclideanSpace ℝ (Fin 3)}
    (hr : IsSphereConfiguration r) (hinj : Function.Injective r) :
    1 ≤ thomsonEnergy r := by
  rw [thomsonEnergy_def, Fin.sum_univ_two]
  have he0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have he1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  rw [he0, he1, Finset.sum_singleton, Finset.sum_singleton, norm_sub_rev (r 1) (r 0)]
  have hne : r 0 ≠ r 1 := fun h => absurd (hinj h) (by decide)
  have hpos : 0 < ‖r 0 - r 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hle2 : ‖r 0 - r 1‖ ≤ 2 := by
    calc
      ‖r 0 - r 1‖ ≤ ‖r 0‖ + ‖r 1‖ := norm_sub_le _ _
      _ = 1 + 1 := by rw [hr 0, hr 1]
      _ = 2 := by norm_num
  have hinv : (1 : ℝ) / 2 ≤ (‖r 0 - r 1‖)⁻¹ := by
    rw [one_div]
    exact inv_anti₀ hpos hle2
  linarith

/-- Antipodal poles `![blochVector ketZero, blochVector ketOne]` attain the exact `N = 2` Thomson
minimum `1`. -/
theorem thomsonEnergy_antipodal_poles :
    thomsonEnergy ![blochVector ketZero, blochVector ketOne] = 1 := by
  have hunit : IsUnitNormVectors ![ketZero, ketOne] := by
    rw [isUnitNormVectors_iff]
    intro i
    fin_cases i
    · exact norm_ketZero
    · exact norm_ketOne
  have hfun : (fun i : Fin 2 => blochVector (![ketZero, ketOne] i)) =
      ![blochVector ketZero, blochVector ketOne] := by
    ext i
    fin_cases i <;> rfl
  rw [← hfun, thomsonEnergy_blochVector_eq_rieszEnergy hunit, rieszEnergy_def, Fin.sum_univ_two]
  have he0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have he1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  rw [he0, he1, Finset.sum_singleton, Finset.sum_singleton]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [overlap_comm ketOne ketZero]
  have hov : overlap ketZero ketOne = 0 := by
    rw [overlap_def, EuclideanSpace.inner_eq_star_dotProduct]
    simp [ketZero, ketOne, dotProduct, Fin.sum_univ_two]
  simp [hov, chordalDistance_zero]
  norm_num

/-- **Section 3.1 (`N = 2` witness)**: antipodal poles `(N, S)` form a global `2`-electron
Thomson minimizer on `S^2` (corresponding to the computational basis `{|0⟩, |1⟩}` of `ℂ^2`). -/
theorem isThomsonMinimizer_antipodal_poles :
    IsThomsonMinimizer ![blochVector ketZero, blochVector ketOne] := by
  refine ⟨fun i => by fin_cases i <;> [exact norm_blochVector_eq_one norm_ketZero;
      exact norm_blochVector_eq_one norm_ketOne], fun i j hij => ?_, fun r' hr' hinj' => ?_⟩
  · fin_cases i <;> fin_cases j
    · rfl
    · exfalso
      have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hij
      change blochVector ketZero 2 = blochVector ketOne 2 at h2
      rw [blochVector_ketZero, blochVector_ketOne] at h2
      norm_num at h2
    · exfalso
      have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hij
      change blochVector ketOne 2 = blochVector ketZero 2 at h2
      rw [blochVector_ketZero, blochVector_ketOne] at h2
      norm_num at h2
    · rfl
  · rw [thomsonEnergy_antipodal_poles]
    exact one_le_thomsonEnergy_two hr' hinj'

end Papers.arxiv_2504_21084
