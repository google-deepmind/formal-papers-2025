module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Langer, Richard Löscher, Olaf
   Steinbach, Huidong Yang, "State-based nested iteration solution of optimal control problems
   with PDE constraints", arXiv:2505.19062v1, https://arxiv.org/abs/2505.19062. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/
public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.SimplicialSobolev
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Poisson
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ConjugateGradient
public import PaperLib.NumericalAnalysis.LinearAlgebra.Preconditioning
public import Papers.arxiv_2505_19062.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
/-! # Algebraic Solvers, Spectral Equivalence, PCG Rates, and Nested Iteration
Formalizes Sections 2.4, 3.5, and 3.6 of Langer, Löscher, Steinbach, and Yang (`arXiv:2505.19062`),
general-`d` assembled simplicial mass-lumping and Lemma 7 inverse-inequality reductions (including
conforming `d`-simplex `P_1` inverse bounds), plus a concrete 1D `P_1` instantiation, under standard
Lean axioms.
## Formalization Notes
1. In Eq. (2.32), `B_h` is `N × M` (`Fin N × Fin M`).
2. In Algorithm 1's fallback return, `(c_L, y_L, e_L, y_L)` should be `(c_L, ũ_L, e_L, y_L)`.
3. In Remark 2 (Eq. (3.19)), upper constant `1` holds against element-lumped
   `∑_ℓ R_ℓᵀ lump(M_{τ_ℓ}) R_ℓ` (`3/8 > 1/3` for `m = 1` interior node on `(0, 1)`). -/
public section
noncomputable section
open Matrix Polynomial
open scoped InnerProductSpace MatrixOrder
namespace Papers.arxiv_2505_19062

section AlgebraicSystems
variable {H_Y Y : Type*} [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
/-- Discrete regularized state system matrix `S_{ρh} = M_h + ρ • D_h`. -/
def stateSystemMatrix {M : ℕ} (ι_Y : Y →L[ℝ] H_Y) (D : Y →L[ℝ] StrongDual ℝ Y) (ρ : ℝ)
    (Φ : Fin M → Y) : Matrix (Fin M) (Fin M) ℝ := Matrix.gramMass ι_Y.toLinearMap Φ +
  ρ • Matrix.galerkinStiffness ((ContinuousLinearMap.coeLM ℝ).comp D.toLinearMap) Φ
/-- Entry formula for `stateSystemMatrix`. -/
@[simp] theorem stateSystemMatrix_apply {M : ℕ} (ι_Y : Y →L[ℝ] H_Y) (D : Y →L[ℝ] StrongDual ℝ Y)
    (ρ : ℝ) (Φ : Fin M → Y) (i j : Fin M) :
    stateSystemMatrix ι_Y D ρ Φ i j = ⟪ι_Y (Φ j), ι_Y (Φ i)⟫_ℝ + ρ * D (Φ j) (Φ i) := by rfl
/-- Discrete right-hand side vector `yBar_h[i] = ⟨yBar, ι_Y (Φ i)⟩_{H_Y}`. -/
def stateRhsVec {M : ℕ} (ι_Y : Y →L[ℝ] H_Y) (Φ : Fin M → Y) (yBar : H_Y) : Fin M → ℝ :=
  fun i ↦ ⟪yBar, ι_Y (Φ i)⟫_ℝ
/-- Component formula for `stateRhsVec`. -/
@[simp] theorem stateRhsVec_apply {M : ℕ} (ι_Y : Y →L[ℝ] H_Y) (Φ : Fin M → Y) (yBar : H_Y)
    (i : Fin M) : stateRhsVec ι_Y Φ yBar i = ⟪yBar, ι_Y (Φ i)⟫_ℝ := by rfl
/-- Symmetric positive definiteness of `S_{ρh} = M_h + ρ • D_h`. -/
theorem posDef_stateSystemMatrix {M : ℕ} (ι_Y : Y →L[ℝ] H_Y) {D : Y →L[ℝ] StrongDual ℝ Y}
    (hDsym : ∀ u v : Y, D u v = D v u) (hD : IsCoercive D) {ρ : ℝ} (hρ : 0 < ρ)
    {Φ : Fin M → Y} (hli : LinearIndependent ℝ Φ) : (stateSystemMatrix ι_Y D ρ Φ).PosDef := by
  obtain ⟨α, hα, hcoer⟩ := hD
  have hSymm : (stateSystemMatrix ι_Y D ρ Φ).IsSymm := (Matrix.isSymm_gramMass ι_Y.toLinearMap
    Φ).add ((Matrix.isSymm_galerkinStiffness Φ hDsym).smul ρ)
  have hK := Matrix.posDef_galerkinStiffness
    (a := (ContinuousLinearMap.coeLM ℝ).comp D.toLinearMap)
    hli (fun u _ v _ ↦ hDsym u v) hα (fun w _ ↦ by simpa [sq, mul_assoc] using hcoer w)
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hSymm) fun c hc ↦ ?_
  rw [star_trivial]; change 0 < dotProduct c ((_ + ρ • Matrix.galerkinStiffness _ Φ) *ᵥ c)
  rw [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    Matrix.dotProduct_mulVec_gramMass_self]
  linarith [sq_nonneg ‖ι_Y.toLinearMap (∑ j, c j • Φ j)‖,
    mul_pos hρ (by simpa [star_trivial] using hK.dotProduct_mulVec_pos hc)]
/-- Galerkin isomorphism between `galerkinStateSolution` and `S_{ρh} c = yBar_h`. -/
theorem galerkinStateSolution_coord_iff {M : ℕ} (ι_Y : Y →L[ℝ] H_Y)
    (D : Y →L[ℝ] StrongDual ℝ Y) (hD : IsCoercive D) (ρ : ℝ) (hρ : 0 < ρ) (Φ : Fin M → Y)
    [CompleteSpace ↥(Submodule.span ℝ (Set.range Φ))] (yBar : H_Y) (c : Fin M → ℝ) :
    (galerkinStateSolution ι_Y D hD ρ hρ (Submodule.span ℝ (Set.range Φ)) yBar : Y) =
        ∑ j, c j • Φ j ↔ stateSystemMatrix ι_Y D ρ Φ *ᵥ c = stateRhsVec ι_Y Φ yBar := by
  have hrow : ∀ i : Fin M, (stateSystemMatrix ι_Y D ρ Φ *ᵥ c) i =
      ⟪ι_Y (∑ j, c j • Φ j), ι_Y (Φ i)⟫_ℝ + ρ * D (∑ j, c j • Φ j) (Φ i) := fun i ↦ by
    change ((Matrix.gramMass ι_Y.toLinearMap Φ + ρ • Matrix.galerkinStiffness _ Φ) *ᵥ c) i = _
    rw [add_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec_galerkinStiffness_apply]; congr 1
    simp only [mulVec, dotProduct, Matrix.gramMass_apply, map_sum, map_smul, sum_inner,
      real_inner_smul_left]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  refine ⟨fun heq ↦ funext fun i ↦ by
      rw [hrow i, stateRhsVec_apply, ← heq]
      exact galerkinStateSolution_vf ι_Y D hD ρ hρ _ yBar (Submodule.subset_span ⟨i, rfl⟩),
    fun hsys ↦ ?_⟩
  have hvf : ∀ v ∈ Submodule.span ℝ (Set.range Φ),
      ⟪ι_Y (∑ j, c j • Φ j), ι_Y v⟫_ℝ + ρ * D (∑ j, c j • Φ j) v = ⟪yBar, ι_Y v⟫_ℝ := fun v hv ↦
    Submodule.span_induction (by rintro _ ⟨i, rfl⟩; simpa [hrow i] using congr_fun hsys i)
      (by simp) (fun _ _ _ _ hx hy ↦ by simp only [map_add, inner_add_right]; linarith)
      (fun a _ _ hx ↦ by
        simp only [map_smul, real_inner_smul_right, smul_eq_mul]; linear_combination a * hx) hv
  have hmem : ∑ j, c j • Φ j ∈ Submodule.span ℝ (Set.range Φ) :=
    Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  exact (congr_arg Subtype.val
    (eq_galerkinStateSolution ι_Y D hD ρ hρ _ (y_h := ⟨_, hmem⟩) hvf)).symm

section ControlSystem
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
/-- Petrov–Galerkin control mass matrix `MBar_h[i, j] = Ψ j (Φ_X i)`. -/
def controlMassMatrix {N : ℕ} (Ψ : Fin N → StrongDual ℝ X) (Φ_X : Fin N → X) :
    Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ Ψ j (Φ_X i)
/-- Entry formula for `controlMassMatrix`. -/
@[simp] theorem controlMassMatrix_apply {N : ℕ} (Ψ : Fin N → StrongDual ℝ X) (Φ_X : Fin N → X)
    (i j : Fin N) : controlMassMatrix Ψ Φ_X i j = Ψ j (Φ_X i) := by rfl
/-- Discrete state-to-control operator matrix `B_h[i, j] = B (Φ_Y j) (Φ_X i)`. -/
def controlOpMatrix {M N : ℕ} (B : Y →L[ℝ] StrongDual ℝ X) (Φ_X : Fin N → X) (Φ_Y : Fin M → Y) :
    Matrix (Fin N) (Fin M) ℝ := Matrix.of fun i j ↦ B (Φ_Y j) (Φ_X i)
/-- Entry formula for `controlOpMatrix`. -/
@[simp] theorem controlOpMatrix_apply {M N : ℕ} (B : Y →L[ℝ] StrongDual ℝ X) (Φ_X : Fin N → X)
    (Φ_Y : Fin M → Y) (i : Fin N) (j : Fin M) :
    controlOpMatrix B Φ_X Φ_Y i j = B (Φ_Y j) (Φ_X i) := by rfl
/-- Petrov–Galerkin control recovery isomorphism with `MBar_h *ᵥ u = B_h *ᵥ y`. -/
theorem controlRecovery_coord_iff {M N : ℕ} (B : Y →L[ℝ] StrongDual ℝ X)
    (Ψ : Fin N → StrongDual ℝ X) (Φ_X : Fin N → X) (Φ_Y : Fin M → Y) (u : Fin N → ℝ)
    (y : Fin M → ℝ) : (∀ x_h ∈ Submodule.span ℝ (Set.range Φ_X),
      (∑ j, u j • Ψ j) x_h = B (∑ j, y j • Φ_Y j) x_h) ↔
        controlMassMatrix Ψ Φ_X *ᵥ u = controlOpMatrix B Φ_X Φ_Y *ᵥ y := by
  have hL : ∀ i, (controlMassMatrix Ψ Φ_X *ᵥ u) i = (∑ j, u j • Ψ j) (Φ_X i) := fun i ↦ by
    simp only [mulVec, dotProduct, controlMassMatrix_apply, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hR : ∀ i, (controlOpMatrix B Φ_X Φ_Y *ᵥ y) i = B (∑ j, y j • Φ_Y j) (Φ_X i) := fun i ↦ by
    simp only [mulVec, dotProduct, controlOpMatrix_apply, map_sum, map_smul, FunLike.coe_sum,
      Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  refine ⟨fun hvf ↦ funext fun i ↦ by
      rw [hL i, hR i]; exact hvf _ (Submodule.subset_span ⟨i, rfl⟩),
    fun hsys x_h hx ↦ Submodule.span_induction
      (by rintro _ ⟨i, rfl⟩; simpa [hL i, hR i] using congr_fun hsys i) (by simp)
      (fun _ _ _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])
      (fun _ _ _ hx ↦ by simp only [map_smul, hx]) hx⟩
/-- Restriction of the duality pairing `X* × X → ℝ` to discrete subspaces `U_h` and `X_h`. -/
def discreteControlPairing (U_h : Submodule ℝ (StrongDual ℝ X)) (X_h : Submodule ℝ X) :
    U_h →L[ℝ] StrongDual ℝ X_h :=
  ((ContinuousLinearMap.compL ℝ X_h X ℝ).flip X_h.subtypeL).comp U_h.subtypeL
/-- Invertibility of `MBar_h` under linear independence of `Ψ` and discrete inf–sup. -/
theorem isUnit_controlMassMatrix {N : ℕ} {Ψ : Fin N → StrongDual ℝ X} {Φ_X : Fin N → X}
    (hli : LinearIndependent ℝ Ψ) {c_S : ℝ}
    (hinfSup : (discreteControlPairing (Submodule.span ℝ (Set.range Ψ))
      (Submodule.span ℝ (Set.range Φ_X))).SatisfiesInfSupWith c_S) :
    IsUnit (controlMassMatrix Ψ Φ_X) := by
  refine Matrix.mulVec_injective_iff_isUnit.mp fun u₁ u₂ hu ↦ ?_
  have hzero : controlMassMatrix Ψ Φ_X *ᵥ (u₁ - u₂) = 0 := by rw [mulVec_sub, hu, sub_self]
  set w : StrongDual ℝ X := ∑ j, (u₁ - u₂) j • Ψ j
  have hw : w ∈ Submodule.span ℝ (Set.range Ψ) :=
    Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hpair : discreteControlPairing (Submodule.span ℝ (Set.range Ψ))
      (Submodule.span ℝ (Set.range Φ_X)) ⟨w, hw⟩ = 0 := by
    ext ⟨x_h, hx⟩; change w x_h = 0
    refine Submodule.span_induction (by
      rintro _ ⟨i, rfl⟩
      have hwi : w (Φ_X i) = (controlMassMatrix Ψ Φ_X *ᵥ (u₁ - u₂)) i := by
        simp only [w, mulVec, dotProduct, controlMassMatrix_apply, FunLike.coe_sum,
          Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
      rw [hwi, congr_fun hzero i, Pi.zero_apply]) (by simp)
      (fun _ _ _ _ h₁ h₂ ↦ by simp [map_add, h₁, h₂])
      (fun _ _ _ hx ↦ by simp [map_smul, hx]) hx
  exact sub_eq_zero.mp (funext fun j ↦ Fintype.linearIndependent_iff.mp hli (u₁ - u₂)
    (congr_arg Subtype.val (hinfSup.injective (hpair.trans (map_zero _).symm))) j)
end ControlSystem
end AlgebraicSystems

section SpectralEquivalenceAndPCG
variable {I : Type*} [Fintype I]
/-- Spectral equivalence `c₁ C ≤ S ≤ c₂ C` in the quadratic-form order on `I → ℝ`. -/
def IsSpectrallyEquivalent (C S : Matrix I I ℝ) (c₁ c₂ : ℝ) : Prop :=
  0 < c₁ ∧ ∀ v : I → ℝ, c₁ * dotProduct v (C *ᵥ v) ≤ dotProduct v (S *ᵥ v) ∧
    dotProduct v (S *ᵥ v) ≤ c₂ * dotProduct v (C *ᵥ v)
/-- Characterization of `IsSpectrallyEquivalent`. -/
theorem isSpectrallyEquivalent_iff {C S : Matrix I I ℝ} {c₁ c₂ : ℝ} :
    IsSpectrallyEquivalent C S c₁ c₂ ↔ 0 < c₁ ∧ ∀ v : I → ℝ,
      c₁ * dotProduct v (C *ᵥ v) ≤ dotProduct v (S *ᵥ v) ∧
        dotProduct v (S *ᵥ v) ≤ c₂ * dotProduct v (C *ᵥ v) := by rfl
/-- The Chebyshev contraction parameter `q(κ) = (√κ - 1) / (√κ + 1)`. -/
def chebyshevFactor (κ : ℝ) : ℝ := (Real.sqrt κ - 1) / (Real.sqrt κ + 1)
/-- The exact `n`-step PCG Chebyshev reduction factor `2 q^n / (1 + q^(2n))`. -/
def pcgReductionFactor (κ : ℝ) (n : ℕ) : ℝ :=
  2 * chebyshevFactor κ ^ n / (1 + chebyshevFactor κ ^ (2 * n))
/-- Monotonicity of `pcgReductionFactor` in `κ ≥ 1`. -/
theorem pcgReductionFactor_mono {κ₁ κ₂ : ℝ} (h₁ : 1 ≤ κ₁) (hle : κ₁ ≤ κ₂) (n : ℕ) :
    pcgReductionFactor κ₁ n ≤ pcgReductionFactor κ₂ n := by
  change 2 * chebyshevFactor κ₁ ^ n / (1 + chebyshevFactor κ₁ ^ (2 * n)) ≤
    2 * chebyshevFactor κ₂ ^ n / (1 + chebyshevFactor κ₂ ^ (2 * n))
  have hsq1 : 1 ≤ Real.sqrt κ₁ := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h₁
  have hq1_nn : 0 ≤ chebyshevFactor κ₁ := div_nonneg (sub_nonneg.mpr hsq1) (by positivity)
  have hq2_lt : chebyshevFactor κ₂ < 1 := by
    change (Real.sqrt κ₂ - 1) / (Real.sqrt κ₂ + 1) < 1; rw [div_lt_one (by positivity)]; linarith
  have hq_le : chebyshevFactor κ₁ ≤ chebyshevFactor κ₂ := by
    change (Real.sqrt κ₁ - 1) / _ ≤ (Real.sqrt κ₂ - 1) / _
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.sqrt_le_sqrt hle, Real.sqrt_nonneg κ₁, Real.sqrt_nonneg κ₂]
  set a := chebyshevFactor κ₁ ^ n; set b := chebyshevFactor κ₂ ^ n
  have hab := pow_le_pow_left₀ hq1_nn hq_le n; have ha_nn := pow_nonneg hq1_nn n
  have hb_le : b ≤ 1 := pow_le_one₀ (hq1_nn.trans hq_le) hq2_lt.le
  rw [show chebyshevFactor κ₁ ^ (2 * n) = a ^ 2 by rw [mul_comm, pow_mul],
    show chebyshevFactor κ₂ ^ (2 * n) = b ^ 2 by rw [mul_comm, pow_mul],
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [show a * b ≤ 1 by nlinarith]
private lemma dotProduct_mulVec_symm_conj {A B : Matrix I I ℝ} (hA : A.IsSymm) (w : I → ℝ) :
    dotProduct w ((A * B * A) *ᵥ w) = dotProduct (A *ᵥ w) (B *ᵥ (A *ᵥ w)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← Matrix.vecMul_transpose A w, hA.eq]

section DecidablePrecond
variable [DecidableEq I]
/-- Symmetrically preconditioned matrix `C⁻¹/² * S * C⁻¹/²` for SPD preconditioner `C`. -/
def precondMatrix (C S : Matrix I I ℝ) : Matrix I I ℝ := (CFC.sqrt C)⁻¹ * S * (CFC.sqrt C)⁻¹
private lemma sqrt_props {C : Matrix I I ℝ} (hC : C.PosDef) :
    (CFC.sqrt C).IsHermitian ∧ CFC.sqrt C * CFC.sqrt C = C ∧
      IsUnit (CFC.sqrt C) ∧ (CFC.sqrt C)⁻¹.IsSymm := by
  have hC_nn : 0 ≤ C := hC.posSemidef.nonneg
  have hH : (CFC.sqrt C).IsHermitian := by simpa using (CFC.sqrt_nonneg C).1
  have hdet : (CFC.sqrt C).det ≠ 0 := by
    rw [hC.posSemidef.det_sqrt, RCLike.sqrt_of_nonneg hC.posSemidef.det_nonneg]
    exact (Real.sqrt_pos.mpr hC.det_pos).ne'
  exact ⟨hH, by rw [← sq, CFC.sq_sqrt C hC_nn],
    (CFC.sqrt C).isUnit_iff_isUnit_det.mpr hdet.isUnit,
    by rw [IsSymm, Matrix.transpose_nonsing_inv, hH.isSymm.eq]⟩
private lemma toEucl_mul (A B : Matrix I I ℝ) (v : EuclideanSpace ℝ I) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
private lemma precond_quad_pullback {C S : Matrix I I ℝ} (hC : C.PosDef) (w : I → ℝ) :
    dotProduct w (precondMatrix C S *ᵥ w) =
      dotProduct ((CFC.sqrt C)⁻¹ *ᵥ w) (S *ᵥ ((CFC.sqrt C)⁻¹ *ᵥ w)) ∧
    dotProduct ((CFC.sqrt C)⁻¹ *ᵥ w) (C *ᵥ ((CFC.sqrt C)⁻¹ *ᵥ w)) = dotProduct w w := by
  let L := CFC.sqrt C; have ⟨_, hLL, hU, hSinv⟩ := sqrt_props hC
  have hdet : IsUnit L.det := (L.isUnit_iff_isUnit_det).mp hU
  refine ⟨dotProduct_mulVec_symm_conj hSinv w, ?_⟩
  have h1 : dotProduct (L⁻¹ *ᵥ w) (C *ᵥ (L⁻¹ *ᵥ w)) =
      dotProduct w ((L⁻¹ * (L * L) * L⁻¹) *ᵥ w) := by rw [hLL, dotProduct_mulVec_symm_conj hSinv]
  rw [h1, ← Matrix.mul_assoc L⁻¹ L L, Matrix.nonsing_inv_mul L hdet, Matrix.one_mul,
    Matrix.mul_nonsing_inv L hdet, one_mulVec]
/-- Symmetry of `precondMatrix C S` for SPD `C` and symmetric `S`. -/
theorem isSymm_precondMatrix {C S : Matrix I I ℝ} (hC : C.PosDef) (hS : S.IsSymm) :
    (precondMatrix C S).IsSymm := by
  simpa [precondMatrix, (sqrt_props hC).2.2.2.eq] using Matrix.isSymm_symmPrecond hS (CFC.sqrt C)
/-- Positive definiteness of `precondMatrix C S` when `C` and `S` are positive definite. -/
theorem posDef_precondMatrix {C S : Matrix I I ℝ} (hC : C.PosDef) (hS : S.PosDef) :
    (precondMatrix C S).PosDef := by
  have ⟨_, _, hU, hSinv⟩ := sqrt_props hC
  simpa [precondMatrix, hSinv.eq] using Matrix.posDef_symmPrecond hS hU
/-- Every eigenvalue of `precondMatrix C S` lies in `[c₁, c₂]` under `c₁ C ≤ S ≤ c₂ C`. -/
theorem eigenvalues_precondMatrix_mem_Icc {C S : Matrix I I ℝ} (hC : C.PosDef) (hS : S.PosDef)
    {c₁ c₂ : ℝ} (heq : IsSpectrallyEquivalent C S c₁ c₂) (i : I) :
    (posDef_precondMatrix hC hS).isHermitian.eigenvalues i ∈ Set.Icc c₁ c₂ := by
  let hH := (posDef_precondMatrix hC hS).isHermitian; set w : I → ℝ := ⇑(hH.eigenvectorBasis i)
  have hw1 : dotProduct w w = 1 := by
    rw [show dotProduct w w = ∑ j, w j ^ 2 by simp [dotProduct, sq],
      ← EuclideanSpace.real_norm_sq_eq, hH.eigenvectorBasis.orthonormal.1 i, one_pow]
  have hquad : dotProduct w (precondMatrix C S *ᵥ w) = hH.eigenvalues i := by
    rw [hH.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul, hw1, mul_one]
  have ⟨hlo, hhi⟩ := heq.2 ((CFC.sqrt C)⁻¹ *ᵥ w)
  have ⟨hp1, hp2⟩ := precond_quad_pullback (S := S) hC w
  rw [hp2, ← hp1, hquad, hw1, mul_one] at hlo hhi; exact ⟨hlo, hhi⟩
/-- Condition-number bound `κ₂(C⁻¹/² S C⁻¹/²) ≤ c₂ / c₁` under `c₁ C ≤ S ≤ c₂ C`. -/
theorem spectralCond_precondMatrix_le [Nonempty I] {C S : Matrix I I ℝ}
    (hC : C.PosDef) (hS : S.PosDef) {c₁ c₂ : ℝ} (heq : IsSpectrallyEquivalent C S c₁ c₂) :
    (posDef_precondMatrix hC hS).spectralCond ≤ c₂ / c₁ :=
  (posDef_precondMatrix hC hS).spectralCond_le_of_rayleigh_bounds heq.1
    (fun w ↦ by
      have ⟨h1, h2⟩ := precond_quad_pullback (S := S) hC w; rw [h1, ← h2]; exact (heq.2 _).1)
    (fun w ↦ by
      have ⟨h1, h2⟩ := precond_quad_pullback (S := S) hC w; rw [h1, ← h2]; exact (heq.2 _).2)
private lemma chebyshev_T_eval_half_add_inv {z : ℝ} (hz : z ≠ 0) :
    ∀ k : ℕ, (Polynomial.Chebyshev.T ℝ k).eval ((z + z⁻¹) / 2) = (z ^ k + (z⁻¹) ^ k) / 2
  | 0 => by norm_num
  | 1 => by simp
  | k + 2 => by
    have hrec : Polynomial.Chebyshev.T ℝ ((k + 2 : ℕ) : ℤ) =
        2 * X * Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ) - Polynomial.Chebyshev.T ℝ k := by
      simpa only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, add_assoc] using
        Polynomial.Chebyshev.T_add_two ℝ k
    rw [hrec]; simp only [eval_sub, eval_mul, eval_ofNat, eval_X]
    rw [chebyshev_T_eval_half_add_inv hz (k + 1), chebyshev_T_eval_half_add_inv hz k]
    have h3 : z * (z⁻¹) ^ (k + 1) = (z⁻¹) ^ k := by
      rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hz, one_mul]
    have h4 : z⁻¹ * z ^ (k + 1) = z ^ k := by
      rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hz, one_mul]
    rw [pow_succ', pow_succ']; linear_combination h3 / 2 + h4 / 2
private lemma exists_residualPoly_exact_chebyshev {μ L : ℝ} (hμ : 0 < μ) (hμL : μ < L) (n : ℕ) :
    ∃ p ∈ Polynomial.residualPolySet ℝ n, ∀ t ∈ Set.Icc μ L,
      |p.eval t| ≤ pcgReductionFactor (L / μ) n := by
  let κ := L / μ; let q := chebyshevFactor κ; have hκ_gt : 1 < κ := (one_lt_div hμ).mpr hμL
  have hsqrt_gt : 1 < Real.sqrt κ := by rwa [Real.lt_sqrt zero_le_one, one_pow]
  have hq_pos : 0 < q := div_pos (sub_pos.mpr hsqrt_gt) (by positivity)
  have hsub_pos : 0 < L - μ := sub_pos.mpr hμL
  let ψ : ℝ[X] := C ((L + μ) / (L - μ)) - C (2 / (L - μ)) * X
  have hψ0 : ψ.eval 0 = (q⁻¹ + (q⁻¹)⁻¹) / 2 := by
    simp only [ψ, eval_sub, eval_C, eval_mul, eval_X, mul_zero, sub_zero, inv_inv, q,
      chebyshevFactor]
    have hsq : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt (by positivity)
    have hκ_sub : κ - 1 ≠ 0 := sub_ne_zero.mpr hκ_gt.ne'
    have hdiff : (Real.sqrt κ + 1) * (Real.sqrt κ - 1) = κ - 1 := by linear_combination hsq
    have hL : L = κ * μ := (div_mul_cancel₀ L hμ.ne').symm
    rw [show (L + μ) / (L - μ) = (κ + 1) / (κ - 1) by
      rw [hL]; field_simp [hμ.ne', hκ_sub], inv_div]
    field_simp [show Real.sqrt κ + 1 ≠ 0 by positivity, sub_ne_zero.mpr hsqrt_gt.ne', hκ_sub]
    linear_combination 2 * (κ + 1) * hdiff - 2 * (κ - 1) * hsq
  let Q : ℝ[X] := (Polynomial.Chebyshev.T ℝ n).comp ψ
  have hQ0 : Q.eval 0 = ((q⁻¹) ^ n + q ^ n) / 2 := by
    rw [eval_comp, hψ0, chebyshev_T_eval_half_add_inv (inv_ne_zero hq_pos.ne') n, inv_inv]
  have hQ0_pos : 0 < Q.eval 0 := by rw [hQ0]; positivity
  let p : ℝ[X] := C (Q.eval 0)⁻¹ * Q
  have hψ_deg : ψ.natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
  refine ⟨p, Polynomial.mem_residualPolySet_iff.mpr
    ⟨Polynomial.mem_degreeLE.mpr (degree_le_of_natDegree_le ((natDegree_C_mul_le _ _).trans
      (by rw [natDegree_comp, Polynomial.Chebyshev.natDegree_T ℝ n, Int.natAbs_natCast]
          exact (Nat.mul_le_mul_left n hψ_deg).trans (Nat.mul_one n).le))),
      by simp [p, inv_mul_cancel₀ hQ0_pos.ne']⟩, fun t ht ↦ ?_⟩
  rw [show p.eval t = (Q.eval 0)⁻¹ * (Polynomial.Chebyshev.T ℝ n).eval (ψ.eval t) by simp [p, Q],
    abs_mul, abs_of_pos (inv_pos.mpr hQ0_pos)]
  have hψt : |ψ.eval t| ≤ 1 := by
    rw [show ψ.eval t = (L + μ - 2 * t) / (L - μ) by
        simp only [ψ, eval_sub, eval_C, eval_mul, eval_X]; ring,
      abs_div, abs_of_pos hsub_pos, div_le_one hsub_pos, abs_le]
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hinv_eq : (Q.eval 0)⁻¹ = pcgReductionFactor κ n := by
    rw [hQ0]; change (((q⁻¹) ^ n + q ^ n) / 2)⁻¹ = 2 * q ^ n / (1 + q ^ (2 * n))
    rw [inv_pow, show q ^ (2 * n) = q ^ n * q ^ n by rw [two_mul, pow_add]]
    field_simp [pow_ne_zero n hq_pos.ne']
  exact (mul_le_mul_of_nonneg_left (Polynomial.Chebyshev.abs_eval_T_real_le_one n hψt)
    (inv_nonneg.mpr hQ0_pos.le)).trans_eq (by rw [mul_one, hinv_eq])
private lemma energyNorm_aeval_le_real {A : Matrix I I ℝ} (hA : A.PosDef) (p : ℝ[X])
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ i : I, |p.eval (hA.isHermitian.eigenvalues i)| ≤ M)
    (v : EuclideanSpace ℝ I) :
    A.energyNorm ((aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) p) v) ≤
      M * A.energyNorm v := by
  let hH := hA.isHermitian; let b := hH.eigenvectorBasis
  have hlin_b : ∀ i : I, A.toEuclideanLin (b i) = hH.eigenvalues i • b i := fun i ↦ by
    ext j; exact congr_fun (hH.mulVec_eigenvectorBasis i) j
  have haeval_b : ∀ (q : ℝ[X]) (i : I),
      (aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) q) (b i) =
        q.eval (hH.eigenvalues i) • b i := fun q i ↦ by
    induction q using Polynomial.induction_on' with
    | add _ _ hp₁ hp₂ => simp only [map_add, LinearMap.add_apply, eval_add, add_smul, hp₁, hp₂]
    | monomial k r =>
      have hpow : ∀ m : ℕ, (A.toEuclideanLin ^ m) (b i) = hH.eigenvalues i ^ m • b i := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [pow_succ', mul_apply_eq_comp, ihm, map_smul, hlin_b i, smul_smul, pow_succ]
      simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
        mul_apply_eq_comp, one_apply_eq_self, hpow, smul_smul, eval_monomial]
  have hrepr : ∀ (q : ℝ[X]) (w : EuclideanSpace ℝ I) (i : I),
      b.repr ((aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) q) w) i =
        q.eval (hH.eigenvalues i) * b.repr w i := fun q w i ↦ by
    rw [b.repr_apply_apply]; conv_lhs => rw [← b.sum_repr w]
    simp only [map_sum, map_smul, haeval_b, smul_smul, inner_sum, real_inner_smul_right,
      orthonormal_iff_ite.mp b.orthonormal]; simp [mul_comm]
  have hquad : ∀ w : EuclideanSpace ℝ I,
      RCLike.re ⟪w, A.toEuclideanLin w⟫_ℝ = ∑ i, hH.eigenvalues i * (b.repr w i) ^ 2 := fun w ↦ by
    change ⟪w, A.toEuclideanLin w⟫_ℝ = _
    rw [← b.repr.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simp only [dotProduct, show ∀ i, b.repr (A.toEuclideanLin w) i =
      hH.eigenvalues i * b.repr w i from fun i ↦ by simpa using hrepr X w i]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [Matrix.energyNorm_def, Matrix.energyNorm_def, hquad, hquad, ← Real.sqrt_sq hM0,
    ← Real.sqrt_mul (sq_nonneg M)]
  refine Real.sqrt_le_sqrt ?_; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [hrepr p v i]
  have hsq : p.eval (hH.eigenvalues i) ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM i) 2
  nlinarith [sq_nonneg (b.repr v i),
    mul_le_mul_of_nonneg_left hsq (hA.posSemidef.eigenvalues_nonneg i)]
/-- Exact Chebyshev CG convergence bound with factor `2 q^n / (1 + q^(2n))` on `[μ, L]`. -/
theorem energyNorm_cgIterate_sub_le_exact_chebyshev {A : Matrix I I ℝ} (hA : A.PosDef)
    {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (heig : ∀ i : I, hA.isHermitian.eigenvalues i ∈ Set.Icc μ L)
    (b x₀ : EuclideanSpace ℝ I) (n : ℕ) :
    let x_star := A⁻¹.toEuclideanLin b
    A.energyNorm (A.cgIterate b x₀ n - x_star) ≤
      pcgReductionFactor (L / μ) n * A.energyNorm (x₀ - x_star) := by
  intro x_star; rcases eq_or_ne n 0 with rfl | hn0
  · rw [Matrix.cgIterate_zero]; change _ ≤ 2 * _ ^ 0 / (1 + _ ^ (2 * 0)) * _; norm_num
  rcases eq_or_lt_of_le hμL with rfl | hlt
  · have hq0 : chebyshevFactor (μ / μ) = 0 := by
      change (Real.sqrt (μ / μ) - 1) / _ = 0
      rw [div_self hμ.ne', Real.sqrt_one, sub_self, zero_div]
    rw [show pcgReductionFactor (μ / μ) n = 0 by
      change 2 * chebyshevFactor (μ / μ) ^ n / _ = 0; rw [hq0, zero_pow hn0]; norm_num, zero_mul]
    let p : ℝ[X] := 1 - C μ⁻¹ * X
    have hp_mem : p ∈ Polynomial.residualPolySet ℝ n :=
      Polynomial.mem_residualPolySet_iff_exists_degreeLT.mpr ⟨C μ⁻¹,
        Polynomial.mem_degreeLT.mpr (degree_C_le.trans_lt
          (WithBot.coe_lt_coe.mpr (Nat.pos_of_ne_zero hn0))), by simp [p, mul_comm X]⟩
    have hp_eval : ∀ i : I, |p.eval (hA.isHermitian.eigenvalues i)| ≤ 0 := fun i ↦ by
      rw [le_antisymm (heig i).2 (heig i).1]; simp [p, inv_mul_cancel₀ hμ.ne']
    exact ((Matrix.isLeast_energyNorm_cgIterate_sub hA b x₀ n).2 ⟨p, hp_mem, rfl⟩).trans
      (by simpa using energyNorm_aeval_le_real hA p le_rfl hp_eval (x₀ - x_star))
  · obtain ⟨p, hp_mem, hp_bound⟩ := exists_residualPoly_exact_chebyshev hμ hlt n
    have h1 : 1 ≤ Real.sqrt (L / μ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ((one_le_div hμ).mpr hlt.le)
    have hq_nn : 0 ≤ chebyshevFactor (L / μ) := div_nonneg (sub_nonneg.mpr h1) (by positivity)
    exact ((Matrix.isLeast_energyNorm_cgIterate_sub hA b x₀ n).2 ⟨p, hp_mem, rfl⟩).trans
      (energyNorm_aeval_le_real hA p (by change 0 ≤ 2 * _ / _; positivity)
        (fun i ↦ hp_bound _ (heig i)) (x₀ - x_star))
/-- The `n`-th Preconditioned Conjugate Gradient (PCG) iterate for `S x = b` with SPD `C`. -/
def pcgIterate (C S : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (n : ℕ) : EuclideanSpace ℝ I :=
  (CFC.sqrt C)⁻¹.toEuclideanLin ((precondMatrix C S).cgIterate ((CFC.sqrt C)⁻¹.toEuclideanLin b)
    ((CFC.sqrt C).toEuclideanLin x₀) n)
/-- Energy-norm isometry between `S` and `precondMatrix C S` under `C^{1/2}`. -/
theorem energyNorm_precondMatrix_eq {C S : Matrix I I ℝ} (hC : C.PosDef)
    (v : EuclideanSpace ℝ I) :
    (precondMatrix C S).energyNorm ((CFC.sqrt C).toEuclideanLin v) = S.energyNorm v := by
  have ⟨hH, _, hU, _⟩ := sqrt_props hC
  have hdet : IsUnit (CFC.sqrt C).det := ((CFC.sqrt C).isUnit_iff_isUnit_det).mp hU
  rw [Matrix.energyNorm_def, Matrix.energyNorm_def]; congr 1
  change ⟪(CFC.sqrt C).toEuclideanLin v,
    ((CFC.sqrt C)⁻¹ * S * (CFC.sqrt C)⁻¹).toEuclideanLin _⟫_ℝ = ⟪v, S.toEuclideanLin v⟫_ℝ
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hH.eq,
    ← toEucl_mul, ← toEucl_mul, ← Matrix.mul_assoc (CFC.sqrt C), ← Matrix.mul_assoc (CFC.sqrt C),
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]
/-- Exact PCG iteration error bound in the `S`-energy norm using `κ = κ₂(C⁻¹/² S C⁻¹/²)`. -/
theorem energyNorm_pcgIterate_sub_le_spectralCond [Nonempty I] {C S : Matrix I I ℝ}
    (hC : C.PosDef) (hS : S.PosDef) (b x₀ : EuclideanSpace ℝ I) (n : ℕ) :
    let x_star := S⁻¹.toEuclideanLin b
    S.energyNorm (pcgIterate C S b x₀ n - x_star) ≤
      pcgReductionFactor (posDef_precondMatrix hC hS).spectralCond n *
        S.energyNorm (x₀ - x_star) := by
  intro x_star; have hP := posDef_precondMatrix hC hS
  have hdetP := ((precondMatrix C S).isUnit_iff_isUnit_det).mp hP.isUnit
  have hdetS := (S.isUnit_iff_isUnit_det).mp hS.isUnit
  have hdetL := ((CFC.sqrt C).isUnit_iff_isUnit_det).mp (sqrt_props hC).2.2.1
  have hinv_eq : (precondMatrix C S)⁻¹.toEuclideanLin ((CFC.sqrt C)⁻¹.toEuclideanLin b) =
      (CFC.sqrt C).toEuclideanLin x_star := by
    have hmul : (precondMatrix C S).toEuclideanLin ((CFC.sqrt C).toEuclideanLin x_star) =
        (CFC.sqrt C)⁻¹.toEuclideanLin b := by
      change ((CFC.sqrt C)⁻¹ * S * (CFC.sqrt C)⁻¹).toEuclideanLin
        ((CFC.sqrt C).toEuclideanLin (S⁻¹.toEuclideanLin b)) = _
      rw [← toEucl_mul, ← toEucl_mul, Matrix.mul_assoc ((CFC.sqrt C)⁻¹ * S),
        Matrix.nonsing_inv_mul _ hdetL, Matrix.mul_one, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hdetS, Matrix.mul_one]
    rw [← hmul, ← toEucl_mul, Matrix.nonsing_inv_mul _ hdetP]; simp [Matrix.toEuclideanLin]
  let hS_symm := hP.isHermitian.isSymm
  have heig : ∀ i : I, hP.isHermitian.eigenvalues i ∈
      Set.Icc hS_symm.minEigenvalue hS_symm.maxEigenvalue := fun i ↦
    ⟨csInf_le (Set.finite_range _).bddBelow ⟨i, rfl⟩,
      le_csSup (Set.finite_range _).bddAbove ⟨i, rfl⟩⟩
  have hbound := energyNorm_cgIterate_sub_le_exact_chebyshev hP hP.isSymm_minEigenvalue_pos
    hS_symm.minEigenvalue_le_maxEigenvalue heig
    ((CFC.sqrt C)⁻¹.toEuclideanLin b) ((CFC.sqrt C).toEuclideanLin x₀) n
  dsimp only at hbound
  rw [← Matrix.PosDef.spectralCond_def hP, hinv_eq, ← map_sub, energyNorm_precondMatrix_eq hC]
    at hbound
  refine le_trans ?_ hbound; rw [← energyNorm_precondMatrix_eq hC, map_sub]
  change (precondMatrix C S).energyNorm
    ((CFC.sqrt C).toEuclideanLin ((CFC.sqrt C)⁻¹.toEuclideanLin _) - _) ≤ _
  rw [← toEucl_mul, Matrix.mul_nonsing_inv _ hdetL]; simp [Matrix.toEuclideanLin]
/-- Exact PCG iteration error bound in the `S`-energy norm under `c₁ C ≤ S ≤ c₂ C`. -/
theorem energyNorm_pcgIterate_sub_le_of_isSpectrallyEquivalent [Nonempty I]
    {C S : Matrix I I ℝ} (hC : C.PosDef) (hS : S.PosDef) {c₁ c₂ : ℝ}
    (heq : IsSpectrallyEquivalent C S c₁ c₂) (b x₀ : EuclideanSpace ℝ I) (n : ℕ) :
    let x_star := S⁻¹.toEuclideanLin b
    S.energyNorm (pcgIterate C S b x₀ n - x_star) ≤
      pcgReductionFactor (c₂ / c₁) n * S.energyNorm (x₀ - x_star) :=
  (energyNorm_pcgIterate_sub_le_spectralCond hC hS b x₀ n).trans (mul_le_mul_of_nonneg_right
    (pcgReductionFactor_mono (posDef_precondMatrix hC hS).one_le_spectralCond
      (spectralCond_precondMatrix_le hC hS heq) n) (S.energyNorm_nonneg _))
end DecidablePrecond
end SpectralEquivalenceAndPCG

section NestedIterationAndControlCost
private def nestedIterationLoopAux {L : ℕ} (err cost targetNorm : Fin L → ℝ)
    (c_cost ε : ℝ) (k : ℕ) (hk : k < L) : Fin L :=
  if c_cost < cost ⟨k, hk⟩ ∨ err ⟨k, hk⟩ ≤ ε * targetNorm ⟨k, hk⟩ then ⟨k, hk⟩
  else if hnext : k + 1 < L then nestedIterationLoopAux err cost targetNorm c_cost ε (k + 1) hnext
  else ⟨k, hk⟩
termination_by L - k
/-- Accuracy- and cost-controlled nested iteration loop returning stopping level `ℓ : Fin L`. -/
def nestedIterationLoop (L : ℕ) (hL : 0 < L) (err cost targetNorm : Fin L → ℝ)
    (c_cost ε : ℝ) : Fin L := nestedIterationLoopAux err cost targetNorm c_cost ε 0 hL
private lemma nestedIterationLoopAux_spec {L : ℕ} (err cost targetNorm : Fin L → ℝ)
    (c_cost ε : ℝ) (k : ℕ) (hk : k < L) :
    let ℓ := nestedIterationLoopAux err cost targetNorm c_cost ε k hk
    k ≤ ℓ.1 ∧ (∀ j : Fin L, k ≤ j.1 → j.1 < ℓ.1 → cost j ≤ c_cost ∧ ε * targetNorm j < err j) ∧
    (c_cost < cost ℓ ∨ (cost ℓ ≤ c_cost ∧ err ℓ ≤ ε * targetNorm ℓ) ∨
      (ℓ.1 + 1 = L ∧ cost ℓ ≤ c_cost ∧ ε * targetNorm ℓ < err ℓ)) := by
  by_cases hstop : c_cost < cost ⟨k, hk⟩ ∨ err ⟨k, hk⟩ ≤ ε * targetNorm ⟨k, hk⟩
  · have hres : nestedIterationLoopAux err cost targetNorm c_cost ε k hk = ⟨k, hk⟩ := by
      rw [nestedIterationLoopAux]; simp [hstop]
    dsimp only; rw [hres]; dsimp only; refine ⟨le_rfl, fun _ h1 h2 ↦ by omega, ?_⟩
    exact if hc : c_cost < cost ⟨k, hk⟩ then Or.inl hc
      else Or.inr (Or.inl ⟨not_lt.mp hc, hstop.resolve_left hc⟩)
  · push Not at hstop; obtain ⟨hc, ha⟩ := hstop
    by_cases hnext : k + 1 < L
    · have hres : nestedIterationLoopAux err cost targetNorm c_cost ε k hk =
          nestedIterationLoopAux err cost targetNorm c_cost ε (k + 1) hnext := by
        rw [nestedIterationLoopAux]; simp [not_lt.mpr hc, not_le.mpr ha, hnext]
      have ih := nestedIterationLoopAux_spec err cost targetNorm c_cost ε (k + 1) hnext
      dsimp only; rw [hres]; refine ⟨by omega, fun j hj1 hj2 ↦ ?_, ih.2.2⟩
      rcases eq_or_lt_of_le hj1 with heq | hlt
      · rw [show j = ⟨k, hk⟩ from Fin.ext heq.symm]; exact ⟨hc, ha⟩
      · exact ih.2.1 j (by omega) hj2
    · have hres : nestedIterationLoopAux err cost targetNorm c_cost ε k hk = ⟨k, hk⟩ := by
        rw [nestedIterationLoopAux]; simp [not_lt.mpr hc, not_le.mpr ha, hnext]
      dsimp only; rw [hres]; dsimp only
      exact ⟨le_rfl, fun _ h1 h2 ↦ by omega, Or.inr (Or.inr ⟨by omega, hc, ha⟩)⟩
termination_by L - k
/-- Correctness specification of `nestedIterationLoop`. -/
theorem nestedIterationLoop_spec (L : ℕ) (hL : 0 < L) (err cost targetNorm : Fin L → ℝ)
    (c_cost ε : ℝ) :
    let ℓ := nestedIterationLoop L hL err cost targetNorm c_cost ε
    (∀ j : Fin L, j < ℓ → cost j ≤ c_cost ∧ ε * targetNorm j < err j) ∧
    (c_cost < cost ℓ ∨ (cost ℓ ≤ c_cost ∧ err ℓ ≤ ε * targetNorm ℓ) ∨
      (ℓ.1 + 1 = L ∧ cost ℓ ≤ c_cost ∧ ε * targetNorm ℓ < err ℓ)) := by
  have h := nestedIterationLoopAux_spec err cost targetNorm c_cost ε 0 hL
  exact ⟨fun j hj ↦ h.2.1 j (Nat.zero_le _) hj, h.2.2⟩
/-- Accuracy-achievement guarantee under mesh-size decay `c * h ℓ₀ ^ (α * s) ≤ ε`. -/
theorem nestedIterationLoop_accuracyReached_of_mesh_decay (L : ℕ) (hL : 0 < L)
    (err cost targetNorm h : Fin L → ℝ) (c_cost ε c α s : ℝ) (ℓ₀ : Fin L)
    (htarget : 0 ≤ targetNorm ℓ₀) (hcost : ∀ j : Fin L, j ≤ ℓ₀ → cost j ≤ c_cost)
    (herr : err ℓ₀ ≤ c * h ℓ₀ ^ (α * s) * targetNorm ℓ₀) (hsmall : c * h ℓ₀ ^ (α * s) ≤ ε) :
    let ℓ := nestedIterationLoop L hL err cost targetNorm c_cost ε
    ℓ ≤ ℓ₀ ∧ cost ℓ ≤ c_cost ∧ err ℓ ≤ ε * targetNorm ℓ := by
  have ⟨hprev, hstop⟩ := nestedIterationLoop_spec L hL err cost targetNorm c_cost ε
  dsimp only at hprev hstop ⊢; set ℓ := nestedIterationLoop L hL err cost targetNorm c_cost ε
  have herr_le := herr.trans (mul_le_mul_of_nonneg_right hsmall htarget)
  have hle : ℓ ≤ ℓ₀ := by by_contra hgt; push Not at hgt; linarith [(hprev ℓ₀ hgt).2]
  rcases hstop with hc | ⟨hc, ha⟩ | ⟨hmax, _, ha⟩
  · linarith [hcost ℓ hle]
  · exact ⟨hle, hc, ha⟩
  · rw [show ℓ = ℓ₀ from Fin.ext (by omega)] at ha; linarith

section ComputableControlCost
variable {X H_X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup H_X] [InnerProductSpace ℝ H_X]
/-- Energy-norm a priori bound `‖A⁻¹ u_ℓ‖_A ≤ c_F ‖w̃‖_{H_X}` under the Friedrichs inequality. -/
theorem energyNorm_solution_le_friedrichs (ι_X : X →L[ℝ] H_X) {A : X →L[ℝ] StrongDual ℝ X}
    (hA : IsCoercive A) {c_F : ℝ} (hcF : 0 ≤ c_F)
    (hF : ∀ x : X, ‖ι_X x‖ ≤ c_F * energyNorm A x) (wTilde : H_X) :
    energyNorm A (hA.solutionOfFunctional (ι_X.gelfandDual wTilde)) ≤ c_F * ‖wTilde‖ := by
  set w : X := hA.solutionOfFunctional (ι_X.gelfandDual wTilde)
  have hsq : energyNorm A w ^ 2 = ⟪wTilde, ι_X w⟫_ℝ := by
    rw [energyNorm_sq_of_isCoercive hA, hA.apply_solutionOfFunctional_eq,
      ContinuousLinearMap.gelfandDual_apply]
  have hcs : ⟪wTilde, ι_X w⟫_ℝ ≤ (c_F * ‖wTilde‖) * energyNorm A w :=
    (real_inner_le_norm wTilde (ι_X w)).trans
      ((mul_le_mul_of_nonneg_left (hF w) (norm_nonneg _)).trans_eq (by ring))
  rcases eq_or_lt_of_le (energyNorm_nonneg A w) with h0 | hpos
  · rw [← h0]; positivity
  · nlinarith
/-- Computable control-cost upper bound `‖ι_X.gelfandDual w̃‖_{A⁻¹}² ≤ c_F² ‖w̃‖_{H_X}²`. -/
theorem dualEnergyNorm_sq_gelfandDual_le_friedrichs (ι_X : X →L[ℝ] H_X)
    {A : X →L[ℝ] StrongDual ℝ X} (hA : IsCoercive A) {c_F : ℝ} (hcF : 0 ≤ c_F)
    (hF : ∀ x : X, ‖ι_X x‖ ≤ c_F * energyNorm A x) (wTilde : H_X) :
    dualEnergyNorm A hA (ι_X.gelfandDual wTilde) ^ 2 ≤ c_F ^ 2 * ‖wTilde‖ ^ 2 := by
  rw [dualEnergyNorm_eq_energyNorm_solution]
  exact (pow_le_pow_left₀ (energyNorm_nonneg A _)
    (energyNorm_solution_le_friedrichs ι_X hA hcF hF wTilde) 2).trans_eq (mul_pow _ _ 2)
/-- Surrogate budget test implications between `‖w̃‖_{H_X}²` and `‖ι_X.gelfandDual w̃‖_{A⁻¹}²`. -/
theorem computable_controlCost_budget_implications (ι_X : X →L[ℝ] H_X)
    {A : X →L[ℝ] StrongDual ℝ X} (hA : IsCoercive A) {c_F c_cost : ℝ} (hcF : 0 < c_F)
    (hF : ∀ x : X, ‖ι_X x‖ ≤ c_F * energyNorm A x) (wTilde : H_X) :
    (‖wTilde‖ ^ 2 ≤ c_cost / c_F ^ 2 →
        dualEnergyNorm A hA (ι_X.gelfandDual wTilde) ^ 2 ≤ c_cost) ∧
      (c_cost < dualEnergyNorm A hA (ι_X.gelfandDual wTilde) ^ 2 →
        c_cost / c_F ^ 2 < ‖wTilde‖ ^ 2) := by
  have h1 := dualEnergyNorm_sq_gelfandDual_le_friedrichs ι_X hA hcF.le hF wTilde
  have hpos : 0 < c_F ^ 2 := sq_pos_of_pos hcF
  have hfwd : ‖wTilde‖ ^ 2 ≤ c_cost / c_F ^ 2 →
      dualEnergyNorm A hA (ι_X.gelfandDual wTilde) ^ 2 ≤ c_cost := fun hle ↦
    h1.trans ((mul_le_mul_of_nonneg_left hle hpos.le).trans_eq (mul_div_cancel₀ c_cost hpos.ne'))
  exact ⟨hfwd, fun hgt ↦ by by_contra hle; push Not at hle; linarith [hfwd hle]⟩
end ComputableControlCost
end NestedIterationAndControlCost

section MassLumpingAndDualMesh
variable {I : Type*} [Fintype I] [DecidableEq I]
/-- Row-sum lumped diagonal matrix `lump(M)[j, k] = δ_{j, k} ∑_i M[j, i]`. -/
def lumpMatrix (M : Matrix I I ℝ) : Matrix I I ℝ := Matrix.diagonal fun j ↦ ∑ i, M j i
/-- Entry formula for `lumpMatrix`. -/
@[simp] theorem lumpMatrix_apply (M : Matrix I I ℝ) (j k : I) :
    lumpMatrix M j k = if j = k then ∑ i, M j i else 0 :=
  Matrix.diagonal_apply (fun j ↦ ∑ i, M j i) j k
/-- Quadratic form of `lumpMatrix M`: `v ⬝ᵥ (lump(M) *ᵥ v) = ∑_j (∑_i M[j, i]) v_j²`. -/
theorem dotProduct_mulVec_lumpMatrix (M : Matrix I I ℝ) (v : I → ℝ) :
    dotProduct v (lumpMatrix M *ᵥ v) = ∑ j, (∑ i, M j i) * v j ^ 2 := by
  change dotProduct v (Matrix.diagonal (fun j ↦ ∑ i, M j i) *ᵥ v) = _
  simp only [dotProduct, mulVec_diagonal]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Upper quadratic-form bound `v ⬝ᵥ (M *ᵥ v) ≤ v ⬝ᵥ (lump(M) *ᵥ v)`. -/
theorem dotProduct_mulVec_le_lumpMatrix {M : Matrix I I ℝ} (hSymm : M.IsSymm)
    (hnn : ∀ i j, 0 ≤ M i j) (v : I → ℝ) :
    dotProduct v (M *ᵥ v) ≤ dotProduct v (lumpMatrix M *ᵥ v) := by
  have hdiff : dotProduct v (lumpMatrix M *ᵥ v) - dotProduct v (M *ᵥ v) =
      (1 / 2 : ℝ) * ∑ i, ∑ j, M i j * (v i - v j) ^ 2 := by
    simp_rw [show ∀ i j, M i j * (v i - v j) ^ 2 =
      M i j * v i ^ 2 + M i j * v j ^ 2 - 2 * (v i * (M i j * v j)) from fun _ _ ↦ by ring,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : (∑ i, ∑ j, M i j * v i ^ 2) = dotProduct v (lumpMatrix M *ᵥ v) := by
      rw [dotProduct_mulVec_lumpMatrix]
      exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
    have h2 : (∑ i, ∑ j, M i j * v j ^ 2) = dotProduct v (lumpMatrix M *ᵥ v) := by
      rw [Finset.sum_comm, dotProduct_mulVec_lumpMatrix]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [← Finset.sum_mul]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ hSymm.apply j i
    rw [h1, h2, show (∑ i, ∑ j, 2 * (v i * (M i j * v j))) = 2 * dotProduct v (M *ᵥ v) by
      simp only [dotProduct, mulVec, Finset.mul_sum]]; ring
  have hnonneg : 0 ≤ (1 / 2 : ℝ) * ∑ i, ∑ j, M i j * (v i - v j) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hnn i j) (sq_nonneg _))
  linarith
/-- Global finite-element assembly `∑ ℓ, (R ℓ)ᵀ * E ℓ * R ℓ`. -/
def assembleMatrix {nElem nLoc M : ℕ} (R : Fin nElem → Matrix (Fin nLoc) (Fin M) ℝ)
    (E : Fin nElem → Matrix (Fin nLoc) (Fin nLoc) ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  ∑ ℓ, (R ℓ)ᵀ * E ℓ * R ℓ
/-- Element-by-element quadratic-form decomposition for `assembleMatrix`. -/
theorem dotProduct_mulVec_assembleMatrix {nElem nLoc M : ℕ}
    (R : Fin nElem → Matrix (Fin nLoc) (Fin M) ℝ)
    (E : Fin nElem → Matrix (Fin nLoc) (Fin nLoc) ℝ) (u : Fin M → ℝ) :
    dotProduct u (assembleMatrix R E *ᵥ u) =
      ∑ ℓ, dotProduct (R ℓ *ᵥ u) (E ℓ *ᵥ (R ℓ *ᵥ u)) := by
  change dotProduct u ((∑ ℓ, (R ℓ)ᵀ * E ℓ * R ℓ) *ᵥ u) = _; rw [sum_mulVec, dotProduct_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
/-- Positive definiteness of an assembled matrix from positive definite element matrices. -/
theorem posDef_assembleMatrix {nElem nLoc M : ℕ} {R : Fin nElem → Matrix (Fin nLoc) (Fin M) ℝ}
    {E : Fin nElem → Matrix (Fin nLoc) (Fin nLoc) ℝ} (hE : ∀ ℓ, (E ℓ).PosDef)
    (hcover : ∀ u : Fin M → ℝ, u ≠ 0 → ∃ ℓ, R ℓ *ᵥ u ≠ 0) : (assembleMatrix R E).PosDef := by
  have hSymm : (assembleMatrix R E).IsSymm := by
    change (∑ ℓ, (R ℓ)ᵀ * E ℓ * R ℓ)ᵀ = _; rw [transpose_sum]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by
      rw [transpose_mul, transpose_mul, transpose_transpose, (hE ℓ).isHermitian.isSymm.eq,
        Matrix.mul_assoc]
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hSymm) fun u hu ↦ ?_
  rw [star_trivial, dotProduct_mulVec_assembleMatrix]; obtain ⟨ℓ₀, hℓ₀⟩ := hcover u hu
  exact Finset.sum_pos' (fun ℓ _ ↦ by
      simpa [star_trivial] using (hE ℓ).posSemidef.dotProduct_mulVec_nonneg (R ℓ *ᵥ u))
    ⟨ℓ₀, Finset.mem_univ _, by simpa [star_trivial] using (hE ℓ₀).dotProduct_mulVec_pos hℓ₀⟩
/-- Elementwise spectral equivalence lifts directly to assembled global matrices. -/
theorem isSpectrallyEquivalent_assembleMatrix {nElem nLoc M : ℕ}
    (R : Fin nElem → Matrix (Fin nLoc) (Fin M) ℝ)
    {C_elem E : Fin nElem → Matrix (Fin nLoc) (Fin nLoc) ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (heq : ∀ ℓ, IsSpectrallyEquivalent (C_elem ℓ) (E ℓ) c₁ c₂) :
    IsSpectrallyEquivalent (assembleMatrix R C_elem) (assembleMatrix R E) c₁ c₂ := by
  refine ⟨hc₁, fun u ↦ ?_⟩; simp only [dotProduct_mulVec_assembleMatrix, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun ℓ _ ↦ ((heq ℓ).2 _).1, Finset.sum_le_sum fun ℓ _ ↦ ((heq ℓ).2 _).2⟩

private lemma constDiagOffDiag_props (n : ℕ) (s a b : ℝ) :
    let A := s • Matrix.of fun i j : Fin n ↦ if i = j then a else b
    A.IsSymm ∧ (∀ u : Fin n → ℝ, A *ᵥ u = (s * (a - b)) • u + (s * b * ∑ j, u j) • fun _ ↦ 1) ∧
    (∀ u : Fin n → ℝ, dotProduct u (A *ᵥ u) =
      s * ((a - b) * dotProduct u u + b * (∑ i, u i) ^ 2)) ∧
    lumpMatrix A = (s * (a + ((n : ℝ) - 1) * b)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  intro A
  have hsymm : A.IsSymm := IsSymm.ext fun i j ↦ by by_cases h : i = j <;> simp [A, h, eq_comm]
  have hde : A = (s * (a - b)) • (1 : Matrix (Fin n) (Fin n) ℝ) +
      (s * b) • Matrix.of fun _ _ : Fin n ↦ (1 : ℝ) := by
    ext i j; by_cases h : i = j <;> simp [A, h]; ring
  have hmv : ∀ u : Fin n → ℝ, A *ᵥ u = (s * (a - b)) • u + (s * b * ∑ j, u j) • fun _ ↦ 1 :=
    fun u ↦ by
      rw [hde, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec]
      ext i; simp [mulVec, dotProduct, mul_assoc]
  have hquad : ∀ u : Fin n → ℝ, dotProduct u (A *ᵥ u) =
      s * ((a - b) * dotProduct u u + b * (∑ i, u i) ^ 2) := fun u ↦ by
    rw [hmv, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      show dotProduct u (fun _ ↦ (1 : ℝ)) = ∑ i, u i by simp [dotProduct]]; ring
  refine ⟨hsymm, hmv, hquad, ?_⟩; ext i j
  rw [lumpMatrix_apply, show ∑ k : Fin n, A i k = (A *ᵥ fun _ ↦ 1) i by simp [mulVec, dotProduct],
    hmv, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j <;> simp [hij]; ring
private lemma spec_constDiagOffDiag {n : ℕ} (hn : 2 ≤ n) {s a b : ℝ} (hs : 0 ≤ s)
    (hab : b ≤ a) (hb : 0 ≤ b) :
    let A := s • Matrix.of fun i j : Fin n ↦ if i = j then a else b
    have hS : A.IsSymm := (constDiagOffDiag_props n s a b).1
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    hS.minEigenvalue = s * (a - b) ∧ hS.maxEigenvalue = s * (a + ((n : ℝ) - 1) * b) := by
  intro A hS _; have ⟨_, hmv, hquad, hlump⟩ := constDiagOffDiag_props n s a b
  have hlo : ∀ u : Fin n → ℝ, s * (a - b) * dotProduct u u ≤ dotProduct u (A *ᵥ u) := fun u ↦ by
    rw [hquad]; nlinarith [show 0 ≤ s * (b * (∑ i : Fin n, u i) ^ 2) by positivity]
  have hhi : ∀ u : Fin n → ℝ,
      dotProduct u (A *ᵥ u) ≤ s * (a + ((n : ℝ) - 1) * b) * dotProduct u u := fun u ↦ by
    have hcs := dotProduct_mulVec_le_lumpMatrix hS (fun i j ↦ by
      change 0 ≤ (s • Matrix.of fun r c : Fin n ↦ if r = c then a else b) i j
      rw [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      by_cases h : i = j <;> simp [h] <;> nlinarith) u
    have h1 := congr_arg (fun X ↦ dotProduct u (X *ᵥ u)) hlump
    rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] at h1; exact hcs.trans_eq h1
  let j0 : Fin n := ⟨0, by omega⟩; let j1 : Fin n := ⟨1, by omega⟩
  have hjne : j0 ≠ j1 := fun h ↦ by have := congr_arg Fin.val h; dsimp [j0, j1] at this; omega
  let vMin : Fin n → ℝ := Pi.single j0 1 - Pi.single j1 1
  have hvMin_ne : vMin ≠ 0 := fun h ↦ by have := congr_fun h j0; simp [vMin, hjne] at this
  have heig_min : A *ᵥ vMin = (s * (a - b)) • vMin := by
    rw [hmv, show (∑ j : Fin n, vMin j) = 0 by simp [vMin, Finset.sum_sub_distrib]]; simp
  let vMax : Fin n → ℝ := fun _ ↦ 1
  have hvMax_ne : vMax ≠ 0 := fun h ↦ by have := congr_fun h j0; simp [vMax] at this
  have heig_max : A *ᵥ vMax = (s * (a + ((n : ℝ) - 1) * b)) • vMax := by
    rw [hmv]; ext i; simp [vMax]; ring
  exact ⟨le_antisymm (hS.eigenvalue_mem_Icc_of_mulVec_eq_smul hvMin_ne heig_min).1
      (hS.le_minEigenvalue_of_forall_dotProduct_le hlo),
    le_antisymm (hS.maxEigenvalue_le_of_forall_le_dotProduct hhi)
      (hS.eigenvalue_mem_Icc_of_mulVec_eq_smul hvMax_ne heig_max).2⟩
private lemma isSpectrallyEquivalent_constDiagOffDiag (n : ℕ) {s a b : ℝ} (hs : 0 < s)
    (hab : b < a) (hb : 0 ≤ b) (hden : 0 < a + ((n : ℝ) - 1) * b) :
    let A := s • Matrix.of fun i j : Fin n ↦ if i = j then a else b
    A.PosDef ∧ IsSpectrallyEquivalent (lumpMatrix A) A ((a - b) / (a + ((n : ℝ) - 1) * b)) 1 := by
  intro A; have ⟨hsymm, _, hquad, hlump⟩ := constDiagOffDiag_props n s a b
  refine ⟨PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hsymm) fun u hu ↦ by
      rw [star_trivial, hquad]
      exact mul_pos hs (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hab)
        (by simpa [star_trivial] using (dotProduct_self_star_pos_iff (v := u)).mpr hu))
        (mul_nonneg hb (sq_nonneg _))), div_pos (sub_pos.mpr hab) hden, fun u ↦ ⟨?_, ?_⟩⟩
  · rw [hlump, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, hquad, ← mul_assoc,
      show (a - b) / (a + ((n : ℝ) - 1) * b) * (s * (a + ((n : ℝ) - 1) * b)) = s * (a - b) by
        rw [mul_comm s, ← mul_assoc, div_mul_cancel₀ _ hden.ne', mul_comm]]
    linarith [show 0 ≤ s * (b * (∑ i : Fin n, u i) ^ 2) by positivity]
  · rw [one_mul]; exact dotProduct_mulVec_le_lumpMatrix hsymm (fun i j ↦ by
      change 0 ≤ (s • Matrix.of fun r c : Fin n ↦ if r = c then a else b) i j
      rw [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      by_cases h : i = j <;> simp [h] <;> nlinarith) u

/-- 1D dual-mesh element mass matrix `(|τ| / 8) • [[3, 1], [1, 3]]`. -/
def dualMassElem1D (vol : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (vol / 8) • Matrix.of fun i j ↦ if i = j then 3 else 1
/-- Entry formula for `dualMassElem1D`. -/
@[simp] theorem dualMassElem1D_apply (vol : ℝ) (i j : Fin 2) :
    dualMassElem1D vol i j = (vol / 8) * (if i = j then 3 else 1) := by rfl
/-- Symmetry of `dualMassElem1D vol`. -/
theorem isSymm_dualMassElem1D (vol : ℝ) : (dualMassElem1D vol).IsSymm :=
  (constDiagOffDiag_props 2 (vol / 8) 3 1).1
/-- Exact extremal eigenvalues of `dualMassElem1D vol`: `λ_min = vol / 4`, `λ_max = vol / 2`. -/
theorem eigenvalues_dualMassElem1D {vol : ℝ} (hvol : 0 ≤ vol) :
    (isSymm_dualMassElem1D vol).minEigenvalue = vol / 4 ∧
      (isSymm_dualMassElem1D vol).maxEigenvalue = vol / 2 := by
  have ⟨hmin, hmax⟩ := spec_constDiagOffDiag (n := 2) (by omega) (s := vol / 8) (a := 3) (b := 1)
    (by positivity) (by norm_num) (by norm_num)
  exact ⟨by simpa [dualMassElem1D] using hmin.trans (by ring),
    by simpa [dualMassElem1D] using hmax.trans (by norm_num; ring)⟩
/-- Positive definiteness and spectral equivalence (`1 / 2` and `1`) of `dualMassElem1D`. -/
theorem posDef_and_isSpectrallyEquivalent_dualMassElem1D {vol : ℝ} (hvol : 0 < vol) :
    (dualMassElem1D vol).PosDef ∧ IsSpectrallyEquivalent
      (lumpMatrix (dualMassElem1D vol)) (dualMassElem1D vol) (1 / 2) 1 := by
  have h := isSpectrallyEquivalent_constDiagOffDiag 2 (s := vol / 8) (a := 3) (b := 1)
    (by positivity) (by norm_num) (by norm_num) (by norm_num)
  rw [show ((3 : ℝ) - 1) / (3 + ((2 : ℕ) - 1) * 1) = 1 / 2 by norm_num] at h; exact h
/-- 2D dual-mesh element mass matrix `(|τ| / 108) • [[22, 7, 7], [7, 22, 7], [7, 7, 22]]`. -/
def dualMassElem2D (vol : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (vol / 108) • Matrix.of fun i j ↦ if i = j then 22 else 7
/-- Entry formula for `dualMassElem2D`. -/
@[simp] theorem dualMassElem2D_apply (vol : ℝ) (i j : Fin 3) :
    dualMassElem2D vol i j = (vol / 108) * (if i = j then 22 else 7) := by rfl
/-- Symmetry of `dualMassElem2D vol`. -/
theorem isSymm_dualMassElem2D (vol : ℝ) : (dualMassElem2D vol).IsSymm :=
  (constDiagOffDiag_props 3 (vol / 108) 22 7).1
/-- Exact extremal eigenvalues of `dualMassElem2D vol`: `(5/36) vol` and `vol / 3`. -/
theorem eigenvalues_dualMassElem2D {vol : ℝ} (hvol : 0 ≤ vol) :
    (isSymm_dualMassElem2D vol).minEigenvalue = (5 / 36) * vol ∧
      (isSymm_dualMassElem2D vol).maxEigenvalue = vol / 3 := by
  have ⟨hmin, hmax⟩ := spec_constDiagOffDiag (n := 3) (by omega) (s := vol / 108) (a := 22)
    (b := 7) (by positivity) (by norm_num) (by norm_num)
  exact ⟨by simpa [dualMassElem2D] using hmin.trans (by ring),
    by simpa [dualMassElem2D] using hmax.trans (by norm_num; ring)⟩
/-- Positive definiteness and spectral equivalence (`5 / 12` and `1`) of `dualMassElem2D`. -/
theorem posDef_and_isSpectrallyEquivalent_dualMassElem2D {vol : ℝ} (hvol : 0 < vol) :
    (dualMassElem2D vol).PosDef ∧ IsSpectrallyEquivalent
      (lumpMatrix (dualMassElem2D vol)) (dualMassElem2D vol) (5 / 12) 1 := by
  have h := isSpectrallyEquivalent_constDiagOffDiag 3 (s := vol / 108) (a := 22) (b := 7)
    (by positivity) (by norm_num) (by norm_num) (by norm_num)
  rw [show ((22 : ℝ) - 7) / (22 + ((3 : ℕ) - 1) * 7) = 5 / 12 by norm_num] at h; exact h
end MassLumpingAndDualMesh

section SimplexLumpingAndLemma7
/-- Exact `d`-simplex `P_1` element mass matrix `(|τ| / ((d + 1)(d + 2))) (1 + δ_{ij})`. -/
def p1MassElem (d : ℕ) (vol : ℝ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  (vol / (((d : ℝ) + 1) * ((d : ℝ) + 2))) • Matrix.of fun i j ↦ if i = j then 2 else 1
/-- Entry formula for `p1MassElem`. -/
@[simp] theorem p1MassElem_apply (d : ℕ) (vol : ℝ) (i j : Fin (d + 1)) : p1MassElem d vol i j =
    (vol / (((d : ℝ) + 1) * ((d : ℝ) + 2))) * (if i = j then 2 else 1) := by rfl
/-- Arbitrary-dimension simplicial `P_1` element mass-lumping inequality `1 / (d + 2)`. -/
theorem isSpectrallyEquivalent_p1MassElem (d : ℕ) {vol : ℝ} (hvol : 0 < vol) :
    IsSpectrallyEquivalent (lumpMatrix (p1MassElem d vol)) (p1MassElem d vol)
      (1 / ((d : ℝ) + 2)) 1 := by
  have h := (isSpectrallyEquivalent_constDiagOffDiag (d + 1)
    (s := vol / (((d : ℝ) + 1) * ((d : ℝ) + 2))) (a := 2) (b := 1)
    (by positivity) (by norm_num) (by norm_num) (by push_cast; linarith)).2
  rwa [show ((2 : ℝ) - 1) / (2 + (((d + 1 : ℕ) : ℝ) - 1) * 1) = 1 / ((d : ℝ) + 2) by
    push_cast; ring] at h
/-- Abstract lumped-mass spectral equivalence for `S_{ρh} = M_h + D_{ρh}`. -/
theorem spectralEquivalence_stateSystem_of_lump {I : Type*} [Fintype I]
    {C_h M_h D_ρh : Matrix I I ℝ} (d : ℕ) (c : ℝ)
    (hM_lo : ∀ v : I → ℝ,
      (1 / ((d : ℝ) + 2)) * dotProduct v (C_h *ᵥ v) ≤ dotProduct v (M_h *ᵥ v))
    (hM_hi : ∀ v : I → ℝ, dotProduct v (M_h *ᵥ v) ≤ dotProduct v (C_h *ᵥ v))
    (hD_nn : ∀ v : I → ℝ, 0 ≤ dotProduct v (D_ρh *ᵥ v))
    (hD_hi : ∀ v : I → ℝ, dotProduct v (D_ρh *ᵥ v) ≤ c ^ 2 * dotProduct v (M_h *ᵥ v)) :
    IsSpectrallyEquivalent C_h (M_h + D_ρh) (1 / ((d : ℝ) + 2)) (1 + c ^ 2) := by
  refine ⟨by positivity, fun v ↦ ?_⟩; rw [add_mulVec, dotProduct_add]
  have h5 := mul_le_mul_of_nonneg_left (hM_hi v) (show (0 : ℝ) ≤ 1 + c ^ 2 by positivity)
  exact ⟨by linarith [hM_lo v, hD_nn v], by linarith [hD_hi v]⟩
/-- Replacing `M_h⁻¹` by `C_h⁻¹` in `ρ K_h M_h⁻¹ K_h` preserves `1 / (d + 2)` and `1 + c²`. -/
theorem spectralEquivalence_lumped_L2_operator {I : Type*} [Fintype I] [DecidableEq I]
    {C_h M_h K_h : Matrix I I ℝ} (hC : C_h.PosDef) (hM : M_h.PosDef) (hK : K_h.IsSymm)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (d : ℕ) (c : ℝ)
    (hM_lo : ∀ v : I → ℝ,
      (1 / ((d : ℝ) + 2)) * dotProduct v (C_h *ᵥ v) ≤ dotProduct v (M_h *ᵥ v))
    (hM_hi : ∀ v : I → ℝ, dotProduct v (M_h *ᵥ v) ≤ dotProduct v (C_h *ᵥ v))
    (hL2_hi : ∀ v : I → ℝ,
      dotProduct v ((ρ • (K_h * M_h⁻¹ * K_h)) *ᵥ v) ≤ c ^ 2 * dotProduct v (M_h *ᵥ v)) :
    IsSpectrallyEquivalent C_h (M_h + ρ • (K_h * C_h⁻¹ * K_h))
      (1 / ((d : ℝ) + 2)) (1 + c ^ 2) := by
  have hq : ∀ (X : Matrix I I ℝ) (v : I → ℝ), dotProduct v ((ρ • (K_h * X * K_h)) *ᵥ v) =
      ρ * dotProduct (K_h *ᵥ v) (X *ᵥ (K_h *ᵥ v)) := fun X v ↦ by
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_mulVec_symm_conj hK]
  refine spectralEquivalence_stateSystem_of_lump d c hM_lo hM_hi (fun v ↦ ?_) fun v ↦ ?_
  · rw [hq]; exact mul_nonneg hρ
      (by simpa [star_trivial] using hC.inv.posSemidef.dotProduct_mulVec_nonneg (K_h *ᵥ v))
  · set w := K_h *ᵥ v; set x := C_h⁻¹ *ᵥ w; set y := M_h⁻¹ *ᵥ w
    have hMy : M_h *ᵥ y = w := by
      rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (M_h.isUnit_iff_isUnit_det.mp hM.isUnit),
        one_mulVec]
    have hCx : C_h *ᵥ x = w := by
      rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (C_h.isUnit_iff_isUnit_det.mp hC.isUnit),
        one_mulVec]
    have hnn : 0 ≤ dotProduct (y - x) (M_h *ᵥ (y - x)) := by
      simpa [star_trivial] using hM.posSemidef.dotProduct_mulVec_nonneg (y - x)
    have hexp : dotProduct (y - x) (M_h *ᵥ (y - x)) =
        dotProduct y (M_h *ᵥ y) - 2 * dotProduct x (M_h *ᵥ y) + dotProduct x (M_h *ᵥ x) := by
      rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
        hM.isHermitian.isSymm.dotProduct_mulVec_comm (x := y) (y := x)]; ring
    have hinv : dotProduct w x ≤ dotProduct w y := by
      linarith [(hM_hi x).trans_eq (by rw [hCx, dotProduct_comm]),
        show dotProduct y (M_h *ᵥ y) = dotProduct w y by rw [hMy, dotProduct_comm],
        show dotProduct x (M_h *ᵥ y) = dotProduct w x by rw [hMy, dotProduct_comm]]
    rw [hq C_h⁻¹]; exact (mul_le_mul_of_nonneg_left hinv hρ).trans
      ((hq M_h⁻¹ v).symm.trans_le (hL2_hi v))

section ConcretePoisson1D
private lemma row_sum_massTridiag_bounds (m : ℕ) (i : Fin m) :
    (4 : ℝ) ≤ (∑ j : Fin m, Matrix.massTridiag m i j) ∧
      (∑ j : Fin m, Matrix.massTridiag m i j) ≤ 6 := by
  have hlo : (4 : ℝ) ≤ ∑ j : Fin m, Matrix.massTridiag m i j := by
    rw [← show Matrix.massTridiag m i i = 4 by simp [Matrix.massTridiag_apply]]
    exact Finset.single_le_sum (fun j _ ↦ by
      rw [Matrix.massTridiag_apply]; split_ifs <;> norm_num) (Finset.mem_univ i)
  have hpt : ∀ j : Fin m, Matrix.massTridiag m i j ≤ (if j = i then (4 : ℝ) else 0) +
      (if i.1 + 1 = j.1 then 1 else 0) + (if j.1 + 1 = i.1 then 1 else 0) := fun j ↦ by
    rw [Matrix.massTridiag_apply]; by_cases h1 : i.1 = j.1
    · simp [h1, Fin.ext h1.symm]
    · have hij : j ≠ i := fun h ↦ h1 (congr_arg Fin.val h).symm
      by_cases h2 : i.1 + 1 = j.1
      · simp [h1, hij, h2, show ¬ (j.1 + 1 = i.1) by omega]
      · by_cases h3 : j.1 + 1 = i.1 <;> simp [h1, hij, h2, h3]
  have hs_le : ∀ (p : Fin m → Prop) [DecidablePred p], (∀ a b, p a → p b → a = b) →
      (∑ j : Fin m, if p j then (1 : ℝ) else 0) ≤ 1 := fun p _ hu ↦ by
    rw [Finset.sum_boole]; exact_mod_cast Finset.card_le_one.mpr fun a ha b hb ↦
      hu a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  have hs1 := hs_le (fun j : Fin m ↦ i.1 + 1 = j.1) (fun _ _ ha hb ↦ Fin.ext (by omega))
  have hs2 := hs_le (fun j : Fin m ↦ j.1 + 1 = i.1) (fun _ _ ha hb ↦ Fin.ext (by omega))
  refine ⟨hlo, (Finset.sum_le_sum fun j _ ↦ hpt j).trans ?_⟩
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; linarith
/-- The lumped 1D `P_1` mass matrix `lumpMatrix (Matrix.poissonP1Mass m)` is positive definite. -/
theorem posDef_lumpMatrix_poissonP1Mass (m : ℕ) :
    (lumpMatrix (Matrix.poissonP1Mass m)).PosDef := by
  refine Matrix.posDef_diagonal_iff.mpr fun i ↦ ?_
  simp only [Matrix.poissonP1Mass_apply, ← Finset.mul_sum]
  have hlo := (row_sum_massTridiag_bounds m i).1; positivity
/-- Exact 1D `P_1` mass-lumping spectral equivalence on `poissonP1Mass m` (`1 / 3` and `1`). -/
theorem isSpectrallyEquivalent_lumpMatrix_poissonP1Mass (m : ℕ) :
    IsSpectrallyEquivalent (lumpMatrix (Matrix.poissonP1Mass m)) (Matrix.poissonP1Mass m)
      (1 / 3) 1 := by
  refine ⟨by norm_num, fun v ↦ ⟨?_, ?_⟩⟩
  · have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hlump_le : dotProduct v (lumpMatrix (Matrix.poissonP1Mass m) *ᵥ v) ≤
        (1 / ((m : ℝ) + 1)) * dotProduct v v := by
      rw [dotProduct_mulVec_lumpMatrix, show dotProduct v v = ∑ i : Fin m, v i ^ 2 by
        simp [dotProduct, sq], Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [Matrix.poissonP1Mass_apply, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
        (row_sum_massTridiag_bounds m i).2 (by positivity)).trans_eq (by field_simp [hm.ne']))
        (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_left hlump_le (by norm_num : (0 : ℝ) ≤ 1 / 3)).trans
      (by rw [show (1 / 3 : ℝ) * ((1 / ((m : ℝ) + 1)) * dotProduct v v) =
            (1 / (3 * ((m : ℝ) + 1))) * dotProduct v v by field_simp [hm.ne']]
          exact Matrix.mass_riesz_lower_poissonP1Mass m v)
  · rw [one_mul]; refine dotProduct_mulVec_le_lumpMatrix (Matrix.isSymm_poissonP1Mass m)
      (fun i j ↦ by rw [Matrix.poissonP1Mass_apply, Matrix.massTridiag_apply]; split_ifs <;>
        positivity) v
/-- Concrete 1D `P_1` state system matrix `S_{ρh} = M_{m,h} + h² K_{m,h}` (`h = 1 / (m + 1)`). -/
def poissonP1StateSystem (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.poissonP1Mass m + (1 / ((m : ℝ) + 1)) ^ 2 • Matrix.poissonP1Stiffness m
/-- Positive definiteness of `poissonP1StateSystem m` for every `m : ℕ`. -/
theorem posDef_poissonP1StateSystem (m : ℕ) : (poissonP1StateSystem m).PosDef :=
  (Matrix.posDef_poissonP1Mass m).add ((Matrix.posDef_poissonP1Stiffness m).smul (by positivity))
/-- Unconditional 1D `P_1` lumped-mass spectral equivalence with constants `1 / 3` and `13`. -/
theorem isSpectrallyEquivalent_poissonP1StateSystem (m : ℕ) :
    IsSpectrallyEquivalent (lumpMatrix (Matrix.poissonP1Mass m))
      (poissonP1StateSystem m) (1 / 3) 13 := by
  have h1 := isSpectrallyEquivalent_lumpMatrix_poissonP1Mass m
  have hlem := spectralEquivalence_stateSystem_of_lump
    (C_h := lumpMatrix (Matrix.poissonP1Mass m)) (M_h := Matrix.poissonP1Mass m)
    (D_ρh := (1 / ((m : ℝ) + 1)) ^ 2 • Matrix.poissonP1Stiffness m) 1 (Real.sqrt 12)
    (fun v ↦ by convert (h1.2 v).1 using 2; norm_num) (fun v ↦ by simpa using (h1.2 v).2)
    (fun v ↦ by
      rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact mul_nonneg (sq_nonneg _) (by simpa [star_trivial] using
        (Matrix.posDef_poissonP1Stiffness m).posSemidef.dotProduct_mulVec_nonneg v))
    (fun v ↦ by
      rw [Real.sq_sqrt (by norm_num), smul_mulVec, dotProduct_smul, smul_eq_mul]
      have hinv := Matrix.dotProduct_mulVec_poissonP1Stiffness_le_mass m v; dsimp only at hinv
      exact (mul_le_mul_of_nonneg_left hinv (sq_nonneg _)).trans_eq
        (by rw [← mul_assoc, mul_div_cancel₀ _ (by positivity)]))
  rwa [show (1 : ℝ) / (((1 : ℕ) : ℝ) + 2) = 1 / 3 by norm_num,
    show 1 + Real.sqrt 12 ^ 2 = 13 by rw [Real.sq_sqrt (by norm_num)]; norm_num] at hlem
end ConcretePoisson1D

section GeneralSimplicialLemma7

/-- Local-to-global vertex incidence matrix `R_ℓ[a, j] = 1` iff `idx ℓ a = j`. -/
@[expose] def elemIncidenceMatrix {nElem nLoc M : ℕ} (idx : Fin nElem → Fin nLoc → Fin M)
    (ℓ : Fin nElem) : Matrix (Fin nLoc) (Fin M) ℝ :=
  Matrix.of fun a j ↦ if idx ℓ a = j then 1 else 0

/-- Entry formula for `elemIncidenceMatrix`. -/
@[simp]
theorem elemIncidenceMatrix_apply {nElem nLoc M : ℕ} (idx : Fin nElem → Fin nLoc → Fin M)
    (ℓ : Fin nElem) (a : Fin nLoc) (j : Fin M) :
    elemIncidenceMatrix idx ℓ a j = if idx ℓ a = j then 1 else 0 := rfl

/-- Mass lumping commutes with finite-element assembly for injective local-to-global maps. -/
theorem assembleMatrix_lumpMatrix {nElem nLoc M : ℕ} (idx : Fin nElem → Fin nLoc → Fin M)
    (_hidx : ∀ ℓ, Function.Injective (idx ℓ)) (E : Fin nElem → Matrix (Fin nLoc) (Fin nLoc) ℝ) :
    assembleMatrix (elemIncidenceMatrix idx) (fun ℓ ↦ lumpMatrix (E ℓ)) =
      lumpMatrix (assembleMatrix (elemIncidenceMatrix idx) E) := by
  ext j k
  dsimp only [assembleMatrix]
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply,
    elemIncidenceMatrix_apply, lumpMatrix_apply]
  have hL : ∀ ℓ, (∑ a : Fin nLoc, (∑ x : Fin nLoc,
        (if idx ℓ x = j then (1 : ℝ) else 0) *
          (if x = a then ∑ b : Fin nLoc, E ℓ x b else 0)) *
          (if idx ℓ a = k then 1 else 0)) =
      if j = k then ∑ a : Fin nLoc, (if idx ℓ a = j then ∑ b : Fin nLoc, E ℓ a b else 0)
      else 0 := fun ℓ ↦ by
    have hinner : ∀ a : Fin nLoc,
        (∑ x : Fin nLoc, (if idx ℓ x = j then (1 : ℝ) else 0) *
          (if x = a then ∑ b : Fin nLoc, E ℓ x b else 0)) =
        (if idx ℓ a = j then (1 : ℝ) else 0) * ∑ b : Fin nLoc, E ℓ a b := fun a ↦ by
      rw [Finset.sum_eq_single a]
      · simp
      · intro x _ hne; simp [hne]
      · simp
    simp_rw [hinner]
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases hx : idx ℓ a = j <;> simp [hx]
    · simp only [hjk, ↓reduceIte]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      by_cases hx : idx ℓ a = j <;> simp [hx, hjk]
  have hR : ∀ ℓ, (∑ k' : Fin M, ∑ a : Fin nLoc, (∑ x : Fin nLoc,
        (if idx ℓ x = j then (1 : ℝ) else 0) * E ℓ x a) *
          (if idx ℓ a = k' then 1 else 0)) =
      ∑ a : Fin nLoc, (if idx ℓ a = j then ∑ b : Fin nLoc, E ℓ a b else 0) := fun ℓ ↦ by
    rw [Finset.sum_comm]
    have h1 : ∀ a : Fin nLoc, (∑ k' : Fin M, (∑ x : Fin nLoc,
          (if idx ℓ x = j then (1 : ℝ) else 0) * E ℓ x a) *
            (if idx ℓ a = k' then 1 else 0)) =
        ∑ x : Fin nLoc, (if idx ℓ x = j then (1 : ℝ) else 0) * E ℓ x a := fun a ↦ by
      rw [← Finset.mul_sum]; simp [Finset.sum_ite_eq]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : idx ℓ x = j <;> simp [hx]
  simp_rw [hL]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ℓ _ ↦ (hR ℓ).symm
  · simp [hjk]

/-- Unconditional `d`-dimensional global assembled `P_1` mass-lumping spectral equivalence
`(1 / (d + 2)) lump(M_h) ≤ M_h ≤ lump(M_h)`. -/
theorem isSpectrallyEquivalent_lumpMatrix_assembled_p1Mass {nElem M : ℕ} (d : ℕ)
    (idx : Fin nElem → Fin (d + 1) → Fin M) (hidx : ∀ ℓ, Function.Injective (idx ℓ))
    (vol : Fin nElem → ℝ) (hvol : ∀ ℓ, 0 < vol ℓ) :
    let M_h := assembleMatrix (elemIncidenceMatrix idx) (fun ℓ ↦ p1MassElem d (vol ℓ))
    IsSpectrallyEquivalent (lumpMatrix M_h) M_h (1 / ((d : ℝ) + 2)) 1 := by
  intro M_h
  have hass := isSpectrallyEquivalent_assembleMatrix (elemIncidenceMatrix idx)
    (c₁ := 1 / ((d : ℝ) + 2)) (c₂ := 1) (by positivity)
    fun ℓ ↦ isSpectrallyEquivalent_p1MassElem d (hvol ℓ)
  rwa [assembleMatrix_lumpMatrix idx hidx (fun ℓ ↦ p1MassElem d (vol ℓ))] at hass

private lemma precondMatrix_sq_eq {I : Type*} [Fintype I] [DecidableEq I]
    {M_h K_h : Matrix I I ℝ} (hM : M_h.PosDef) :
    precondMatrix M_h K_h * precondMatrix M_h K_h =
      precondMatrix M_h (K_h * M_h⁻¹ * K_h) := by
  let L := CFC.sqrt M_h
  have ⟨_, hLL, hU, _⟩ := sqrt_props hM
  have hdet : IsUnit L.det := L.isUnit_iff_isUnit_det.mp hU
  have hLinv2 : L⁻¹ * L⁻¹ = M_h⁻¹ := (Matrix.inv_eq_right_inv <| by
    calc M_h * (L⁻¹ * L⁻¹) = (L * L) * (L⁻¹ * L⁻¹) := by rw [hLL]
      _ = L * (L * L⁻¹) * L⁻¹ := by simp only [Matrix.mul_assoc]
      _ = L * 1 * L⁻¹ := by rw [Matrix.mul_nonsing_inv L hdet]
      _ = 1 := by rw [Matrix.mul_one, Matrix.mul_nonsing_inv L hdet]).symm
  dsimp only [precondMatrix]
  calc (L⁻¹ * K_h * L⁻¹) * (L⁻¹ * K_h * L⁻¹)
      = L⁻¹ * K_h * (L⁻¹ * L⁻¹) * K_h * L⁻¹ := by simp only [Matrix.mul_assoc]
    _ = L⁻¹ * (K_h * M_h⁻¹ * K_h) * L⁻¹ := by rw [hLinv2]; simp only [Matrix.mul_assoc]

/-- Second-order `L²`-type inverse inequality `K_h M_h⁻¹ K_h ≤ λ² M_h` derived from the
first-order inverse inequality `0 ≤ K_h ≤ λ M_h` for symmetric positive definite `M_h` and
symmetric positive semidefinite `K_h`. -/
theorem dotProduct_mulVec_sq_inv_le_of_le {I : Type*} [Fintype I] [DecidableEq I]
    {M_h K_h : Matrix I I ℝ} (hM : M_h.PosDef) (hK : K_h.IsSymm) {lam : ℝ} (_hlam : 0 ≤ lam)
    (hK_nn : ∀ v : I → ℝ, 0 ≤ dotProduct v (K_h *ᵥ v))
    (hK_le : ∀ v : I → ℝ, dotProduct v (K_h *ᵥ v) ≤ lam * dotProduct v (M_h *ᵥ v))
    (v : I → ℝ) :
    dotProduct v ((K_h * M_h⁻¹ * K_h) *ᵥ v) ≤ lam ^ 2 * dotProduct v (M_h *ᵥ v) := by
  let S := precondMatrix M_h K_h
  have hS_sym : S.IsSymm := isSymm_precondMatrix hM hK
  have hS : S.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hS_sym
  have heig : ∀ i : I, hS.eigenvalues i ∈ Set.Icc 0 lam := fun i ↦ by
    set u : I → ℝ := ⇑(hS.eigenvectorBasis i)
    have hu1 : dotProduct u u = 1 := by
      rw [show dotProduct u u = ∑ j, u j ^ 2 by simp [dotProduct, sq],
        ← EuclideanSpace.real_norm_sq_eq, hS.eigenvectorBasis.orthonormal.1 i, one_pow]
    have hquad : dotProduct u (S *ᵥ u) = hS.eigenvalues i := by
      rw [hS.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul, hu1, mul_one]
    have ⟨hp1, hp2⟩ := precond_quad_pullback (S := K_h) hM u
    rw [← hquad, hp1]
    exact ⟨hK_nn _, (hK_le _).trans_eq (by rw [hp2, hu1, mul_one])⟩
  let w : I → ℝ := (CFC.sqrt M_h) *ᵥ v
  have hw_pull : (CFC.sqrt M_h)⁻¹ *ᵥ w = v := by
    have ⟨_, _, hU, _⟩ := sqrt_props hM
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ ((CFC.sqrt M_h).isUnit_iff_isUnit_det.mp hU),
      one_mulVec]
  have ⟨hp1, hp2⟩ := precond_quad_pullback (S := K_h * M_h⁻¹ * K_h) hM w
  rw [hw_pull] at hp1 hp2
  rw [← hp1, hp2, ← precondMatrix_sq_eq hM]
  set wE : EuclideanSpace ℝ I := WithLp.toLp 2 w
  let b := hS.eigenvectorBasis
  have hlin_b : ∀ i : I, S.toEuclideanLin (b i) = hS.eigenvalues i • b i := fun i ↦ by
    ext j; exact congr_fun (hS.mulVec_eigenvectorBasis i) j
  have hrepr : ∀ (z : EuclideanSpace ℝ I) (i : I),
      b.repr (S.toEuclideanLin z) i = hS.eigenvalues i * b.repr z i := fun z i ↦ by
    rw [b.repr_apply_apply]; conv_lhs => rw [← b.sum_repr z]
    simp only [map_sum, map_smul, hlin_b, smul_smul, inner_sum, real_inner_smul_right,
      orthonormal_iff_ite.mp b.orthonormal]; simp [mul_comm]
  have hS_sq : dotProduct w ((S * S) *ᵥ w) =
      ∑ i : I, (hS.eigenvalues i) ^ 2 * (b.repr wE i) ^ 2 := by
    have h1 : dotProduct w ((S * S) *ᵥ w) = dotProduct (S *ᵥ w) (S *ᵥ w) := by
      rw [← mulVec_mulVec, dotProduct_mulVec, ← Matrix.vecMul_transpose S w, hS_sym.eq]
    have hinner : dotProduct (S *ᵥ w) (S *ᵥ w) =
        ⟪S.toEuclideanLin wE, S.toEuclideanLin wE⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]; rfl
    rw [h1, hinner, ← b.repr.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simp only [dotProduct, hrepr]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hw_norm : dotProduct w w = ∑ i : I, (b.repr wE i) ^ 2 := by
    have hw_inner : dotProduct w w = ⟪wE, wE⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [hw_inner, ← b.repr.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simp only [dotProduct]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hS_sq, hw_norm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hsq : (hS.eigenvalues i) ^ 2 ≤ lam ^ 2 :=
    pow_le_pow_left₀ (heig i).1 (heig i).2 2
  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-- Inverse monotonicity `uᵀ M_w⁻¹ u ≤ w_min⁻¹ uᵀ M_h⁻¹ u` when `0 < w_min` and
`w_min M_h ≤ M_w` in the quadratic-form order. -/
theorem dotProduct_mulVec_inv_le_of_le {I : Type*} [Fintype I] [DecidableEq I]
    {M_h M_w : Matrix I I ℝ} (hM : M_h.PosDef) (hMw : M_w.PosDef) {w_min : ℝ} (hw : 0 < w_min)
    (hlo : ∀ v : I → ℝ, w_min * dotProduct v (M_h *ᵥ v) ≤ dotProduct v (M_w *ᵥ v)) (u : I → ℝ) :
    dotProduct u (M_w⁻¹ *ᵥ u) ≤ w_min⁻¹ * dotProduct u (M_h⁻¹ *ᵥ u) := by
  set x := M_w⁻¹ *ᵥ u
  set y := w_min⁻¹ • (M_h⁻¹ *ᵥ u)
  have hMwx : M_w *ᵥ x = u := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (M_w.isUnit_iff_isUnit_det.mp hMw.isUnit),
      one_mulVec]
  have hMhy : M_h *ᵥ y = w_min⁻¹ • u := by
    rw [mulVec_smul, mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (M_h.isUnit_iff_isUnit_det.mp hM.isUnit), one_mulVec]
  have hnn : 0 ≤ dotProduct (y - x) (M_h *ᵥ (y - x)) := by
    simpa [star_trivial] using hM.posSemidef.dotProduct_mulVec_nonneg (y - x)
  have hexp : dotProduct (y - x) (M_h *ᵥ (y - x)) =
      dotProduct y (M_h *ᵥ y) - 2 * dotProduct x (M_h *ᵥ y) + dotProduct x (M_h *ᵥ x) := by
    rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      hM.isHermitian.isSymm.dotProduct_mulVec_comm (x := y) (y := x)]; ring
  have hMx : w_min * dotProduct x (M_h *ᵥ x) ≤ dotProduct u x := by
    simpa [hMwx, dotProduct_comm] using hlo x
  have hMx' : dotProduct x (M_h *ᵥ x) ≤ w_min⁻¹ * dotProduct u x := by
    rw [inv_mul_eq_div, le_div_iff₀' hw]; exact hMx
  have hxy : dotProduct x (M_h *ᵥ y) = w_min⁻¹ * dotProduct u x := by
    rw [hMhy, dotProduct_smul, smul_eq_mul, dotProduct_comm]
  have hyy : dotProduct y (M_h *ᵥ y) = w_min⁻¹ * (w_min⁻¹ * dotProduct u (M_h⁻¹ *ᵥ u)) := by
    rw [hMhy, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      dotProduct_comm (M_h⁻¹ *ᵥ u) u]
  rw [show dotProduct u (M_w⁻¹ *ᵥ u) = dotProduct u x from rfl]
  have hdiff : 0 ≤ w_min⁻¹ * (w_min⁻¹ * dotProduct u (M_h⁻¹ *ᵥ u) - dotProduct u x) := by
    linarith
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hdiff (inv_pos.mpr hw))

/-- **Lemma 7** for constant `L²` regularization (`S_{ρh} = M_h + ρ K_h C_h⁻¹ K_h`, `ρ = h⁴`),
deriving the spectral equivalence `(1 / (d + 2)) C_h ≤ S_{ρh} ≤ (1 + c²) C_h` directly from the
first-order stiffness-to-mass inverse inequality `0 ≤ K_h ≤ (c / h²) M_h`. -/
theorem spectralEquivalence_L2_of_firstOrder_inverse {I : Type*} [Fintype I] [DecidableEq I]
    {C_h M_h K_h : Matrix I I ℝ} (hC : C_h.PosDef) (hM : M_h.PosDef) (hK : K_h.IsSymm)
    {h c : ℝ} (hh : 0 < h) (hc : 0 ≤ c) (d : ℕ)
    (hM_lo : ∀ v : I → ℝ,
      (1 / ((d : ℝ) + 2)) * dotProduct v (C_h *ᵥ v) ≤ dotProduct v (M_h *ᵥ v))
    (hM_hi : ∀ v : I → ℝ, dotProduct v (M_h *ᵥ v) ≤ dotProduct v (C_h *ᵥ v))
    (hK_nn : ∀ v : I → ℝ, 0 ≤ dotProduct v (K_h *ᵥ v))
    (hK_inv : ∀ v : I → ℝ, dotProduct v (K_h *ᵥ v) ≤ (c / h ^ 2) * dotProduct v (M_h *ᵥ v)) :
    IsSpectrallyEquivalent C_h (M_h + h ^ 4 • (K_h * C_h⁻¹ * K_h))
      (1 / ((d : ℝ) + 2)) (1 + c ^ 2) := by
  refine spectralEquivalence_lumped_L2_operator hC hM hK (by positivity) d c hM_lo hM_hi
    fun v ↦ ?_
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hsq := dotProduct_mulVec_sq_inv_le_of_le hM hK (div_nonneg hc (sq_nonneg h))
    hK_nn hK_inv v
  exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by
    field_simp [hh.ne'])

/-- **Lemma 7** for variable `L²` regularization (`S_{ρh} = M_h + K_h M_{1/ρ_h,h}⁻¹ K_h`),
deriving `(1 / (d + 2)) C_h ≤ S_{ρh} ≤ (1 + c² / w_min) C_h` from `0 ≤ K_h ≤ (c / h²) M_h`
and `w_min M_h ≤ h⁴ M_{1/ρ_h,h}`. -/
theorem spectralEquivalence_variableL2_of_firstOrder_inverse {I : Type*} [Fintype I]
    [DecidableEq I] {C_h M_h M_inv_ρ K_h : Matrix I I ℝ}
    (hM : M_h.PosDef) (hM_inv : M_inv_ρ.PosDef) (hK : K_h.IsSymm)
    {h c w_min : ℝ} (hh : 0 < h) (hc : 0 ≤ c) (hw : 0 < w_min) (d : ℕ)
    (hM_lo : ∀ v : I → ℝ,
      (1 / ((d : ℝ) + 2)) * dotProduct v (C_h *ᵥ v) ≤ dotProduct v (M_h *ᵥ v))
    (hM_hi : ∀ v : I → ℝ, dotProduct v (M_h *ᵥ v) ≤ dotProduct v (C_h *ᵥ v))
    (hMw_lo : ∀ v : I → ℝ,
      w_min * dotProduct v (M_h *ᵥ v) ≤ h ^ 4 * dotProduct v (M_inv_ρ *ᵥ v))
    (hK_nn : ∀ v : I → ℝ, 0 ≤ dotProduct v (K_h *ᵥ v))
    (hK_inv : ∀ v : I → ℝ, dotProduct v (K_h *ᵥ v) ≤ (c / h ^ 2) * dotProduct v (M_h *ᵥ v)) :
    IsSpectrallyEquivalent C_h (M_h + K_h * M_inv_ρ⁻¹ * K_h)
      (1 / ((d : ℝ) + 2)) (1 + (c / Real.sqrt w_min) ^ 2) := by
  refine spectralEquivalence_stateSystem_of_lump d (c / Real.sqrt w_min) hM_lo hM_hi
    (fun v ↦ ?_) (fun v ↦ ?_)
  · rw [dotProduct_mulVec_symm_conj hK]
    simpa [star_trivial] using hM_inv.inv.posSemidef.dotProduct_mulVec_nonneg (K_h *ᵥ v)
  · rw [dotProduct_mulVec_symm_conj hK]
    have hinv_m := dotProduct_mulVec_inv_le_of_le hM hM_inv (div_pos hw (pow_pos hh 4))
      (fun w ↦ by
        rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hh 4)]
        simpa [mul_comm] using hMw_lo w) (K_h *ᵥ v)
    have hsq := dotProduct_mulVec_sq_inv_le_of_le hM hK (div_nonneg hc (sq_nonneg h))
      hK_nn hK_inv v
    rw [dotProduct_mulVec_symm_conj hK] at hsq
    calc dotProduct (K_h *ᵥ v) (M_inv_ρ⁻¹ *ᵥ (K_h *ᵥ v))
        ≤ (w_min / h ^ 4)⁻¹ * dotProduct (K_h *ᵥ v) (M_h⁻¹ *ᵥ (K_h *ᵥ v)) := hinv_m
      _ ≤ (w_min / h ^ 4)⁻¹ * ((c / h ^ 2) ^ 2 * dotProduct v (M_h *ᵥ v)) :=
        mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr (div_nonneg hw.le (by positivity)))
      _ = (c / Real.sqrt w_min) ^ 2 * dotProduct v (M_h *ᵥ v) := by
        simp only [div_pow, Real.sq_sqrt hw.le]; field_simp [hh.ne', hw.ne']

/-- **General-`d` conforming simplicial `P_1` inverse inequalities** derived from
`FiniteElement.exists_simplicial_l2_inverse_ineq` on any `(σ, Q)`-conforming simplicial mesh
`hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q` (`d ≥ 1`):
1. Variable `H⁻¹` inverse bound with local weights `diam(T)²`.
2. Uniform `H⁻¹` inverse bound `h² ∫_Ω ‖∇_h q‖² ≤ (C_inv * Q)² ‖q‖_{L²(Ω)}²`. -/
theorem exists_conformingMesh_p1_inverse_ineq (d : ℕ) [NeZero d] (σ : ℝ) :
    ∃ C_inv > 0, ∀ {Ω : Set (EuclideanSpace ℝ (Fin d))}
      {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)} {Q : ℝ}
      (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
      (q : FiniteElement.ConformingScalarFE hmesh 1),
      (∑ T ∈ mesh, (Metric.diam T.closedInterior) ^ 2 *
          ∫ x in T.closedInterior, ‖q.grad x‖ ^ 2 ≤ C_inv ^ 2 * ‖q‖ ^ 2) ∧
      (FiniteElement.simplexMeshDiam mesh ^ 2 * ∫ x in Ω, ‖q.grad x‖ ^ 2 ≤
          (C_inv * Q) ^ 2 * ‖q‖ ^ 2) := by
  obtain ⟨C_inv, hC_pos, hC_ineq⟩ := FiniteElement.exists_simplicial_l2_inverse_ineq d 1 σ
  refine ⟨C_inv, hC_pos, fun {Ω mesh Q} hmesh q ↦ ?_⟩
  have hcell : ∀ T ∈ mesh,
      (Metric.diam T.closedInterior) ^ 2 * ∫ x in T.closedInterior, ‖q.grad x‖ ^ 2 ≤
        C_inv ^ 2 * ∫ x in T.closedInterior, (q x) ^ 2 := fun T hT ↦ by
    let p := FiniteElement.localPolyRep hT (FiniteElement.ConformingFE.toSubmoduleLM q)
    have hgrad_ae : q.grad =ᵐ[MeasureTheory.volume.restrict T.closedInterior]
        gradient (p : EuclideanSpace ℝ (Fin d) → ℝ) :=
      hmesh.piecewiseGrad_ae_eq_on_closedInterior hT _
    have hq_eq : Set.EqOn (q : EuclideanSpace ℝ (Fin d) → ℝ)
        (p : EuclideanSpace ℝ (Fin d) → ℝ) T.closedInterior :=
      FiniteElement.eqOn_localPolyRep hT (FiniteElement.ConformingFE.toSubmoduleLM q)
    have hint1 : ∫ x in T.closedInterior, ‖q.grad x‖ ^ 2 =
        ∫ x in T.closedInterior, ‖gradient (p : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2 :=
      MeasureTheory.integral_congr_ae (hgrad_ae.mono fun x hx ↦ by simp [hx])
    have hint2 : ∫ x in T.closedInterior, (q x) ^ 2 =
        ∫ x in T.closedInterior, ((p : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2 :=
      MeasureTheory.setIntegral_congr_fun
        (FiniteElement.isClosed_closedInterior T).measurableSet
        fun x hx ↦ congrArg (· ^ 2) (hq_eq hx)
    have hdiam_pos : 0 < Metric.diam T.closedInterior :=
      FiniteElement.diam_closedInterior_pos T
    have hineq := hC_ineq T (hmesh.isShapeRegularSimplex hT)
      (p : EuclideanSpace ℝ (Fin d) → ℝ) p.2
    rw [hint1, hint2]
    calc (Metric.diam T.closedInterior) ^ 2 *
          ∫ x in T.closedInterior, ‖gradient (p : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2
        ≤ (Metric.diam T.closedInterior) ^ 2 *
            ((C_inv * (Metric.diam T.closedInterior)⁻¹) ^ 2 *
              ∫ x in T.closedInterior, ((p : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2) :=
          mul_le_mul_of_nonneg_left hineq (sq_nonneg _)
      _ = C_inv ^ 2 * ∫ x in T.closedInterior, ((p : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2 := by
          field_simp [hdiam_pos.ne']
  have hint_q : MeasureTheory.IntegrableOn (fun x ↦ (q x) ^ 2) Ω MeasureTheory.volume :=
    ((q.continuousOn_closure.pow 2).integrableOn_compact
      hmesh.isCompact_closure).mono_set _root_.subset_closure
  have hsum_q : ∑ T ∈ mesh, ∫ x in T.closedInterior, (q x) ^ 2 = ‖q‖ ^ 2 := by
    rw [← hmesh.setIntegral_eq_sum_closedInterior hint_q, q.norm_sq_eq_setIntegral]
    refine MeasureTheory.setIntegral_congr_fun hmesh.isOpen.measurableSet fun x _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  have hvar : ∑ T ∈ mesh, (Metric.diam T.closedInterior) ^ 2 *
      ∫ x in T.closedInterior, ‖q.grad x‖ ^ 2 ≤ C_inv ^ 2 * ‖q‖ ^ 2 := by
    calc ∑ T ∈ mesh, (Metric.diam T.closedInterior) ^ 2 *
          ∫ x in T.closedInterior, ‖q.grad x‖ ^ 2
        ≤ ∑ T ∈ mesh, C_inv ^ 2 * ∫ x in T.closedInterior, (q x) ^ 2 :=
          Finset.sum_le_sum fun T hT ↦ hcell T hT
      _ = C_inv ^ 2 * ∑ T ∈ mesh, ∫ x in T.closedInterior, (q x) ^ 2 := by
          rw [Finset.mul_sum]
      _ = C_inv ^ 2 * ‖q‖ ^ 2 := by rw [hsum_q]
  have hgrad_int : MeasureTheory.IntegrableOn (fun x ↦ ‖q.grad x‖ ^ 2)
      Ω MeasureTheory.volume := by
    have h : MeasureTheory.IntegrableOn
        (fun x ↦ ‖FiniteElement.piecewiseGrad
          (FiniteElement.ConformingFE.toSubmoduleLM q) x‖ ^ 2) Ω MeasureTheory.volume :=
      ((FiniteElement.memLp_piecewiseGrad hmesh
        (FiniteElement.ConformingFE.toSubmoduleLM q)).norm).integrable_sq
    exact h
  refine ⟨hvar, ?_⟩
  rw [hmesh.setIntegral_eq_sum_closedInterior hgrad_int, Finset.mul_sum]
  calc ∑ T ∈ mesh, FiniteElement.simplexMeshDiam mesh ^ 2 *
          ∫ x in T.closedInterior, ‖q.grad x‖ ^ 2
      ≤ ∑ T ∈ mesh, (Q * Metric.diam T.closedInterior) ^ 2 *
          ∫ x in T.closedInterior, ‖q.grad x‖ ^ 2 := by
        refine Finset.sum_le_sum fun T hT ↦ mul_le_mul_of_nonneg_right ?_
          (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)
        exact pow_le_pow_left₀ (FiniteElement.simplexMeshDiam_nonneg mesh)
          (hmesh.simplexMeshDiam_le_mul_diam hT) 2
    _ = Q ^ 2 * ∑ T ∈ mesh, (Metric.diam T.closedInterior) ^ 2 *
          ∫ x in T.closedInterior, ‖q.grad x‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun T _ ↦ by ring
    _ ≤ Q ^ 2 * (C_inv ^ 2 * ‖q‖ ^ 2) := mul_le_mul_of_nonneg_left hvar (sq_nonneg Q)
    _ = (C_inv * Q) ^ 2 * ‖q‖ ^ 2 := by ring

private lemma p1Gram_grad_inner_integrableOn {d : ℕ} [NeZero d] {σ Q : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    {I : Type*} (φ : I → FiniteElement.ConformingScalarFE hmesh 1) (i j : I) :
    MeasureTheory.IntegrableOn (fun x ↦ ⟪(φ i).grad x, (φ j).grad x⟫_ℝ) Ω MeasureTheory.volume := by
  have hlp : ∀ k : I, MeasureTheory.IntegrableOn
      (fun x ↦ ‖(φ k).grad x‖ ^ 2) Ω MeasureTheory.volume := fun k ↦
    ((FiniteElement.memLp_piecewiseGrad hmesh
      (FiniteElement.ConformingFE.toSubmoduleLM (φ k))).norm).integrable_sq
  refine MeasureTheory.Integrable.mono' ((hlp i).add (hlp j)) ?_ ?_
  · exact ((FiniteElement.memLp_piecewiseGrad hmesh
      (FiniteElement.ConformingFE.toSubmoduleLM (φ i))).aestronglyMeasurable).inner
      (FiniteElement.memLp_piecewiseGrad hmesh
        (FiniteElement.ConformingFE.toSubmoduleLM (φ j))).aestronglyMeasurable
  · filter_upwards with x
    have hcs := abs_real_inner_le_norm ((φ i).grad x) ((φ j).grad x)
    have ham : ‖(φ i).grad x‖ * ‖(φ j).grad x‖ ≤
        ‖(φ i).grad x‖ ^ 2 + ‖(φ j).grad x‖ ^ 2 := by
      nlinarith [sq_nonneg (‖(φ i).grad x‖ - ‖(φ j).grad x‖),
        norm_nonneg ((φ i).grad x), norm_nonneg ((φ j).grad x)]
    simpa [Real.norm_eq_abs] using hcs.trans ham

private lemma p1Gram_mass_quad_eq {d : ℕ} {σ Q : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    {I : Type*} [Fintype I] (φ : I → FiniteElement.ConformingScalarFE hmesh 1) (v : I → ℝ) :
    dotProduct v ((Matrix.of fun i j ↦ ⟪φ i, φ j⟫_ℝ) *ᵥ v) = ‖∑ i : I, v i • φ i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_left, inner_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_right]; ring

private lemma p1Gram_grad_norm_sq_eq {d : ℕ} [NeZero d] {σ Q : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)}
    {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q}
    {I : Type*} [Fintype I] (φ : I → FiniteElement.ConformingScalarFE hmesh 1) (v : I → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖(∑ i : I, v i • φ i).grad x‖ ^ 2 =
      ∑ i : I, ∑ j : I, v i * v j * ⟪(φ i).grad x, (φ j).grad x⟫_ℝ := by
  have hgrad_sum : (∑ i : I, v i • φ i).grad x = ∑ i : I, v i • (φ i).grad x := by
    have h1 : (∑ i : I, v i • φ i).grad = ∑ i : I, v i • (φ i).grad := by
      change FiniteElement.ConformingFE.gradLM (∑ i : I, v i • φ i) =
        ∑ i : I, v i • FiniteElement.ConformingFE.gradLM (φ i)
      simp only [map_sum, map_smul]
    simpa using congrFun h1 x
  rw [hgrad_sum, ← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_left, inner_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_right]; ring

/-- Conforming `P_1` stiffness-to-mass Gram matrix inverse inequality `0 ≤ K_h ≤ (c / h²) M_h`
with `c = (C_inv * Q)²` and `h = simplexMeshDiam mesh` for any nodal basis
`φ : I → FiniteElement.ConformingScalarFE hmesh 1` on a `(σ, Q)`-conforming simplicial mesh. -/
theorem p1Gram_stiffness_le_mass (d : ℕ) [NeZero d] (σ : ℝ) :
    ∃ C_inv > 0, ∀ {Ω : Set (EuclideanSpace ℝ (Fin d))}
      {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)} {Q : ℝ}
      (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
      {I : Type*} [Fintype I] [DecidableEq I]
      (φ : I → FiniteElement.ConformingScalarFE hmesh 1),
      let M_h : Matrix I I ℝ := Matrix.of fun i j ↦ ⟪φ i, φ j⟫_ℝ
      let K_h : Matrix I I ℝ := Matrix.of fun i j ↦ ∫ x in Ω, ⟪(φ i).grad x, (φ j).grad x⟫_ℝ
      M_h.IsSymm ∧ K_h.IsSymm ∧
      (∀ v : I → ℝ, 0 ≤ dotProduct v (K_h *ᵥ v)) ∧
      (∀ v : I → ℝ, dotProduct v (K_h *ᵥ v) ≤
        ((C_inv * Q) ^ 2 / FiniteElement.simplexMeshDiam mesh ^ 2) *
          dotProduct v (M_h *ᵥ v)) := by
  obtain ⟨C_inv, hC_pos, hC⟩ := exists_conformingMesh_p1_inverse_ineq d σ
  refine ⟨C_inv, hC_pos, fun {Ω mesh Q} hmesh {I} _ _ φ ↦ ?_⟩
  intro M_h K_h
  have hM_sym : M_h.IsSymm := by ext i j; simp [M_h, real_inner_comm]
  have hK_sym : K_h.IsSymm := by
    ext i j; simp only [K_h, Matrix.transpose_apply, Matrix.of_apply]
    exact MeasureTheory.setIntegral_congr_fun hmesh.isOpen.measurableSet
      fun _ _ ↦ real_inner_comm _ _
  have hquad_K : ∀ v : I → ℝ,
      dotProduct v (K_h *ᵥ v) = ∫ x in Ω, ‖(∑ i : I, v i • φ i).grad x‖ ^ 2 := fun v ↦ by
    simp_rw [p1Gram_grad_norm_sq_eq φ v]
    rw [MeasureTheory.integral_finsetSum _ fun i _ ↦
      MeasureTheory.integrable_finsetSum _ fun j _ ↦
        (p1Gram_grad_inner_integrableOn hmesh φ i j).const_mul (v i * v j)]
    simp only [dotProduct, Matrix.mulVec, K_h, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum _ fun j _ ↦
      (p1Gram_grad_inner_integrableOn hmesh φ i j).const_mul (v i * v j), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [MeasureTheory.integral_const_mul]; ring
  refine ⟨hM_sym, hK_sym, fun v ↦ ?_, fun v ↦ ?_⟩
  · rw [hquad_K]; exact MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
  · rw [hquad_K, p1Gram_mass_quad_eq hmesh φ v]
    rw [div_mul_eq_mul_div, le_div_iff₀' (sq_pos_of_pos hmesh.simplexMeshDiam_pos)]
    exact (hC hmesh (∑ i : I, v i • φ i)).2

/-- **Lemma 7** for constant `H⁻¹` regularization (`S_{ρh} = M_h + ρ K_h`, `ρ = h²`),
deriving `(1 / (d + 2)) C_h ≤ S_{ρh} ≤ (1 + c²) C_h` from `0 ≤ K_h ≤ (c² / h²) M_h`. -/
theorem spectralEquivalence_H1_of_firstOrder_inverse {I : Type*} [Fintype I]
    {C_h M_h K_h : Matrix I I ℝ} {h c : ℝ} (hh : 0 < h) (d : ℕ)
    (hM_lo : ∀ v : I → ℝ,
      (1 / ((d : ℝ) + 2)) * dotProduct v (C_h *ᵥ v) ≤ dotProduct v (M_h *ᵥ v))
    (hM_hi : ∀ v : I → ℝ, dotProduct v (M_h *ᵥ v) ≤ dotProduct v (C_h *ᵥ v))
    (hK_nn : ∀ v : I → ℝ, 0 ≤ dotProduct v (K_h *ᵥ v))
    (hK_inv : ∀ v : I → ℝ,
      dotProduct v (K_h *ᵥ v) ≤ (c ^ 2 / h ^ 2) * dotProduct v (M_h *ᵥ v)) :
    IsSpectrallyEquivalent C_h (M_h + h ^ 2 • K_h) (1 / ((d : ℝ) + 2)) (1 + c ^ 2) := by
  refine spectralEquivalence_stateSystem_of_lump d c hM_lo hM_hi (fun v ↦ ?_) fun v ↦ ?_
  · rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg (sq_nonneg h) (hK_nn v)
  · rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left (hK_inv v) (sq_nonneg h)).trans_eq (by field_simp [hh.ne'])

/-- Conforming `P_1` variable-stiffness Gram matrix inverse inequality
`0 ≤ K_{ρ_h,h} ≤ C_inv² M_h` with element weights `ρ_h|_T = diam(T)²` for any nodal basis
`φ : I → FiniteElement.ConformingScalarFE hmesh 1` on a `(σ, Q)`-conforming simplicial mesh. -/
theorem p1Gram_variableStiffness_le_mass (d : ℕ) [NeZero d] (σ : ℝ) :
    ∃ C_inv > 0, ∀ {Ω : Set (EuclideanSpace ℝ (Fin d))}
      {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)} {Q : ℝ}
      (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
      {I : Type*} [Fintype I] [DecidableEq I]
      (φ : I → FiniteElement.ConformingScalarFE hmesh 1),
      let M_h : Matrix I I ℝ := Matrix.of fun i j ↦ ⟪φ i, φ j⟫_ℝ
      let K_var : Matrix I I ℝ := Matrix.of fun i j ↦ ∑ T ∈ mesh,
        (Metric.diam T.closedInterior) ^ 2 *
          ∫ x in T.closedInterior, ⟪(φ i).grad x, (φ j).grad x⟫_ℝ
      M_h.IsSymm ∧ K_var.IsSymm ∧ (∀ v : I → ℝ, 0 ≤ dotProduct v (K_var *ᵥ v)) ∧
      (∀ v : I → ℝ, dotProduct v (K_var *ᵥ v) ≤ C_inv ^ 2 * dotProduct v (M_h *ᵥ v)) := by
  obtain ⟨C_inv, hC_pos, hC⟩ := exists_conformingMesh_p1_inverse_ineq d σ
  refine ⟨C_inv, hC_pos, fun {Ω mesh Q} hmesh {I} _ _ φ ↦ ?_⟩; intro M_h K_var
  have hM_sym : M_h.IsSymm := by ext i j; simp [M_h, real_inner_comm]
  have hK_sym : K_var.IsSymm := by
    ext i j; simp only [K_var, Matrix.transpose_apply, Matrix.of_apply]
    refine Finset.sum_congr rfl fun T _ ↦ congrArg _ (MeasureTheory.setIntegral_congr_fun
      (FiniteElement.isClosed_closedInterior T).measurableSet fun _ _ ↦ real_inner_comm _ _)
  have hcell_int : ∀ T ∈ mesh, ∀ i j : I, MeasureTheory.IntegrableOn
      (fun x ↦ ⟪(φ i).grad x, (φ j).grad x⟫_ℝ) T.closedInterior MeasureTheory.volume :=
    fun T hT i j ↦ ((MeasureTheory.integrableOn_congr_set_ae hmesh.ae_eq_closure).mp
      (p1Gram_grad_inner_integrableOn hmesh φ i j)).mono_set
      (hmesh.closedInterior_subset_closure hT)
  have hquad_K : ∀ v : I → ℝ, dotProduct v (K_var *ᵥ v) = ∑ T ∈ mesh,
      (Metric.diam T.closedInterior) ^ 2 *
        ∫ x in T.closedInterior, ‖(∑ i : I, v i • φ i).grad x‖ ^ 2 := fun v ↦ by
    have hcell : ∀ T ∈ mesh,
        (Metric.diam T.closedInterior) ^ 2 *
          ∫ x in T.closedInterior, ‖(∑ i : I, v i • φ i).grad x‖ ^ 2 =
        ∑ i : I, ∑ j : I, v i * v j * ((Metric.diam T.closedInterior) ^ 2 *
          ∫ x in T.closedInterior, ⟪(φ i).grad x, (φ j).grad x⟫_ℝ) := fun T hT ↦ by
      simp_rw [p1Gram_grad_norm_sq_eq φ v]
      rw [MeasureTheory.integral_finsetSum _ fun i _ ↦ MeasureTheory.integrable_finsetSum _
        fun j _ ↦ (hcell_int T hT i j).const_mul (v i * v j), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [MeasureTheory.integral_finsetSum _ fun j _ ↦
        (hcell_int T hT i j).const_mul (v i * v j), Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [MeasureTheory.integral_const_mul]; ring
    rw [Finset.sum_congr rfl fun T hT ↦ hcell T hT, Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := mesh)]
    simp only [dotProduct, Matrix.mulVec, K_var, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; simp_rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun T _ ↦ by ring
  refine ⟨hM_sym, hK_sym, fun v ↦ ?_, fun v ↦ ?_⟩
  · rw [hquad_K]; exact Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (sq_nonneg _) (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)
  · rw [hquad_K, p1Gram_mass_quad_eq hmesh φ v]; exact (hC hmesh (∑ i : I, v i • φ i)).1

/-- End-to-end **Lemma 7** on conforming simplicial `P_1` meshes for constant `H⁻¹`
regularization (`S_{ρh} = M_h + h² K_h`). -/
theorem isSpectrallyEquivalent_p1Gram_H1 (d : ℕ) [NeZero d] (σ : ℝ) :
    ∃ C_inv > 0, ∀ {Ω : Set (EuclideanSpace ℝ (Fin d))}
      {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)} {Q : ℝ}
      (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
      {I : Type*} [Fintype I] [DecidableEq I]
      (φ : I → FiniteElement.ConformingScalarFE hmesh 1) (C_h : Matrix I I ℝ),
      let M_h : Matrix I I ℝ := Matrix.of fun i j ↦ ⟪φ i, φ j⟫_ℝ
      let K_h : Matrix I I ℝ := Matrix.of fun i j ↦ ∫ x in Ω, ⟪(φ i).grad x, (φ j).grad x⟫_ℝ
      let h := FiniteElement.simplexMeshDiam mesh
      (∀ v : I → ℝ, (1 / ((d : ℝ) + 2)) * dotProduct v (C_h *ᵥ v) ≤ dotProduct v (M_h *ᵥ v)) →
      (∀ v : I → ℝ, dotProduct v (M_h *ᵥ v) ≤ dotProduct v (C_h *ᵥ v)) →
      IsSpectrallyEquivalent C_h (M_h + h ^ 2 • K_h)
        (1 / ((d : ℝ) + 2)) (1 + (C_inv * Q) ^ 2) := by
  obtain ⟨C_inv, hC_pos, hG⟩ := p1Gram_stiffness_le_mass d σ
  refine ⟨C_inv, hC_pos, fun {Ω mesh Q} hmesh {I} _ _ φ C_h ↦ ?_⟩; intro M_h K_h h hlo hhi
  obtain ⟨_, _, hK_nn, hK_inv⟩ := hG hmesh φ
  exact spectralEquivalence_H1_of_firstOrder_inverse hmesh.simplexMeshDiam_pos d hlo hhi hK_nn
    hK_inv

/-- End-to-end **Lemma 7** on conforming simplicial `P_1` meshes for variable `H⁻¹`
regularization (`S_{ρh} = M_h + K_{ρ_h,h}` with `ρ_h|_T = diam(T)²`). -/
theorem isSpectrallyEquivalent_p1Gram_variableH1 (d : ℕ) [NeZero d] (σ : ℝ) :
    ∃ C_inv > 0, ∀ {Ω : Set (EuclideanSpace ℝ (Fin d))}
      {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)} {Q : ℝ}
      (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
      {I : Type*} [Fintype I] [DecidableEq I]
      (φ : I → FiniteElement.ConformingScalarFE hmesh 1) (C_h : Matrix I I ℝ),
      let M_h : Matrix I I ℝ := Matrix.of fun i j ↦ ⟪φ i, φ j⟫_ℝ
      let K_var : Matrix I I ℝ := Matrix.of fun i j ↦ ∑ T ∈ mesh,
        (Metric.diam T.closedInterior) ^ 2 *
          ∫ x in T.closedInterior, ⟪(φ i).grad x, (φ j).grad x⟫_ℝ
      (∀ v : I → ℝ, (1 / ((d : ℝ) + 2)) * dotProduct v (C_h *ᵥ v) ≤ dotProduct v (M_h *ᵥ v)) →
      (∀ v : I → ℝ, dotProduct v (M_h *ᵥ v) ≤ dotProduct v (C_h *ᵥ v)) →
      IsSpectrallyEquivalent C_h (M_h + K_var) (1 / ((d : ℝ) + 2)) (1 + C_inv ^ 2) := by
  obtain ⟨C_inv, hC_pos, hG⟩ := p1Gram_variableStiffness_le_mass d σ
  refine ⟨C_inv, hC_pos, fun {Ω mesh Q} hmesh {I} _ _ φ C_h ↦ ?_⟩; intro M_h K_var hlo hhi
  obtain ⟨_, _, hK_nn, hK_inv⟩ := hG hmesh φ
  exact spectralEquivalence_stateSystem_of_lump d C_inv hlo hhi hK_nn hK_inv

/-- End-to-end **Lemma 7** on conforming simplicial `P_1` meshes for constant `L²`
regularization (`S_{ρh} = M_h + h⁴ K_h C_h⁻¹ K_h`). -/
theorem isSpectrallyEquivalent_p1Gram_L2 (d : ℕ) [NeZero d] (σ : ℝ) :
    ∃ C_inv > 0, ∀ {Ω : Set (EuclideanSpace ℝ (Fin d))}
      {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)} {Q : ℝ}
      (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
      {I : Type*} [Fintype I] [DecidableEq I]
      (φ : I → FiniteElement.ConformingScalarFE hmesh 1) (C_h : Matrix I I ℝ),
      let M_h : Matrix I I ℝ := Matrix.of fun i j ↦ ⟪φ i, φ j⟫_ℝ
      let K_h : Matrix I I ℝ := Matrix.of fun i j ↦ ∫ x in Ω, ⟪(φ i).grad x, (φ j).grad x⟫_ℝ
      let h := FiniteElement.simplexMeshDiam mesh
      C_h.PosDef → M_h.PosDef →
      (∀ v : I → ℝ, (1 / ((d : ℝ) + 2)) * dotProduct v (C_h *ᵥ v) ≤ dotProduct v (M_h *ᵥ v)) →
      (∀ v : I → ℝ, dotProduct v (M_h *ᵥ v) ≤ dotProduct v (C_h *ᵥ v)) →
      IsSpectrallyEquivalent C_h (M_h + h ^ 4 • (K_h * C_h⁻¹ * K_h))
        (1 / ((d : ℝ) + 2)) (1 + ((C_inv * Q) ^ 2) ^ 2) := by
  obtain ⟨C_inv, hC_pos, hG⟩ := p1Gram_stiffness_le_mass d σ
  refine ⟨C_inv, hC_pos, fun {Ω mesh Q} hmesh {I} _ _ φ C_h ↦ ?_⟩; intro M_h K_h h hC hM hlo hhi
  obtain ⟨_, hK_sym, hK_nn, hK_inv⟩ := hG hmesh φ
  exact spectralEquivalence_L2_of_firstOrder_inverse hC hM hK_sym
    hmesh.simplexMeshDiam_pos (sq_nonneg _) d hlo hhi hK_nn hK_inv

/-- End-to-end **Lemma 7** on conforming simplicial `P_1` meshes for variable `L²`
regularization (`S_{ρh} = M_h + K_h M_{1/ρ_h,h}⁻¹ K_h`). -/
theorem isSpectrallyEquivalent_p1Gram_variableL2 (d : ℕ) [NeZero d] (σ : ℝ) :
    ∃ C_inv > 0, ∀ {Ω : Set (EuclideanSpace ℝ (Fin d))}
      {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)} {Q : ℝ}
      (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
      {I : Type*} [Fintype I] [DecidableEq I]
      (φ : I → FiniteElement.ConformingScalarFE hmesh 1) (C_h M_inv_ρ : Matrix I I ℝ)
      {w_min : ℝ},
      let M_h : Matrix I I ℝ := Matrix.of fun i j ↦ ⟪φ i, φ j⟫_ℝ
      let K_h : Matrix I I ℝ := Matrix.of fun i j ↦ ∫ x in Ω, ⟪(φ i).grad x, (φ j).grad x⟫_ℝ
      let h := FiniteElement.simplexMeshDiam mesh
      0 < w_min → M_h.PosDef → M_inv_ρ.PosDef →
      (∀ v : I → ℝ, (1 / ((d : ℝ) + 2)) * dotProduct v (C_h *ᵥ v) ≤ dotProduct v (M_h *ᵥ v)) →
      (∀ v : I → ℝ, dotProduct v (M_h *ᵥ v) ≤ dotProduct v (C_h *ᵥ v)) →
      (∀ v : I → ℝ, w_min * dotProduct v (M_h *ᵥ v) ≤ h ^ 4 * dotProduct v (M_inv_ρ *ᵥ v)) →
      IsSpectrallyEquivalent C_h (M_h + K_h * M_inv_ρ⁻¹ * K_h)
        (1 / ((d : ℝ) + 2)) (1 + ((C_inv * Q) ^ 2 / Real.sqrt w_min) ^ 2) := by
  obtain ⟨C_inv, hC_pos, hG⟩ := p1Gram_stiffness_le_mass d σ
  refine ⟨C_inv, hC_pos, fun {Ω mesh Q} hmesh {I} _ _ φ C_h M_inv_ρ {w_min} ↦ ?_⟩
  intro M_h K_h h hw hM hMw hlo hhi hMw_lo
  obtain ⟨_, hK_sym, hK_nn, hK_inv⟩ := hG hmesh φ
  exact spectralEquivalence_variableL2_of_firstOrder_inverse hM hMw hK_sym
    hmesh.simplexMeshDiam_pos (sq_nonneg _) hw d hlo hhi hMw_lo hK_nn hK_inv

end GeneralSimplicialLemma7
end SimplexLumpingAndLemma7
end Papers.arxiv_2505_19062
