module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michaël Darche, Raphaël Assier, Sébastien
   Guenneau, Bruno Lombard, Marie Touboul, "Scattering of transient waves by an interface with
   time-modulated jump conditions", arXiv:2503.23129 (v2), https://arxiv.org/abs/2503.23129.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2503_23129.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# First-Order Formulation, ESIM Jump Hierarchy, and Smooth Source Pulse

First-order velocity-stress boundary-value problem, Explicit Simplified Interface Method (ESIM)
higher-order jump hierarchy for time-modulated interfaces, consistency-order selection rule,
compactly supported `C^6` truncated-sinusoid forcing, and right-going Cauchy initial data for
`arXiv:2503.23129v2` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2503_23129.waveFieldVec`, `Papers.arxiv_2503_23129.forcingVec`,
  `Papers.arxiv_2503_23129.bulkFluxMatrix`, `Papers.arxiv_2503_23129.interfaceCapMatrix`,
  `Papers.arxiv_2503_23129.interfaceDissipMatrix`,
  `Papers.arxiv_2503_23129.IsFirstOrderWaveBVPOn`,
  `Papers.arxiv_2503_23129.isFirstOrderWaveBVPOn_waveFieldVec_iff`: `2 × 2` velocity-stress BVP
  and equivalence with the scalar wave and modulated-jump system.
- `Papers.arxiv_2503_23129.esimBlockPlus`, `Papers.arxiv_2503_23129.esimBlockMinus`,
  `Papers.arxiv_2503_23129.esimOpPlus`, `Papers.arxiv_2503_23129.esimOpMinus`,
  `Papers.arxiv_2503_23129.esimJetVec`, `Papers.arxiv_2503_23129.esim_higher_order_jump`,
  `Papers.arxiv_2503_23129.esimTransferOp`, `Papers.arxiv_2503_23129.esim_truncated_transfer`,
  `Papers.arxiv_2503_23129.esimTransferOp_perfectBonding`,
  `Papers.arxiv_2503_23129.isUnit_esimOpPlus_plexiglass_order_one`: ESIM higher-order jump
  operators, block recursion API, truncated transfer operator, and non-degenerate invertibility.
- `Papers.arxiv_2503_23129.optimalEsimOrder`, `Papers.arxiv_2503_23129.optimalEsimOrder_le`,
  `Papers.arxiv_2503_23129.optimalEsimOrder_ader4`: optimal odd ESIM derivation order.
- `Papers.arxiv_2503_23129.truncatedSinusoidPulse`,
  `Papers.arxiv_2503_23129.contDiff_six_truncatedSinusoidPulse`,
  `Papers.arxiv_2503_23129.rightGoingCauchyData`,
  `Papers.arxiv_2503_23129.bulkFluxMatrix_mulVec_rightGoingCauchyData`: global `C^6` source pulse
  and pure right-going Cauchy initial data.

## Source correspondence

- `crmeca-V2_clean.tex`, Section 3.1 (Eqs. (3.1)–(3.2)), Section 3.2 (Eqs. (3.4)–(3.9)),
  and Section 3.3 (Eqs. (3.10), (3.12), Figure 3(a)).

## Formalization Notes

- Section 3.2 (`arXiv:2503.23129v2`, line 654): `𝐂_k^±(t)` is described in prose as block lower
  diagonal, whereas row `i` (`0 ≤ i < k`) incorporates the `(i + 1)`-th spatial-derivative term
  with matrix `𝐁(t) (𝐀^±)^(i+1)` and thus has one nonzero superdiagonal `2 × 2` block `(i, i + 1)`
  when `𝐁(t) ≠ 0` (block lower Hessenberg, witnessed by `esimOpPlus_superdiag_plexiglass_ne_zero`).
- Section 3.3 (Eq. (3.10), lines 708–718, and Figure 3(a)): Eq. (3.10) prints
  `𝐔(x, 0) = (ρ, -1/c)ᵀ S(t₀ - x/c)` for a right-going initial wave in `𝐔 = (v, σ)ᵀ`, whereas the
  `+c` right-going eigenvector with stress `-S` is `((ρ c)⁻¹, -1)ᵀ S(t₀ - x/c)` (matching
  Figure 3(a) peak velocity `≈ 2.98 × 10⁻⁷` m/s on Plexiglass; witnessed by
  `printedCauchyData_not_rightGoing_plexiglass`).
-/

public section

namespace Papers.arxiv_2503_23129

open Filter Topology Set
open scoped Matrix ContDiff

/-! ### First-order `2 × 2` velocity-stress formulation -/

/-- Two-component velocity-stress state vector `𝐔(x, t) = (v(x, t), σ(x, t))ᵀ`. -/
def waveFieldVec (v σ : ℝ → ℝ → ℝ) (x t : ℝ) : Fin 2 → ℝ := ![v x t, σ x t]
/-- Explicit vector formula for `waveFieldVec`. -/
theorem waveFieldVec_def (v σ : ℝ → ℝ → ℝ) (x t : ℝ) :
    waveFieldVec v σ x t = ![v x t, σ x t] := by rfl
@[simp] private theorem waveFieldVec_zero (v σ : ℝ → ℝ → ℝ) (x t : ℝ) :
    waveFieldVec v σ x t 0 = v x t := by rfl
@[simp] private theorem waveFieldVec_one (v σ : ℝ → ℝ → ℝ) (x t : ℝ) :
    waveFieldVec v σ x t 1 = σ x t := by rfl
/-- Two-component body-force vector `𝐅(x, t) = (F(x, t) / ρ(x), 0)ᵀ`. -/
noncomputable def forcingVec (M : ElasticMedium) (F : ℝ → ℝ → ℝ) (x t : ℝ) : Fin 2 → ℝ :=
  ![F x t / M.density x, 0]
/-- Explicit vector formula for `forcingVec`. -/
theorem forcingVec_def (M : ElasticMedium) (F : ℝ → ℝ → ℝ) (x t : ℝ) :
    forcingVec M F x t = ![F x t / M.density x, 0] := by rfl
/-- First-order bulk acoustic/elastic flux matrix `𝐀(x) = [[0, -1/ρ(x)], [-E(x), 0]]`. -/
noncomputable def bulkFluxMatrix (M : ElasticMedium) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, -(1 / M.density x)], ![-M.youngModulus x, 0]]
/-- Action of `bulkFluxMatrix M x` on a two-component state vector. -/
@[simp] theorem bulkFluxMatrix_mulVec (M : ElasticMedium) (x : ℝ) (w : Fin 2 → ℝ) :
    bulkFluxMatrix M x *ᵥ w = ![-(w 1 / M.density x), -(M.youngModulus x * w 0)] := by
  rw [show bulkFluxMatrix M x =
    Matrix.of ![![0, -(1 / M.density x)], ![-M.youngModulus x, 0]] from rfl]
  ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, div_eq_mul_inv, mul_comm]
/-- Time-modulated interface compliance-inertia matrix `𝐁(t) = [[0, 𝒞(t)], [ℳ(t), 0]]`. -/
def interfaceCapMatrix (I : InterfaceModulation) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, I.compliance t], ![I.inertia t, 0]]
/-- Action of `interfaceCapMatrix I t` on a two-component vector. -/
@[simp] theorem interfaceCapMatrix_mulVec (I : InterfaceModulation) (t : ℝ) (w : Fin 2 → ℝ) :
    interfaceCapMatrix I t *ᵥ w = ![I.compliance t * w 1, I.inertia t * w 0] := by
  rw [show interfaceCapMatrix I t =
    Matrix.of ![![0, I.compliance t], ![I.inertia t, 0]] from rfl]
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
/-- For perfect bonding (`𝒞 = ℳ = 0`), the compliance-inertia matrix vanishes identically. -/
@[simp] theorem interfaceCapMatrix_perfectBonding :
    interfaceCapMatrix perfectBondingModulation = 0 := by
  ext t i j; fin_cases i <;> fin_cases j <;> simp [interfaceCapMatrix]
/-- Time-modulated interface dissipation matrix `𝐄(t) = [[0, 𝒬_C(t)], [𝒬_M(t), 0]]`. -/
def interfaceDissipMatrix (I : InterfaceModulation) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, I.complianceDissip t], ![I.inertiaDissip t, 0]]
/-- Action of `interfaceDissipMatrix I t` on a two-component vector. -/
@[simp] theorem interfaceDissipMatrix_mulVec (I : InterfaceModulation) (t : ℝ) (w : Fin 2 → ℝ) :
    interfaceDissipMatrix I t *ᵥ w = ![I.complianceDissip t * w 1, I.inertiaDissip t * w 0] := by
  rw [show interfaceDissipMatrix I t =
    Matrix.of ![![0, I.complianceDissip t], ![I.inertiaDissip t, 0]] from rfl]
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
/-- For perfect bonding (`𝒬_C = 𝒬_M = 0`), the interface dissipation matrix vanishes identically. -/
@[simp] theorem interfaceDissipMatrix_perfectBonding :
    interfaceDissipMatrix perfectBondingModulation = 0 := by
  ext t i j; fin_cases i <;> fin_cases j <;> simp [interfaceDissipMatrix]
/-- First-order `2 × 2` velocity-stress boundary-value problem away from `x₀` with time-modulated
interface jump conditions at `x₀` for times `t ∈ Tset`. -/
def IsFirstOrderWaveBVPOn (M : ElasticMedium) (I : InterfaceModulation)
    (x₀ : ℝ) (Tset : Set ℝ) (F : ℝ → ℝ → ℝ) (U : ℝ → ℝ → Fin 2 → ℝ) : Prop :=
  (∀ x ≠ x₀, ∀ t ∈ Tset, DifferentiableAt ℝ (fun s ↦ U x s) t ∧
    DifferentiableAt ℝ (fun y ↦ U y t) x ∧
    deriv (fun s ↦ U x s) t + bulkFluxMatrix M x *ᵥ deriv (fun y ↦ U y t) x = forcingVec M F x t) ∧
  (∀ t ∈ Tset, HasSideLimitsAt (fun x ↦ U x t) x₀ ∧
    DifferentiableAt ℝ (fun s ↦ interfaceCapMatrix I s *ᵥ meanAt (fun x ↦ U x s) x₀) t ∧
    jumpAt (fun x ↦ U x t) x₀ =
      deriv (fun s ↦ interfaceCapMatrix I s *ᵥ meanAt (fun x ↦ U x s) x₀) t +
        interfaceDissipMatrix I t *ᵥ meanAt (fun x ↦ U x t) x₀)

private theorem cap_meanAt_eventuallyEq (I : InterfaceModulation) {x₀ : ℝ} {Tset : Set ℝ}
    (hT : IsOpen Tset) {v σ : ℝ → ℝ → ℝ}
    (hlim : ∀ s ∈ Tset, HasSideLimitsAt (fun x ↦ waveFieldVec v σ x s) x₀) {t : ℝ} (ht : t ∈ Tset) :
    (fun s ↦ interfaceCapMatrix I s *ᵥ meanAt (fun x ↦ waveFieldVec v σ x s) x₀) =ᶠ[𝓝 t]
      fun s ↦ ![I.compliance s * meanAt (fun x ↦ σ x s) x₀,
        I.inertia s * meanAt (fun x ↦ v x s) x₀] := by
  filter_upwards [hT.mem_nhds ht] with s hs
  rw [interfaceCapMatrix_mulVec, meanAt_pi_apply (hlim s hs) 0, meanAt_pi_apply (hlim s hs) 1]; rfl

/-- Equivalence on any open time set `Tset` between the vector first-order boundary-value problem
for `waveFieldVec v σ` and the scalar velocity-stress system with modulated jump conditions. -/
theorem isFirstOrderWaveBVPOn_waveFieldVec_iff {M : ElasticMedium} {I : InterfaceModulation}
    {x₀ : ℝ} {Tset : Set ℝ} (hT : IsOpen Tset) {F v σ : ℝ → ℝ → ℝ} :
    IsFirstOrderWaveBVPOn M I x₀ Tset F (waveFieldVec v σ) ↔
      IsWaveFieldOffOn M x₀ Tset F v σ ∧ ∀ t ∈ Tset, HasModulatedJumpAt I x₀ v σ t := by
  rw [IsFirstOrderWaveBVPOn, isWaveFieldOffOn_def]
  refine and_congr (forall₂_congr fun x _ ↦ forall₂_congr fun t _ ↦ ⟨?_, ?_⟩) ?_
  · rintro ⟨hUt, hUx, heq⟩
    have hUt' := differentiableAt_pi.mp hUt; have hUx' := differentiableAt_pi.mp hUx
    have h0 := congr_fun heq 0; have h1 := congr_fun heq 1
    rw [Pi.add_apply, deriv_pi hUt', deriv_pi hUx'] at h0 h1
    simp only [waveFieldVec_zero, waveFieldVec_one, bulkFluxMatrix_mulVec, forcingVec_def,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    field_simp [M.density_ne_zero x] at h0
    exact ⟨hUt' 0, hUx' 1, hUx' 0, hUt' 1, by linarith, by linarith⟩
  · rintro ⟨hvt, hσx, hvx, hσt, hmom, hhooke⟩
    have hUt : ∀ i, DifferentiableAt ℝ (fun s ↦ waveFieldVec v σ x s i) t :=
      Fin.forall_fin_two.mpr ⟨hvt, hσt⟩
    have hUx : ∀ i, DifferentiableAt ℝ (fun y ↦ waveFieldVec v σ y t i) x :=
      Fin.forall_fin_two.mpr ⟨hvx, hσx⟩
    refine ⟨differentiableAt_pi.mpr hUt, differentiableAt_pi.mpr hUx, funext fun i ↦ ?_⟩
    rw [Pi.add_apply, deriv_pi hUt, deriv_pi hUx]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, waveFieldVec_zero, waveFieldVec_one,
      bulkFluxMatrix_mulVec, forcingVec_def, Matrix.cons_val_zero, Matrix.cons_val_one]
    · field_simp [M.density_ne_zero x]; linarith
    · linarith
  · have hPoint (hlim : ∀ s ∈ Tset, HasSideLimitsAt (fun x ↦ waveFieldVec v σ x s) x₀)
        {t : ℝ} (ht : t ∈ Tset) :
        (DifferentiableAt ℝ (fun s ↦ interfaceCapMatrix I s *ᵥ
            meanAt (fun x ↦ waveFieldVec v σ x s) x₀) t ∧
          jumpAt (fun x ↦ waveFieldVec v σ x t) x₀ =
            deriv (fun s ↦ interfaceCapMatrix I s *ᵥ meanAt (fun x ↦ waveFieldVec v σ x s) x₀) t +
              interfaceDissipMatrix I t *ᵥ meanAt (fun x ↦ waveFieldVec v σ x t) x₀) ↔
          DifferentiableAt ℝ (fun s ↦ I.compliance s * meanAt (fun x ↦ σ x s) x₀) t ∧
          DifferentiableAt ℝ (fun s ↦ I.inertia s * meanAt (fun x ↦ v x s) x₀) t ∧
          jumpAt (fun x ↦ v x t) x₀ = deriv (fun s ↦ I.compliance s * meanAt (fun x ↦ σ x s) x₀) t +
            I.complianceDissip t * meanAt (fun x ↦ σ x t) x₀ ∧
          jumpAt (fun x ↦ σ x t) x₀ = deriv (fun s ↦ I.inertia s * meanAt (fun x ↦ v x s) x₀) t +
            I.inertiaDissip t * meanAt (fun x ↦ v x t) x₀ := by
      have hev := cap_meanAt_eventuallyEq I hT hlim ht
      rw [hev.differentiableAt_iff, differentiableAt_pi, Fin.forall_fin_two, hev.deriv_eq,
        and_assoc]; refine and_congr_right fun hd₁ ↦ and_congr_right fun hd₂ ↦ ?_
      rw [deriv_pi (Fin.forall_fin_two.mpr ⟨hd₁, hd₂⟩), funext_iff, Fin.forall_fin_two]
      simp [jumpAt_pi_apply (hlim t ht), meanAt_pi_apply (hlim t ht)]
    constructor <;> intro hjump t ht
    · rw [hasModulatedJumpAt_def]; have hlim := hasSideLimitsAt_pi_iff.mp (hjump t ht).1
      exact ⟨hlim 0, hlim 1, (hPoint (fun s hs ↦ (hjump s hs).1) ht).mp (hjump t ht).2⟩
    · have hlim : ∀ s ∈ Tset, HasSideLimitsAt (fun x ↦ waveFieldVec v σ x s) x₀ := fun s hs ↦ by
        have hs' := hjump s hs; rw [hasModulatedJumpAt_def] at hs'
        exact hasSideLimitsAt_pi_iff.mpr (Fin.forall_fin_two.mpr ⟨hs'.1, hs'.2.1⟩)
      have ht' := hjump t ht; rw [hasModulatedJumpAt_def] at ht'
      exact ⟨hlim t ht, (hPoint hlim ht).mpr ht'.2.2⟩

/-- Determinant of the bulk flux matrix `𝐀(x)` equals `-(c(x))²`. -/
@[simp] theorem det_bulkFluxMatrix (M : ElasticMedium) (x : ℝ) :
    (bulkFluxMatrix M x).det = -(M.soundSpeed x) ^ 2 := by
  rw [Matrix.det_fin_two, bulkFluxMatrix]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    M.youngModulus_eq_density_mul_soundSpeed_sq x]
  field_simp [M.density_ne_zero x]; ring

/-- Invertibility of the bulk flux matrix `𝐀(x)` at every spatial point. -/
theorem isUnit_bulkFluxMatrix (M : ElasticMedium) (x : ℝ) : IsUnit (bulkFluxMatrix M x) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_bulkFluxMatrix, isUnit_iff_ne_zero]
  exact neg_ne_zero.mpr (pow_ne_zero 2 (M.soundSpeed_pos x).ne')

private theorem bulkFluxMatrix_mulVec_eigenvec (M : ElasticMedium) (x s : ℝ) (hs : s ^ 2 = 1) :
    bulkFluxMatrix M x *ᵥ ![1, -s * M.impedance x] =
      (s * M.soundSpeed x) • ![1, -s * M.impedance x] := by
  ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, bulkFluxMatrix_mulVec,
    Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul, M.impedance_def,
    M.youngModulus_eq_density_mul_soundSpeed_sq x]
  · field_simp [M.density_ne_zero x]
  · linear_combination -M.density x * (M.soundSpeed x) ^ 2 * hs.symm

/-- Right-going characteristic eigenpair of `𝐀(x)` with eigenvalue `+c(x)` and eigenvector
`(1, -Z(x))ᵀ`. -/
theorem bulkFluxMatrix_mulVec_rightEigenvec (M : ElasticMedium) (x : ℝ) :
    bulkFluxMatrix M x *ᵥ ![1, -M.impedance x] = M.soundSpeed x • ![1, -M.impedance x] := by
  simpa using bulkFluxMatrix_mulVec_eigenvec M x 1 (by norm_num)

/-- Left-going characteristic eigenpair of `𝐀(x)` with eigenvalue `-c(x)` and eigenvector
`(1, +Z(x))ᵀ`. -/
theorem bulkFluxMatrix_mulVec_leftEigenvec (M : ElasticMedium) (x : ℝ) :
    bulkFluxMatrix M x *ᵥ ![1, M.impedance x] = (-M.soundSpeed x) • ![1, M.impedance x] := by
  simpa using bulkFluxMatrix_mulVec_eigenvec M x (-1) (by norm_num)

/-! ### ESIM higher-order jump relations for time-modulated interfaces -/

/-- Entrywise time derivative of a time-dependent real matrix `𝐌(t)`. -/
noncomputable def matrixDeriv {m n : Type*} (M : ℝ → Matrix m n ℝ) (t : ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ deriv (fun s ↦ M s i j) t
/-- Entry `(i, j)` of `matrixDeriv M t` is `deriv (fun s ↦ M s i j) t`. -/
@[simp] theorem matrixDeriv_apply {m n : Type*} (M : ℝ → Matrix m n ℝ) (t : ℝ) (i : m) (j : n) :
    matrixDeriv M t i j = deriv (fun s ↦ M s i j) t := by rfl
@[simp] private theorem matrixDeriv_const {m n : Type*} (C : Matrix m n ℝ) (t : ℝ) :
    matrixDeriv (fun _ ↦ C) t = 0 := by ext i j; simp [matrixDeriv]
@[simp] private theorem matrixDeriv_zero {m n : Type*} (t : ℝ) :
    matrixDeriv (0 : ℝ → Matrix m n ℝ) t = 0 := by ext i j; simp [matrixDeriv]
private theorem hasDerivAt_matrixDeriv_mulVec {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {u : ℝ → Fin 2 → ℝ} {u' : Fin 2 → ℝ} {t : ℝ}
    (hM : ∀ i j, DifferentiableAt ℝ (fun s ↦ M s i j) t) (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s ↦ M s *ᵥ u s) (matrixDeriv M t *ᵥ u t + M t *ᵥ u') t := by
  rw [hasDerivAt_pi] at hu ⊢; intro i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.add_apply, matrixDeriv_apply]
  convert (((hM i 0).hasDerivAt.mul (hu 0)).add ((hM i 1).hasDerivAt.mul (hu 1))) using 1; ring

section EsimImplicit
variable {B E : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {Aplus Aminus : Matrix (Fin 2) (Fin 2) ℝ}

/-- Zero-order one-sided ESIM reorganization separating right (`+`) and left (`-`) traces from the
modulated jump condition `⟦𝐔(·, t)⟧ = ∂_t(𝐁(t) ⟪𝐔(·, t)⟫) + 𝐄(t) ⟪𝐔(·, t)⟫`. -/
theorem esim_zero_order_jump {U : ℝ → ℝ → Fin 2 → ℝ} {x₀ t : ℝ}
    (hPlus : DifferentiableAt ℝ (fun s ↦ B s *ᵥ rightLimit (fun x ↦ U x s) x₀) t)
    (hMinus : DifferentiableAt ℝ (fun s ↦ B s *ᵥ leftLimit (fun x ↦ U x s) x₀) t)
    (hJump : jumpAt (fun x ↦ U x t) x₀ =
      deriv (fun s ↦ B s *ᵥ meanAt (fun x ↦ U x s) x₀) t + E t *ᵥ meanAt (fun x ↦ U x t) x₀) :
    rightLimit (fun x ↦ U x t) x₀ - (1 / 2 : ℝ) • deriv (fun s ↦ B s *ᵥ
        rightLimit (fun x ↦ U x s) x₀) t - (1 / 2 : ℝ) • (E t *ᵥ rightLimit (fun x ↦ U x t) x₀) =
      leftLimit (fun x ↦ U x t) x₀ + (1 / 2 : ℝ) • deriv (fun s ↦ B s *ᵥ
        leftLimit (fun x ↦ U x s) x₀) t + (1 / 2 : ℝ) • (E t *ᵥ leftLimit (fun x ↦ U x t) x₀) := by
  have hmean : (fun s ↦ B s *ᵥ meanAt (fun x ↦ U x s) x₀) = fun s ↦ (1 / 2 : ℝ) •
      (B s *ᵥ rightLimit (fun x ↦ U x s) x₀ + B s *ᵥ leftLimit (fun x ↦ U x s) x₀) := by
    ext s i; rw [meanAt_def, Matrix.mulVec_smul, Matrix.mulVec_add]; norm_num
  have hd : HasDerivAt (fun s ↦ B s *ᵥ meanAt (fun x ↦ U x s) x₀) ((1 / 2 : ℝ) •
      (deriv (fun s ↦ B s *ᵥ rightLimit (fun x ↦ U x s) x₀) t +
        deriv (fun s ↦ B s *ᵥ leftLimit (fun x ↦ U x s) x₀) t)) t := by
    rw [hmean]; exact (hPlus.hasDerivAt.add hMinus.hasDerivAt).const_smul (1 / 2 : ℝ)
  rw [jumpAt_def, hd.deriv, meanAt_def, Matrix.mulVec_smul, Matrix.mulVec_add] at hJump
  ext i; have hi := congr_fun hJump i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢; linarith

/-- First-order ESIM spatial-derivative jump relation obtained by substituting the homogeneous bulk
evolution `∂_t 𝐔^± = -𝐀^± ∂_x 𝐔^±` into the one-sided jump equation. -/
theorem esim_first_order_jump {Uplus Uminus : ℝ → Fin 2 → ℝ} {dUplus dUminus : Fin 2 → ℝ} {t : ℝ}
    (hB : ∀ i j, DifferentiableAt ℝ (fun s ↦ B s i j) t)
    (hUplus : HasDerivAt Uplus (-(Aplus *ᵥ dUplus)) t)
    (hUminus : HasDerivAt Uminus (-(Aminus *ᵥ dUminus)) t)
    (hZero : Uplus t - (1 / 2 : ℝ) • deriv (fun s ↦ B s *ᵥ Uplus s) t -
        (1 / 2 : ℝ) • (E t *ᵥ Uplus t) = Uminus t +
        (1 / 2 : ℝ) • deriv (fun s ↦ B s *ᵥ Uminus s) t + (1 / 2 : ℝ) • (E t *ᵥ Uminus t)) :
    (1 - (1 / 2 : ℝ) • (matrixDeriv B t + E t)) *ᵥ Uplus t +
        (1 / 2 : ℝ) • ((B t * Aplus) *ᵥ dUplus) =
      (1 + (1 / 2 : ℝ) • (matrixDeriv B t + E t)) *ᵥ Uminus t -
        (1 / 2 : ℝ) • ((B t * Aminus) *ᵥ dUminus) := by
  rw [(hasDerivAt_matrixDeriv_mulVec hB hUplus).deriv,
    (hasDerivAt_matrixDeriv_mulVec hB hUminus).deriv, Matrix.mulVec_neg, Matrix.mulVec_neg,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at hZero
  ext i; have hi := congr_fun hZero i
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢; linarith
end EsimImplicit

private abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℝ
private noncomputable def esimSignedBlock (σ : ℝ) (B E : ℝ → Mat2) (A : Mat2) : ℕ → ℕ → ℝ → Mat2
  | 0, 0, t => 1 + (σ / 2) • (matrixDeriv B t + E t)
  | 0, 1, t => (-σ / 2) • (B t * A)
  | 0, _ + 2, _ => 0
  | m + 1, 0, t => matrixDeriv (esimSignedBlock σ B E A m 0) t
  | m + 1, j + 1, t =>
      matrixDeriv (esimSignedBlock σ B E A m (j + 1)) t - esimSignedBlock σ B E A m j t * A
private theorem esimSignedBlock_eq_zero_of_gt_succ (σ : ℝ) (B E : ℝ → Mat2) (A : Mat2) :
    ∀ {m j : ℕ}, m + 1 < j → ∀ t, esimSignedBlock σ B E A m j t = 0
  | 0, _ + 2, _, _ => by rfl
  | m + 1, j + 1, hlt, t => by
      have hfn : esimSignedBlock σ B E A m (j + 1) = fun _ ↦ 0 :=
        funext (esimSignedBlock_eq_zero_of_gt_succ σ B E A (by omega : m + 1 < j + 1))
      simp [esimSignedBlock, hfn,
        esimSignedBlock_eq_zero_of_gt_succ σ B E A (by omega : m + 1 < j) t]
private theorem esimSignedBlock_superdiag (σ : ℝ) (B E : ℝ → Mat2) (A : Mat2) : ∀ (m : ℕ) (t : ℝ),
    esimSignedBlock σ B E A m (m + 1) t = (σ * (-1 : ℝ) ^ (m + 1) / 2) • (B t * A ^ (m + 1))
  | 0, t => by simp only [esimSignedBlock, zero_add, pow_one]; congr 1; ring
  | m + 1, t => by
      rw [esimSignedBlock, funext (esimSignedBlock_eq_zero_of_gt_succ σ B E A (by omega)),
        matrixDeriv_const, zero_sub, esimSignedBlock_superdiag σ B E A m t, smul_mul_assoc,
        mul_assoc, ← pow_succ, ← neg_smul]; congr 1; rw [pow_succ _ (m + 1)]; ring

section EsimOperators
variable (B E : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (Aplus Aminus : Matrix (Fin 2) (Fin 2) ℝ)

/-- Right-hand (`+`) `2 × 2` block `(m, j)` of the ESIM jump operator at time `t`. -/
noncomputable def esimBlockPlus (m j : ℕ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  esimSignedBlock (-1) B E Aplus m j t
/-- Left-hand (`-`) `2 × 2` block `(m, j)` of the ESIM jump operator at time `t`. -/
noncomputable def esimBlockMinus (m j : ℕ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  esimSignedBlock 1 B E Aminus m j t
/-- Right-hand `(2(k+1)) × (2(k+1))` ESIM matrix `𝐂_k^+(t)` indexed by `Fin (k + 1) × Fin 2`. -/
noncomputable def esimOpPlus (k : ℕ) (t : ℝ) :
    Matrix (Fin (k + 1) × Fin 2) (Fin (k + 1) × Fin 2) ℝ :=
  Matrix.of fun p q ↦ esimBlockPlus B E Aplus p.1.1 q.1.1 t p.2 q.2
/-- Left-hand `(2(k+1)) × (2(k+1))` ESIM matrix `𝐂_k^-(t)` indexed by `Fin (k + 1) × Fin 2`. -/
noncomputable def esimOpMinus (k : ℕ) (t : ℝ) :
    Matrix (Fin (k + 1) × Fin 2) (Fin (k + 1) × Fin 2) ℝ :=
  Matrix.of fun p q ↦ esimBlockMinus B E Aminus p.1.1 q.1.1 t p.2 q.2
/-- Right-hand `2(k+1)` ESIM remainder vector `𝚪_{k+1}^+(t)` supported in block `k` with value
`-((-1)^(k+1) / 2) • (𝐁(t) (𝐀^+)^(k+1)) *ᵥ ∂_x^(k+1) 𝐔^+(t)`. -/
noncomputable def esimRemainderPlus (Uplus : ℕ → ℝ → Fin 2 → ℝ) (k : ℕ) (t : ℝ) :
    Fin (k + 1) × Fin 2 → ℝ := fun p ↦ if p.1.1 = k then
  (-((-1 : ℝ) ^ (k + 1) / 2) • ((B t * Aplus ^ (k + 1)) *ᵥ Uplus (k + 1) t)) p.2 else 0
/-- Left-hand `2(k+1)` ESIM remainder vector `𝚪_{k+1}^-(t)` supported in block `k` with value
`+((-1)^(k+1) / 2) • (𝐁(t) (𝐀^-)^(k+1)) *ᵥ ∂_x^(k+1) 𝐔^-(t)`. -/
noncomputable def esimRemainderMinus (Uminus : ℕ → ℝ → Fin 2 → ℝ) (k : ℕ) (t : ℝ) :
    Fin (k + 1) × Fin 2 → ℝ := fun p ↦ if p.1.1 = k then
  (((-1 : ℝ) ^ (k + 1) / 2) • ((B t * Aminus ^ (k + 1)) *ᵥ Uminus (k + 1) t)) p.2 else 0

/-- Every block `i < k` of `esimRemainderPlus` vanishes. -/
@[simp] theorem esimRemainderPlus_of_lt (Uplus : ℕ → ℝ → Fin 2 → ℝ) {k : ℕ} {i : Fin (k + 1)}
    (hi : i.1 < k) (a : Fin 2) (t : ℝ) : esimRemainderPlus B Aplus Uplus k t (i, a) = 0 := by
  simp [esimRemainderPlus, hi.ne]
/-- Block `k` of `esimRemainderPlus` carries the right `(k + 1)`-th spatial-derivative trace. -/
@[simp] theorem esimRemainderPlus_last (Uplus : ℕ → ℝ → Fin 2 → ℝ) (k : ℕ) (a : Fin 2) (t : ℝ) :
    esimRemainderPlus B Aplus Uplus k t (Fin.last k, a) =
      (-((-1 : ℝ) ^ (k + 1) / 2) • ((B t * Aplus ^ (k + 1)) *ᵥ Uplus (k + 1) t)) a := by
  simp [esimRemainderPlus]
/-- Every block `i < k` of `esimRemainderMinus` vanishes. -/
@[simp] theorem esimRemainderMinus_of_lt (Uminus : ℕ → ℝ → Fin 2 → ℝ) {k : ℕ} {i : Fin (k + 1)}
    (hi : i.1 < k) (a : Fin 2) (t : ℝ) : esimRemainderMinus B Aminus Uminus k t (i, a) = 0 := by
  simp [esimRemainderMinus, hi.ne]
/-- Block `k` of `esimRemainderMinus` carries the left `(k + 1)`-th spatial-derivative trace. -/
@[simp] theorem esimRemainderMinus_last (Uminus : ℕ → ℝ → Fin 2 → ℝ) (k : ℕ) (a : Fin 2) (t : ℝ) :
    esimRemainderMinus B Aminus Uminus k t (Fin.last k, a) =
      (((-1 : ℝ) ^ (k + 1) / 2) • ((B t * Aminus ^ (k + 1)) *ᵥ Uminus (k + 1) t)) a := by
  simp [esimRemainderMinus]
/-- Closed form of the `(0, 0)` diagonal block of `esimBlockPlus`. -/
@[simp] theorem esimBlockPlus_zero_zero (t : ℝ) :
    esimBlockPlus B E Aplus 0 0 t = 1 - (1 / 2 : ℝ) • (matrixDeriv B t + E t) := by
  ext i j; simp [esimBlockPlus, esimSignedBlock]; ring
/-- Closed form of the `(0, 1)` superdiagonal block of `esimBlockPlus`. -/
@[simp] theorem esimBlockPlus_zero_one (t : ℝ) :
    esimBlockPlus B E Aplus 0 1 t = (1 / 2 : ℝ) • (B t * Aplus) := by
  ext i j; simp [esimBlockPlus, esimSignedBlock]
/-- Vanishing of `esimBlockPlus` in row `0` for column index `j + 2`. -/
@[simp] theorem esimBlockPlus_zero_add_two (j : ℕ) (t : ℝ) :
    esimBlockPlus B E Aplus 0 (j + 2) t = 0 := by rfl
/-- Column-`0` time-derivative recursion for `esimBlockPlus`. -/
@[simp] theorem esimBlockPlus_succ_zero (m : ℕ) (t : ℝ) :
    esimBlockPlus B E Aplus (m + 1) 0 t = matrixDeriv (esimBlockPlus B E Aplus m 0) t := by rfl
/-- Interior block recursion for `esimBlockPlus` at `(m + 1, j + 1)`. -/
@[simp] theorem esimBlockPlus_succ_succ (m j : ℕ) (t : ℝ) :
    esimBlockPlus B E Aplus (m + 1) (j + 1) t =
      matrixDeriv (esimBlockPlus B E Aplus m (j + 1)) t -
        esimBlockPlus B E Aplus m j t * Aplus := by rfl
/-- Closed form of the `(0, 0)` diagonal block of `esimBlockMinus`. -/
@[simp] theorem esimBlockMinus_zero_zero (t : ℝ) :
    esimBlockMinus B E Aminus 0 0 t = 1 + (1 / 2 : ℝ) • (matrixDeriv B t + E t) := by
  ext i j; simp [esimBlockMinus, esimSignedBlock]
/-- Closed form of the `(0, 1)` superdiagonal block of `esimBlockMinus`. -/
@[simp] theorem esimBlockMinus_zero_one (t : ℝ) :
    esimBlockMinus B E Aminus 0 1 t = -((1 / 2 : ℝ) • (B t * Aminus)) := by
  ext i j; simp [esimBlockMinus, esimSignedBlock]; ring
/-- Vanishing of `esimBlockMinus` in row `0` for column index `j + 2`. -/
@[simp] theorem esimBlockMinus_zero_add_two (j : ℕ) (t : ℝ) :
    esimBlockMinus B E Aminus 0 (j + 2) t = 0 := by rfl
/-- Column-`0` time-derivative recursion for `esimBlockMinus`. -/
@[simp] theorem esimBlockMinus_succ_zero (m : ℕ) (t : ℝ) :
    esimBlockMinus B E Aminus (m + 1) 0 t = matrixDeriv (esimBlockMinus B E Aminus m 0) t := by rfl
/-- Interior block recursion for `esimBlockMinus` at `(m + 1, j + 1)`. -/
@[simp] theorem esimBlockMinus_succ_succ (m j : ℕ) (t : ℝ) :
    esimBlockMinus B E Aminus (m + 1) (j + 1) t =
      matrixDeriv (esimBlockMinus B E Aminus m (j + 1)) t -
        esimBlockMinus B E Aminus m j t * Aminus := by rfl
/-- Entry evaluation of `esimOpPlus` in terms of `esimBlockPlus`. -/
@[simp] theorem esimOpPlus_apply (k : ℕ) (t : ℝ) (p q : Fin (k + 1) × Fin 2) :
    esimOpPlus B E Aplus k t p q = esimBlockPlus B E Aplus p.1.1 q.1.1 t p.2 q.2 := by rfl
/-- Entry evaluation of `esimOpMinus` in terms of `esimBlockMinus`. -/
@[simp] theorem esimOpMinus_apply (k : ℕ) (t : ℝ) (p q : Fin (k + 1) × Fin 2) :
    esimOpMinus B E Aminus k t p q = esimBlockMinus B E Aminus p.1.1 q.1.1 t p.2 q.2 := by rfl
/-- Every `(m, j)` block of `𝐂_k^+(t)` above the first superdiagonal (`m + 1 < j`) vanishes. -/
theorem esimBlockPlus_eq_zero_of_gt_succ {m j : ℕ} (hlt : m + 1 < j) (t : ℝ) :
    esimBlockPlus B E Aplus m j t = 0 := esimSignedBlock_eq_zero_of_gt_succ (-1) B E Aplus hlt t
/-- Every `(m, j)` block of `𝐂_k^-(t)` above the first superdiagonal (`m + 1 < j`) vanishes. -/
theorem esimBlockMinus_eq_zero_of_gt_succ {m j : ℕ} (hlt : m + 1 < j) (t : ℝ) :
    esimBlockMinus B E Aminus m j t = 0 := esimSignedBlock_eq_zero_of_gt_succ 1 B E Aminus hlt t
/-- Closed form of the first superdiagonal `(m, m + 1)` block of `𝐂_k^+(t)`. -/
theorem esimBlockPlus_superdiag (m : ℕ) (t : ℝ) : esimBlockPlus B E Aplus m (m + 1) t =
    (-((-1 : ℝ) ^ (m + 1) / 2)) • (B t * Aplus ^ (m + 1)) := by
  simpa [esimBlockPlus, neg_div] using esimSignedBlock_superdiag (-1) B E Aplus m t
/-- Closed form of the first superdiagonal `(m, m + 1)` block of `𝐂_k^-(t)`. -/
theorem esimBlockMinus_superdiag (m : ℕ) (t : ℝ) : esimBlockMinus B E Aminus m (m + 1) t =
    ((-1 : ℝ) ^ (m + 1) / 2) • (B t * Aminus ^ (m + 1)) := by
  simpa [esimBlockMinus] using esimSignedBlock_superdiag 1 B E Aminus m t
/-- ESIM transfer matrix `𝐃_k(t) = (𝐂_k^+(t))⁻¹ * 𝐂_k^-(t)` mapping left spatial-derivative jets
to right spatial-derivative jets when `(k + 1)`-th order remainder terms are neglected. -/
noncomputable def esimTransferOp (k : ℕ) (t : ℝ) :
    Matrix (Fin (k + 1) × Fin 2) (Fin (k + 1) × Fin 2) ℝ :=
  (esimOpPlus B E Aplus k t)⁻¹ * esimOpMinus B E Aminus k t
/-- Explicit matrix formula for `esimTransferOp`. -/
theorem esimTransferOp_def (k : ℕ) (t : ℝ) :
    esimTransferOp B E Aplus Aminus k t =
      (esimOpPlus B E Aplus k t)⁻¹ * esimOpMinus B E Aminus k t := by rfl
end EsimOperators

/-- Stacked `2(k+1)` spatial-derivative trace vector `𝐔_k^±(t) = (𝐔^±, ∂_x 𝐔^±, …, ∂_x^k 𝐔^±)ᵀ`. -/
def esimJetVec (U : ℕ → ℝ → Fin 2 → ℝ) (k : ℕ) (t : ℝ) : Fin (k + 1) × Fin 2 → ℝ :=
  fun p ↦ U p.1.1 t p.2
/-- Component evaluation of `esimJetVec`. -/
@[simp] theorem esimJetVec_apply (U : ℕ → ℝ → Fin 2 → ℝ) (k : ℕ) (t : ℝ)
    (p : Fin (k + 1) × Fin 2) : esimJetVec U k t p = U p.1.1 t p.2 := by rfl

private theorem contDiff_deriv_of_le {p q : ℕ} {f : ℝ → ℝ} (h : ContDiff ℝ (q : ℕ) f)
    (hpq : p + 1 ≤ q) : ContDiff ℝ (p : ℕ) (deriv f) :=
  (contDiff_succ_iff_deriv.mp (h.of_le (show ((p : ℕ∞ω) + 1) ≤ (q : ℕ) by norm_cast))).2.2
private theorem contDiff_esimSignedBlock (σ : ℝ) {B E : ℝ → Mat2} (A : Mat2) {k : ℕ}
    (hB : ∀ a b, ContDiff ℝ (k + 1 : ℕ) (fun s ↦ B s a b))
    (hE : ∀ a b, ContDiff ℝ (k : ℕ) (fun s ↦ E s a b)) : ∀ {m : ℕ}, m ≤ k →
      ∀ (j : ℕ) (a b : Fin 2), ContDiff ℝ (k - m : ℕ) (fun s ↦ esimSignedBlock σ B E A m j s a b)
  | 0, _, 0, a, b => by
      simp only [Nat.sub_zero, esimSignedBlock, Matrix.add_apply, Matrix.smul_apply,
        matrixDeriv_apply, smul_eq_mul]
      exact contDiff_const.add (contDiff_const.mul
        ((contDiff_deriv_of_le (hB a b) le_rfl).add (hE a b)))
  | 0, _, 1, a, b => by
      simp only [Nat.sub_zero, esimSignedBlock, Matrix.smul_apply, Matrix.mul_apply,
        Fin.sum_univ_two, smul_eq_mul]
      have hB' (c : Fin 2) : ContDiff ℝ (k : ℕ) (fun s ↦ B s a c) :=
        (hB a c).of_le (by norm_cast; omega)
      exact contDiff_const.mul (((hB' 0).mul contDiff_const).add ((hB' 1).mul contDiff_const))
  | 0, _, _ + 2, _, _ => by simp [esimSignedBlock, contDiff_const]
  | m + 1, hm, 0, a, b =>
      contDiff_deriv_of_le (contDiff_esimSignedBlock σ A hB hE (by omega) 0 a b) (by omega)
  | m + 1, hm, j + 1, a, b => by
      have hp0 (c : Fin 2) : ContDiff ℝ (k - (m + 1) : ℕ)
          (fun s ↦ esimSignedBlock σ B E A m j s a c) :=
        (contDiff_esimSignedBlock σ A hB hE (by omega) j a c).of_le (by norm_cast; omega)
      simp only [esimSignedBlock, Matrix.sub_apply, matrixDeriv_apply, Matrix.mul_apply,
        Fin.sum_univ_two]
      exact (contDiff_deriv_of_le (contDiff_esimSignedBlock σ A hB hE (by omega) (j + 1) a b)
        (by omega)).sub (((hp0 0).mul contDiff_const).add ((hp0 1).mul contDiff_const))
private noncomputable def esimRowEval (σ : ℝ) (B E : ℝ → Mat2) (A : Mat2)
    (U : ℕ → ℝ → Fin 2 → ℝ) (m : ℕ) (t : ℝ) : Fin 2 → ℝ :=
  ∑ j ∈ Finset.range (m + 2), esimSignedBlock σ B E A m j t *ᵥ U j t
private theorem hasDerivAt_esimRowEval (σ : ℝ) {B E : ℝ → Mat2} {A : Mat2}
    {U : ℕ → ℝ → Fin 2 → ℝ} {k m : ℕ} {t : ℝ} (hm : m < k)
    (hB : ∀ a b, ContDiff ℝ (k + 1 : ℕ) (fun s ↦ B s a b))
    (hE : ∀ a b, ContDiff ℝ (k : ℕ) (fun s ↦ E s a b))
    (hU : ∀ j ≤ m + 1, HasDerivAt (U j) (-(A *ᵥ U (j + 1) t)) t) :
    HasDerivAt (esimRowEval σ B E A U m) (esimRowEval σ B E A U (m + 1) t) t := by
  have hdiff (j : ℕ) (a b : Fin 2) :
      DifferentiableAt ℝ (fun s ↦ esimSignedBlock σ B E A m j s a b) t :=
    (contDiff_succ_iff_deriv.mp ((contDiff_esimSignedBlock σ A hB hE (by omega) j a b).of_le
      (show ((0 : ℕ∞ω) + 1) ≤ (k - m : ℕ) by norm_cast; omega))).1 t
  have hsum0 := HasDerivAt.sum fun j (hj : j ∈ Finset.range (m + 2)) ↦
    hasDerivAt_matrixDeriv_mulVec (hdiff j) (hU j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
  rw [show (∑ j ∈ Finset.range (m + 2), fun s ↦ esimSignedBlock σ B E A m j s *ᵥ U j s) =
    esimRowEval σ B E A U m by ext s a; simp [esimRowEval]] at hsum0
  convert hsum0 using 1; unfold esimRowEval
  have hzero : matrixDeriv (esimSignedBlock σ B E A m (m + 2)) t = 0 := by
    rw [funext (esimSignedBlock_eq_zero_of_gt_succ σ B E A (by omega)), matrixDeriv_const]
  have hshift := Finset.sum_range_succ'
    (fun j ↦ matrixDeriv (esimSignedBlock σ B E A m j) t *ᵥ U j t) (m + 2)
  rw [Finset.sum_range_succ _ (m + 2), hzero, Matrix.zero_mulVec, add_zero] at hshift
  rw [Finset.sum_range_succ' _ (m + 2)]
  simp only [esimSignedBlock, Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_neg]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib, hshift]; abel
private theorem esimSignedOp_eval (σ : ℝ) (B E : ℝ → Mat2) (A : Mat2)
    (U : ℕ → ℝ → Fin 2 → ℝ) (k : ℕ) (t : ℝ) (i : Fin (k + 1)) (a : Fin 2) :
    ((Matrix.of fun p q : Fin (k + 1) × Fin 2 ↦ esimSignedBlock σ B E A p.1.1 q.1.1 t p.2 q.2) *ᵥ
        esimJetVec U k t + fun p : Fin (k + 1) × Fin 2 ↦ if p.1.1 = k then
        ((σ * (-1 : ℝ) ^ (k + 1) / 2) • ((B t * A ^ (k + 1)) *ᵥ U (k + 1) t)) p.2 else 0) (i, a) =
      esimRowEval σ B E A U i.1 t a := by
  have hmul : ((Matrix.of fun p q : Fin (k + 1) × Fin 2 ↦
        esimSignedBlock σ B E A p.1.1 q.1.1 t p.2 q.2) *ᵥ esimJetVec U k t) (i, a) =
      ∑ j ∈ Finset.range (k + 1), (esimSignedBlock σ B E A i.1 j t *ᵥ U j t) a := by
    simp only [esimJetVec, Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range]
  have hrem : (if i.1 = k then
        ((σ * (-1 : ℝ) ^ (k + 1) / 2) • ((B t * A ^ (k + 1)) *ᵥ U (k + 1) t)) a else 0) =
      (esimSignedBlock σ B E A i.1 (k + 1) t *ᵥ U (k + 1) t) a := by
    by_cases hik : i.1 = k
    · simp only [hik, ↓reduceIte, esimSignedBlock_superdiag, Matrix.smul_mulVec]
    · simp [hik, esimSignedBlock_eq_zero_of_gt_succ σ B E A (by omega : i.1 + 1 < k + 1) t]
  rw [Pi.add_apply, hmul, hrem, ← Finset.sum_range_succ, esimRowEval, Finset.sum_apply]
  exact (Finset.sum_subset (Finset.range_mono (by omega : i.1 + 2 ≤ k + 2)) fun j _ hj ↦ by
    simp [esimSignedBlock_eq_zero_of_gt_succ σ B E A
      (by simp only [Finset.mem_range, not_lt] at hj; omega : i.1 + 1 < j) t]).symm

section EsimHierarchy
variable {B E : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {Aplus Aminus : Matrix (Fin 2) (Fin 2) ℝ}

/-- Higher-order ESIM matrix identity `𝐂_k^+(t) 𝐔_k^+(t) + 𝚪_{k+1}^+(t) =
𝐂_k^-(t) 𝐔_k^-(t) + 𝚪_{k+1}^-(t)` for arbitrary derivation order `k : ℕ` on an open time set `Tset`,
derived inductively from the zero-order jump identity and `∂_t (∂_x^j 𝐔^±) = -𝐀^± ∂_x^(j+1) 𝐔^±`. -/
theorem esim_higher_order_jump {Uplus Uminus : ℕ → ℝ → Fin 2 → ℝ} {Tset : Set ℝ}
    (hT : IsOpen Tset) (k : ℕ) (hB : ∀ a b, ContDiff ℝ (k + 1 : ℕ) (fun s ↦ B s a b))
    (hE : ∀ a b, ContDiff ℝ (k : ℕ) (fun s ↦ E s a b))
    (hPDEPlus : ∀ j ≤ k, ∀ s ∈ Tset, HasDerivAt (Uplus j) (-(Aplus *ᵥ Uplus (j + 1) s)) s)
    (hPDEMinus : ∀ j ≤ k, ∀ s ∈ Tset, HasDerivAt (Uminus j) (-(Aminus *ᵥ Uminus (j + 1) s)) s)
    (hZero : ∀ s ∈ Tset, Uplus 0 s - (1 / 2 : ℝ) • deriv (fun τ ↦ B τ *ᵥ Uplus 0 τ) s -
        (1 / 2 : ℝ) • (E s *ᵥ Uplus 0 s) = Uminus 0 s +
        (1 / 2 : ℝ) • deriv (fun τ ↦ B τ *ᵥ Uminus 0 τ) s + (1 / 2 : ℝ) • (E s *ᵥ Uminus 0 s)) :
    ∀ t ∈ Tset, esimOpPlus B E Aplus k t *ᵥ esimJetVec Uplus k t +
        esimRemainderPlus B Aplus Uplus k t =
      esimOpMinus B E Aminus k t *ᵥ esimJetVec Uminus k t +
        esimRemainderMinus B Aminus Uminus k t := by
  have hRow : ∀ m ≤ k, ∀ s ∈ Tset,
      esimRowEval (-1) B E Aplus Uplus m s = esimRowEval 1 B E Aminus Uminus m s := by
    intro m; induction m with
    | zero =>
        intro _ s hs
        have hBd (a b : Fin 2) : DifferentiableAt ℝ (fun τ ↦ B τ a b) s :=
          (contDiff_succ_iff_deriv.mp
            ((hB a b).of_le (show ((0 : ℕ∞ω) + 1) ≤ (k + 1 : ℕ) by norm_cast; omega))).1 s
        have hf := esim_first_order_jump hBd (hPDEPlus 0 (Nat.zero_le k) s hs)
          (hPDEMinus 0 (Nat.zero_le k) s hs) (hZero s hs)
        unfold esimRowEval; rw [Finset.sum_range_succ, Finset.sum_range_one,
          Finset.sum_range_succ, Finset.sum_range_one]; ext a; have ha := congr_fun hf a
        simp only [esimSignedBlock, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
          Matrix.smul_mulVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at ha ⊢
        linarith
    | succ m ih =>
        intro hm s hs
        have hev : esimRowEval (-1) B E Aplus Uplus m =ᶠ[𝓝 s]
            esimRowEval 1 B E Aminus Uminus m := by
          filter_upwards [hT.mem_nhds hs] with τ hτ; exact ih (by omega) τ hτ
        rw [← (hasDerivAt_esimRowEval (-1) (by omega) hB hE
              (fun j hj ↦ hPDEPlus j (by omega) s hs)).deriv, hev.deriv_eq,
            (hasDerivAt_esimRowEval 1 (by omega) hB hE
              (fun j hj ↦ hPDEMinus j (by omega) s hs)).deriv]
  intro t ht; ext ⟨i, a⟩
  have hp := esimSignedOp_eval (-1) B E Aplus Uplus k t i a
  have hm := esimSignedOp_eval 1 B E Aminus Uminus k t i a
  simp only [neg_one_mul, neg_div, one_mul] at hp hm
  rw [← hRow i.1 (Nat.lt_succ_iff.mp i.2) t ht] at hm
  simpa [esimOpPlus, esimOpMinus, esimBlockPlus, esimBlockMinus,
    esimRemainderPlus, esimRemainderMinus] using hp.trans hm.symm

/-- Neglecting the `(k + 1)`-th order remainder vectors (`𝚪_{k+1}^±(t) = 0`) and inverting
`𝐂_k^+(t)` yields the transfer relation `𝐔_k^+(t) = 𝐃_k(t) 𝐔_k^-(t)`. -/
theorem esim_truncated_transfer {Uplus Uminus : ℕ → ℝ → Fin 2 → ℝ} {k : ℕ} {t : ℝ}
    (hInv : IsUnit (esimOpPlus B E Aplus k t))
    (hRemPlus : esimRemainderPlus B Aplus Uplus k t = 0)
    (hRemMinus : esimRemainderMinus B Aminus Uminus k t = 0)
    (hEsim : esimOpPlus B E Aplus k t *ᵥ esimJetVec Uplus k t +
        esimRemainderPlus B Aplus Uplus k t =
      esimOpMinus B E Aminus k t *ᵥ esimJetVec Uminus k t +
        esimRemainderMinus B Aminus Uminus k t) :
    esimJetVec Uplus k t = esimTransferOp B E Aplus Aminus k t *ᵥ esimJetVec Uminus k t := by
  rw [hRemPlus, hRemMinus, add_zero, add_zero] at hEsim; rw [Matrix.isUnit_iff_isUnit_det] at hInv
  rw [esimTransferOp, ← Matrix.mulVec_mulVec, ← hEsim, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hInv, Matrix.one_mulVec]
end EsimHierarchy

private theorem esimSignedBlock_zero (σ : ℝ) (A : Mat2) :
    ∀ (m j : ℕ) (t : ℝ), esimSignedBlock σ 0 0 A m j t = if j = m then (-A) ^ m else 0
  | 0, 0, _ | 0, 1, _ | 0, _ + 2, _ => by simp [esimSignedBlock]
  | m + 1, 0, _ => by simp [esimSignedBlock, funext (esimSignedBlock_zero σ A m 0)]
  | m + 1, j + 1, t => by
      rw [esimSignedBlock, funext (esimSignedBlock_zero σ A m (j + 1)), matrixDeriv_const,
        zero_sub, esimSignedBlock_zero σ A m j t]
      by_cases hjm : j = m
      · subst hjm; simp [pow_succ, mul_neg]
      · simp [hjm]
/-- In the vanishing-interface homogeneous limit (`𝐁 = 0`, `𝐄 = 0`, `𝐀^+ = 𝐀^- = 𝐀`), the right
and left ESIM matrices coincide (`𝐂_k^+(t) = 𝐂_k^-(t)`). -/
theorem esimOpPlus_zero_eq_esimOpMinus_zero (A : Matrix (Fin 2) (Fin 2) ℝ) (k : ℕ) (t : ℝ) :
    esimOpPlus 0 0 A k t = esimOpMinus 0 0 A k t := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [esimOpPlus, esimOpMinus, esimBlockPlus, esimBlockMinus, esimSignedBlock_zero]
private theorem esimOpPlus_zero_mul_eq_one {A B : Mat2} (hAB : A * B = 1) (hBA : B * A = 1)
    (k : ℕ) (t : ℝ) : esimOpPlus 0 0 A k t * esimOpPlus 0 0 B k t = 1 := by
  have hcomm : Commute (-A) (-B) := by simp [Commute, SemiconjBy, hAB, hBA]
  have hneg : (-A) * (-B) = 1 := by simp [hAB]
  ext ⟨i, a⟩ ⟨j, b⟩; simp only [Matrix.mul_apply, esimOpPlus, esimBlockPlus, Matrix.of_apply,
    esimSignedBlock_zero, Fintype.sum_prod_type]
  by_cases hij : i = j
  · subst hij; rw [Finset.sum_eq_single i]
    · have hm : (((-A) ^ i.1) * ((-B) ^ i.1)) a b = (1 : Mat2) a b := by
        rw [← hcomm.mul_pow, hneg, one_pow]
      simpa [Matrix.mul_apply, Matrix.one_apply, Prod.mk.injEq] using hm
    · intro r _ hri; simp [Fin.val_inj, hri]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · rw [Finset.sum_eq_zero]
    · simp [hij]
    · intro r _; by_cases hri : r = i <;> simp [Fin.val_inj, hri, Ne.symm hij]
/-- In the vanishing-interface limit (`𝐁 = 0`, `𝐄 = 0`) with invertible bulk matrix `𝐀`, the ESIM
operator `𝐂_k^+(t)` is invertible for every order `k : ℕ` and time `t : ℝ`. -/
theorem isUnit_esimOpPlus_zero {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : IsUnit A) (k : ℕ) (t : ℝ) :
    IsUnit (esimOpPlus 0 0 A k t) := by
  rcases hA with ⟨u, rfl⟩; exact isUnit_iff_exists.mpr ⟨esimOpPlus 0 0 (↑u⁻¹) k t,
    esimOpPlus_zero_mul_eq_one u.mul_inv u.inv_mul k t,
    esimOpPlus_zero_mul_eq_one u.inv_mul u.mul_inv k t⟩
/-- In the vanishing-interface homogeneous limit (`𝐁 = 0`, `𝐄 = 0`, `𝐀^+ = 𝐀^- = 𝐀` invertible),
the ESIM transfer operator reduces to the identity matrix `𝐃_k(t) = 1`. -/
theorem esimTransferOp_zero {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : IsUnit A) (k : ℕ) (t : ℝ) :
    esimTransferOp 0 0 A A k t = 1 := by
  have hu := isUnit_esimOpPlus_zero hA k t; rw [Matrix.isUnit_iff_isUnit_det] at hu
  rw [esimTransferOp, ← esimOpPlus_zero_eq_esimOpMinus_zero]; exact Matrix.nonsing_inv_mul _ hu
/-- For a perfectly bonded interface (`𝒞 = ℳ = 𝒬_C = 𝒬_M = 0`) in any `ElasticMedium`, the ESIM
transfer operator at `x` equals the identity matrix for all orders `k` and times `t`. -/
theorem esimTransferOp_perfectBonding (M : ElasticMedium) (x : ℝ) (k : ℕ) (t : ℝ) :
    esimTransferOp (interfaceCapMatrix perfectBondingModulation)
      (interfaceDissipMatrix perfectBondingModulation)
      (bulkFluxMatrix M x) (bulkFluxMatrix M x) k t = 1 := by
  rw [interfaceCapMatrix_perfectBonding, interfaceDissipMatrix_perfectBonding]
  exact esimTransferOp_zero (isUnit_bulkFluxMatrix M x) k t

/-! ### Optimal ESIM derivation order -/

/-- Optimal ESIM spatial-derivation order `k` for an `r`-th order bulk scheme with stencil width
`s`: the smallest odd natural number satisfying `k ≥ r` and `k ≥ 2 * s - 1`. -/
def optimalEsimOrder (r s : ℕ) : ℕ := 2 * (max r (2 * s - 1) / 2) + 1
/-- `optimalEsimOrder r s` is always odd. -/
theorem odd_optimalEsimOrder (r s : ℕ) : Odd (optimalEsimOrder r s) := by
  exact ⟨max r (2 * s - 1) / 2, rfl⟩
/-- `optimalEsimOrder r s` preserves the `r`-th order truncation accuracy (`r ≤ k`). -/
theorem le_optimalEsimOrder_left (r s : ℕ) : r ≤ optimalEsimOrder r s := by
  unfold optimalEsimOrder; omega
/-- `optimalEsimOrder r s` satisfies the stencil consistency lower bound `2 * s - 1 ≤ k`. -/
theorem le_optimalEsimOrder_right (r s : ℕ) : 2 * s - 1 ≤ optimalEsimOrder r s := by
  unfold optimalEsimOrder; omega
/-- Minimality of `optimalEsimOrder r s` among all odd natural numbers `k ≥ max r (2 * s - 1)`. -/
theorem optimalEsimOrder_le {r s k : ℕ} (hk : Odd k) (hr : r ≤ k) (hs : 2 * s - 1 ≤ k) :
    optimalEsimOrder r s ≤ k := by rcases hk with ⟨q, rfl⟩; unfold optimalEsimOrder; omega
/-- For the fourth-order ADER-4 scheme (`r = 4`) with two-point one-sided stencil (`s = 2`), the
optimal ESIM derivation order is `k = 5`. -/
@[simp] theorem optimalEsimOrder_ader4 : optimalEsimOrder 4 2 = 5 := by decide

/-! ### Compactly supported `C^6` truncated-sinusoid forcing pulse -/

/-- Four-harmonic truncated-sinusoid pulse supported on `(0, 1 / fc)` with central frequency `fc`
and angular frequency `ωc = 2 π fc`. -/
noncomputable def truncatedSinusoidPulse (fc ξ : ℝ) : ℝ :=
  if 0 < ξ ∧ ξ < 1 / fc then
    let ωc := 2 * Real.pi * fc
    Real.sin (ωc * ξ) - (21 / 32 : ℝ) * Real.sin (2 * ωc * ξ) +
      (63 / 768 : ℝ) * Real.sin (4 * ωc * ξ) - (1 / 512 : ℝ) * Real.sin (8 * ωc * ξ)
  else 0
/-- The truncated-sinusoid pulse vanishes identically for `ξ ≤ 0`. -/
theorem truncatedSinusoidPulse_eq_zero_of_le_zero {fc ξ : ℝ} (hξ : ξ ≤ 0) :
    truncatedSinusoidPulse fc ξ = 0 := by
  rw [truncatedSinusoidPulse, ite_eq_right_iff]; exact fun ⟨hp, _⟩ ↦ absurd hp (not_lt_of_ge hξ)
/-- The truncated-sinusoid pulse vanishes identically for `1 / fc ≤ ξ`. -/
theorem truncatedSinusoidPulse_eq_zero_of_inv_le {fc ξ : ℝ} (hξ : 1 / fc ≤ ξ) :
    truncatedSinusoidPulse fc ξ = 0 := by
  rw [truncatedSinusoidPulse, ite_eq_right_iff]; exact fun ⟨_, hl⟩ ↦ absurd hl (not_lt_of_ge hξ)
/-- Uniform amplitude bound `|S(ξ)| ≤ 2` for all central frequencies `fc` and arguments `ξ`. -/
theorem truncatedSinusoidPulse_bounded (fc ξ : ℝ) : |truncatedSinusoidPulse fc ξ| ≤ 2 := by
  rw [truncatedSinusoidPulse]; split_ifs with h
  · dsimp only; set ωc := 2 * Real.pi * fc
    have h1 := abs_le.mp (Real.abs_sin_le_one (ωc * ξ))
    have h2 := abs_le.mp (Real.abs_sin_le_one (2 * ωc * ξ))
    have h3 := abs_le.mp (Real.abs_sin_le_one (4 * ωc * ξ))
    have h4 := abs_le.mp (Real.abs_sin_le_one (8 * ωc * ξ))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · simp

/-- At a quarter of the central period (`ξ = 1 / (4 fc)` for `fc > 0`), the truncated-sinusoid
pulse evaluates to `1`. -/
theorem truncatedSinusoidPulse_quarter_inv {fc : ℝ} (hfc : 0 < fc) :
    truncatedSinusoidPulse fc (1 / (4 * fc)) = 1 := by
  have hlt : 1 / (4 * fc) < 1 / fc := by
    have h1 : 1 / (4 * fc) = (1 / 4 : ℝ) * (1 / fc) := by ring
    linarith [div_pos one_pos hfc]
  rw [truncatedSinusoidPulse, ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨by positivity, hlt⟩ hnot]
  dsimp only
  rw [show 2 * Real.pi * fc * (1 / (4 * fc)) = Real.pi / 2 by field_simp [hfc.ne']; ring,
      show 2 * (2 * Real.pi * fc) * (1 / (4 * fc)) = Real.pi by field_simp [hfc.ne']; norm_num,
      show 4 * (2 * Real.pi * fc) * (1 / (4 * fc)) = 2 * Real.pi by field_simp [hfc.ne'],
      show 8 * (2 * Real.pi * fc) * (1 / (4 * fc)) = (4 : ℕ) * Real.pi by
        push_cast; field_simp [hfc.ne']; ring,
      Real.sin_pi_div_two, Real.sin_pi, Real.sin_two_pi, Real.sin_nat_mul_pi]; norm_num
/-- Non-triviality of `truncatedSinusoidPulse fc` for every positive central frequency `fc > 0`. -/
theorem truncatedSinusoidPulse_ne_zero {fc : ℝ} (hfc : 0 < fc) :
    truncatedSinusoidPulse fc (1 / (4 * fc)) ≠ 0 := by
  rw [truncatedSinusoidPulse_quarter_inv hfc]; exact one_ne_zero

private theorem hasDerivAt_if_le_real {a : ℝ} {f₁ f₂ f₁' f₂' : ℝ → ℝ}
    (hf₁ : ∀ x, HasDerivAt f₁ (f₁' x) x) (hf₂ : ∀ x, HasDerivAt f₂ (f₂' x) x)
    (heq : f₁ a = f₂ a) (heq' : f₁' a = f₂' a) (x : ℝ) :
    HasDerivAt (fun ξ ↦ if ξ ≤ a then f₁ ξ else f₂ ξ) (if x ≤ a then f₁' x else f₂' x) x := by
  rcases lt_trichotomy x a with hxa | hxa | hxa
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (le_of_lt hxa) h]
    refine (hf₁ x).congr_of_eventuallyEq ?_; filter_upwards [Iio_mem_nhds hxa] with y hy
    exact ite_eq_left_iff.mpr fun h ↦ absurd (le_of_lt hy) h
  · subst x; simp only [le_refl, ↓reduceIte]; rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := a)]
    refine HasDerivWithinAt.union ((hf₁ a).hasDerivWithinAt.congr
      (fun y hy ↦ ite_eq_left_iff.mpr fun h ↦ absurd hy h) (by simp))
      ((heq' ▸ (hf₂ a).hasDerivWithinAt).congr (fun y hy ↦ ?_) (by simp [heq]))
    rcases eq_or_lt_of_le hy with rfl | hlt
    · simp [heq]
    · exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hlt)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hxa)]
    refine (hf₂ x).congr_of_eventuallyEq ?_; filter_upwards [Ioi_mem_nhds hxa] with y hy
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hy)
private noncomputable def windowCutoff (T : ℝ) (g : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  if 0 < ξ ∧ ξ < T then g ξ else 0
private theorem windowCutoff_eq_nested_if {T : ℝ} {g : ℝ → ℝ} (hgT : g T = 0) :
    windowCutoff T g = fun ξ ↦ if ξ ≤ 0 then 0 else if ξ ≤ T then g ξ else 0 := by
  ext ξ; unfold windowCutoff; by_cases h0 : ξ ≤ 0
  · simp [h0]
  · rcases lt_trichotomy ξ T with hlt | rfl | hgt
    · simp [h0, lt_of_not_ge h0, hlt, le_of_lt hlt]
    · simp [h0, hgT]
    · simp [h0, not_lt_of_ge (le_of_lt hgt), not_le_of_gt hgt]
private theorem contDiff_succ_windowCutoff {n : ℕ} {T : ℝ} (hT : 0 < T) {g g' : ℝ → ℝ}
    (hg : ∀ x, HasDerivAt g (g' x) x) (hg0 : g 0 = 0) (hgT : g T = 0)
    (hg'0 : g' 0 = 0) (hg'T : g' T = 0) (hcont : ContDiff ℝ (n : ℕ) (windowCutoff T g')) :
    ContDiff ℝ (n + 1 : ℕ) (windowCutoff T g) := by
  have hd (x : ℝ) : HasDerivAt (windowCutoff T g) (windowCutoff T g' x) x := by
    rw [windowCutoff_eq_nested_if hgT, windowCutoff_eq_nested_if hg'T]
    exact hasDerivAt_if_le_real (fun y ↦ hasDerivAt_const y (0 : ℝ))
      (hasDerivAt_if_le_real hg (fun y ↦ hasDerivAt_const y (0 : ℝ)) hgT hg'T)
      (by simp [le_of_lt hT, hg0]) (by simp [le_of_lt hT, hg'0]) x
  have hc : ContDiff ℝ (((n : ℕ) : ℕ∞ω) + 1) (windowCutoff T g) := contDiff_succ_iff_deriv.mpr
    ⟨fun x ↦ (hd x).differentiableAt, by simp, (funext fun x ↦ (hd x).deriv).symm ▸ hcont⟩
  simpa [Nat.cast_add, Nat.cast_one] using hc
private noncomputable def pulseCoeffs : Fin 4 → ℝ := ![1, -21 / 32, 63 / 768, -1 / 512]
private noncomputable def pulseDeriv (fc : ℝ) (k : ℕ) (ξ : ℝ) : ℝ :=
  ∑ m : Fin 4, pulseCoeffs m * ((2 ^ m.1 : ℝ) * (2 * Real.pi * fc)) ^ k *
    Real.sin ((2 ^ m.1 : ℝ) * (2 * Real.pi * fc) * ξ + k * (Real.pi / 2))
private theorem hasDerivAt_pulseDeriv (fc : ℝ) (k : ℕ) (x : ℝ) :
    HasDerivAt (pulseDeriv fc k) (pulseDeriv fc (k + 1) x) x := by
  set ωc := 2 * Real.pi * fc
  have hterm (m : Fin 4) : HasDerivAt
      (fun ξ ↦ pulseCoeffs m * ((2 ^ m.1 : ℝ) * ωc) ^ k *
        Real.sin ((2 ^ m.1 : ℝ) * ωc * ξ + k * (Real.pi / 2)))
      (pulseCoeffs m * ((2 ^ m.1 : ℝ) * ωc) ^ (k + 1) *
        Real.sin ((2 ^ m.1 : ℝ) * ωc * x + (k + 1 : ℕ) * (Real.pi / 2))) x := by
    have hlin : HasDerivAt (fun ξ : ℝ ↦ (2 ^ m.1 : ℝ) * ωc * ξ + k * (Real.pi / 2))
        ((2 ^ m.1 : ℝ) * ωc) x := by
      simpa [mul_assoc] using
        ((hasDerivAt_id x).const_mul ((2 ^ m.1 : ℝ) * ωc)).add_const ((k : ℝ) * (Real.pi / 2))
    convert hlin.sin.const_mul (pulseCoeffs m * ((2 ^ m.1 : ℝ) * ωc) ^ k) using 1
    rw [← Real.sin_add_pi_div_two, pow_succ, show (2 ^ m.1 : ℝ) * ωc * x +
      (k : ℝ) * (Real.pi / 2) + Real.pi / 2 =
      (2 ^ m.1 : ℝ) * ωc * x + ((k + 1 : ℕ) : ℝ) * (Real.pi / 2) by push_cast; ring]; ring
  convert HasDerivAt.sum (u := Finset.univ) (fun m _ ↦ hterm m) using 1
  · ext ξ; simp [pulseDeriv, ωc]
  · simp [pulseDeriv, ωc]
private theorem pulseDeriv_inv {fc : ℝ} (hfc : 0 < fc) (k : ℕ) :
    pulseDeriv fc k (1 / fc) = pulseDeriv fc k 0 := by
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [show (2 ^ m.1 : ℝ) * (2 * Real.pi * fc) * (1 / fc) + (k : ℝ) * (Real.pi / 2) =
      (k : ℝ) * (Real.pi / 2) + ((2 ^ m.1 : ℤ) : ℝ) * (2 * Real.pi) by
    push_cast; field_simp [hfc.ne']; ring, Real.sin_add_int_mul_two_pi, mul_zero, zero_add]
private theorem pulseDeriv_zero (fc : ℝ) : ∀ {k : ℕ}, k ≤ 6 → pulseDeriv fc k 0 = 0 := by
  intro k hk; rw [show pulseDeriv fc k 0 = (∑ m : Fin 4, pulseCoeffs m *
      ((2 ^ m.1 : ℝ) * (2 * Real.pi * fc)) ^ k) * Real.sin ((k : ℝ) * (Real.pi / 2)) by
    simp [pulseDeriv, Finset.sum_mul]]
  rcases Nat.even_or_odd k with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · rw [show ((q + q : ℕ) : ℝ) * (Real.pi / 2) = (q : ℕ) * Real.pi by push_cast; ring,
      Real.sin_nat_mul_pi, mul_zero]
  · have hq : q = 0 ∨ q = 1 ∨ q = 2 := by omega
    rcases hq with rfl | rfl | rfl <;>
      · refine mul_eq_zero_of_left ?_ _; simp [Fin.sum_univ_four, pulseCoeffs]; ring

/-- Global `C^6` smoothness on `ℝ` of `truncatedSinusoidPulse fc` for every positive central
frequency `fc > 0`. -/
theorem contDiff_six_truncatedSinusoidPulse {fc : ℝ} (hfc : 0 < fc) :
    ContDiff ℝ 6 (truncatedSinusoidPulse fc) := by
  have hT : 0 < 1 / fc := div_pos one_pos hfc
  have heq : truncatedSinusoidPulse fc = windowCutoff (1 / fc) (pulseDeriv fc 0) := by
    ext ξ; simp only [truncatedSinusoidPulse, windowCutoff, pulseDeriv, pulseCoeffs,
      Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
      show ((3 : Fin 4) : ℕ) = 3 from rfl, Matrix.cons_val_zero, Matrix.cons_val_one, pow_zero,
      mul_one, Nat.cast_zero, zero_mul, add_zero]
    split_ifs
    · norm_num; ring
    · rfl
  have hind : ∀ m ≤ 6, ContDiff ℝ (m : ℕ) (windowCutoff (1 / fc) (pulseDeriv fc (6 - m))) := by
    intro m; induction m with
    | zero =>
        intro _; have h06 := pulseDeriv_zero fc (le_refl 6)
        have hT6 : pulseDeriv fc 6 (1 / fc) = 0 := (pulseDeriv_inv hfc 6).trans h06
        have hg6 : Continuous (pulseDeriv fc 6) :=
          Differentiable.continuous fun x ↦ (hasDerivAt_pulseDeriv fc 6 x).differentiableAt
        rw [Nat.sub_zero, Nat.cast_zero, contDiff_zero, windowCutoff_eq_nested_if hT6]
        refine Continuous.if_le continuous_const
          (Continuous.if_le hg6 continuous_const continuous_id continuous_const fun x hx ↦ hx ▸ hT6)
          continuous_id continuous_const fun x hx ↦ ?_
        subst hx; simp [h06]
    | succ m ih =>
        intro hm
        have hm' : ContDiff ℝ (m : ℕ) (windowCutoff (1 / fc) (pulseDeriv fc ((6 - (m + 1)) + 1))) :=
          (show 6 - m = (6 - (m + 1)) + 1 by omega) ▸ ih (by omega)
        have h0 := pulseDeriv_zero fc (by omega : 6 - (m + 1) ≤ 6)
        have h0' := pulseDeriv_zero fc (by omega : (6 - (m + 1)) + 1 ≤ 6)
        exact contDiff_succ_windowCutoff hT (hasDerivAt_pulseDeriv fc (6 - (m + 1))) h0
          ((pulseDeriv_inv hfc _).trans h0) h0' ((pulseDeriv_inv hfc _).trans h0') hm'
  rw [heq]; simpa using hind 6 le_rfl

/-- Concrete witness on `plexiglassMedium` and sinusoidal compliance modulation showing that the
superdiagonal block `(0, 1)` of `𝐂_1^+(0)` has nonzero `(0, 0)` entry, confirming that `𝐂_k^+(t)`
is block lower Hessenberg rather than block lower diagonal when `𝐁(t) ≠ 0`. -/
theorem esimOpPlus_superdiag_plexiglass_ne_zero :
    let C₀ : ℝ := (2450000000 : ℝ)⁻¹
    let I := sinusoidalInterfaceModulation C₀ 0 0 0 (3 / 4) 0 0 0 (200 * Real.pi)
      (by norm_num) le_rfl le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    esimOpPlus (interfaceCapMatrix I) (interfaceDissipMatrix I)
      (bulkFluxMatrix plexiglassMedium 200) 1 0 ((0, 0)) ((1, 0)) ≠ 0 := by
  intro C₀ I
  change esimBlockPlus (interfaceCapMatrix I) (interfaceDissipMatrix I)
    (bulkFluxMatrix plexiglassMedium 200) 0 1 0 0 0 ≠ 0
  rw [esimBlockPlus_superdiag]
  simp [interfaceCapMatrix, bulkFluxMatrix, I, C₀, plexiglassMedium_youngModulus]

/-- Concrete non-degenerate invertibility witness on `plexiglassMedium` with nonzero sinusoidal
compliance modulation (`interfaceCapMatrix I 0 ≠ 0`), proving `IsUnit (esimOpPlus ... 1 0)` at
ESIM derivation order `k = 1` using only the public block recursion API. -/
theorem isUnit_esimOpPlus_plexiglass_order_one :
    let C₀ : ℝ := (2450000000 : ℝ)⁻¹
    let I := sinusoidalInterfaceModulation C₀ 0 0 0 (3 / 4) 0 0 0 (200 * Real.pi)
      (by norm_num) le_rfl le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    interfaceCapMatrix I 0 ≠ 0 ∧
    IsUnit (esimOpPlus (interfaceCapMatrix I) (interfaceDissipMatrix I)
      (bulkFluxMatrix plexiglassMedium 200) 1 0) := by
  intro C₀ I
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · have h01 : interfaceCapMatrix I 0 0 1 = 0 := by rw [h0]; rfl
    simp [interfaceCapMatrix, I, C₀] at h01
  · set B := interfaceCapMatrix I
    set E := interfaceDissipMatrix I
    set A := bulkFluxMatrix plexiglassMedium 200
    set Ω : ℝ := 200 * Real.pi
    set E_p : ℝ := 1200 * 2800 ^ 2
    set α : ℝ := C₀ * (3 / 4) * Ω
    have hEp : E_p ≠ 0 := by norm_num [E_p]
    have hE : E = 0 := by
      ext s i j; fin_cases i <;> fin_cases j <;> simp [E, interfaceDissipMatrix, I]
    have hdB (s : ℝ) : matrixDeriv B s = Matrix.of ![![0, α * Real.cos (Ω * s)], ![0, 0]] := by
      ext i j; fin_cases i <;> fin_cases j
      · simp [matrixDeriv, B, interfaceCapMatrix]
      · have hfn : (fun τ ↦ B τ 0 1) = fun τ ↦ C₀ * (1 + (3 / 4 : ℝ) * Real.sin (Ω * τ)) := by
          ext τ; simp [B, interfaceCapMatrix, I, Ω]
        have hd : HasDerivAt (fun τ ↦ C₀ * (1 + (3 / 4 : ℝ) * Real.sin (Ω * τ)))
            (C₀ * (0 + (3 / 4 : ℝ) * (Real.cos (Ω * s) * (Ω * 1)))) s :=
          ((hasDerivAt_const s (1 : ℝ)).add
            (((hasDerivAt_id s).const_mul Ω).sin.const_mul (3 / 4 : ℝ))).const_mul C₀
        change deriv (fun τ ↦ B τ 0 1) s = α * Real.cos (Ω * s)
        rw [hfn, hd.deriv]; simp only [α]; ring
      · simp [matrixDeriv, B, interfaceCapMatrix, I]
      · simp [matrixDeriv, B, interfaceCapMatrix]
    have hB00 (s : ℝ) : esimBlockPlus B E A 0 0 s =
        Matrix.of ![![1, (-α / 2) * Real.cos (Ω * s)], ![0, 1]] := by
      rw [esimBlockPlus_zero_zero, hdB, hE]
      ext i j; fin_cases i <;> fin_cases j <;> simp; ring
    have hB01 (s : ℝ) : esimBlockPlus B E A 0 1 s =
        Matrix.of ![![(-C₀ * E_p / 2) * (1 + (3 / 4 : ℝ) * Real.sin (Ω * s)), 0], ![0, 0]] := by
      rw [esimBlockPlus_zero_one]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [B, A, interfaceCapMatrix, bulkFluxMatrix, I, E_p, plexiglassMedium_youngModulus]
      ring
    have hB10 : esimBlockPlus B E A 1 0 0 = 0 := by
      rw [esimBlockPlus_succ_zero, funext hB00]
      ext i j; fin_cases i <;> fin_cases j
      · simp [matrixDeriv]
      · have hfn : (fun s ↦ (Matrix.of ![![1, (-α / 2) * Real.cos (Ω * s)], ![0, 1]]) 0 1) =
            fun s ↦ (-α / 2) * Real.cos (Ω * s) := by ext s; simp
        have hd : HasDerivAt (fun s ↦ (-α / 2) * Real.cos (Ω * s))
            ((-α / 2) * (-Real.sin (Ω * 0) * (Ω * 1))) 0 :=
          ((hasDerivAt_id (0 : ℝ)).const_mul Ω).cos.const_mul (-α / 2)
        change deriv (fun s ↦ (Matrix.of ![![1, (-α / 2) * Real.cos (Ω * s)], ![0, 1]]) 0 1) 0 = 0
        rw [hfn, hd.deriv]; simp
      · simp [matrixDeriv]
      · simp [matrixDeriv]
    have hB11 : esimBlockPlus B E A 1 1 0 =
        Matrix.of ![![-(α * E_p), (1200 : ℝ)⁻¹], ![E_p, 0]] := by
      rw [esimBlockPlus_succ_succ, funext hB01, hB00 0]
      have hd01 : matrixDeriv (fun s ↦ Matrix.of
          ![![(-C₀ * E_p / 2) * (1 + (3 / 4 : ℝ) * Real.sin (Ω * s)), 0], ![0, 0]]) 0 =
          Matrix.of ![![-(α * E_p) / 2, 0], ![0, 0]] := by
        ext i j; fin_cases i <;> fin_cases j
        · have hfn : (fun s ↦ (Matrix.of
              ![![(-C₀ * E_p / 2) * (1 + (3 / 4 : ℝ) * Real.sin (Ω * s)), 0], ![0, 0]]) 0 0) =
              fun s ↦ (-C₀ * E_p / 2) * (1 + (3 / 4 : ℝ) * Real.sin (Ω * s)) := by ext s; simp
          have hd : HasDerivAt
              (fun s ↦ (-C₀ * E_p / 2) * (1 + (3 / 4 : ℝ) * Real.sin (Ω * s)))
              ((-C₀ * E_p / 2) * (0 + (3 / 4 : ℝ) * (Real.cos (Ω * 0) * (Ω * 1)))) 0 :=
            ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add
              (((hasDerivAt_id (0 : ℝ)).const_mul Ω).sin.const_mul (3 / 4 : ℝ))).const_mul
              (-C₀ * E_p / 2)
          change deriv (fun s ↦ (Matrix.of
            ![![(-C₀ * E_p / 2) * (1 + (3 / 4 : ℝ) * Real.sin (Ω * s)), 0], ![0, 0]]) 0 0) 0 =
            -(α * E_p) / 2
          rw [hfn, hd.deriv]; simp only [mul_zero, Real.cos_zero, α]; ring
        · simp [matrixDeriv]
        · simp [matrixDeriv]
        · simp [matrixDeriv]
      rw [hd01]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, bulkFluxMatrix, E_p, plexiglassMedium_density, plexiglassMedium_youngModulus]
      ring
    let cBlk : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
      ![![Matrix.of ![![1, -α / 2], ![0, 1]], Matrix.of ![![-C₀ * E_p / 2, 0], ![0, 0]]],
        ![0, Matrix.of ![![-(α * E_p), (1200 : ℝ)⁻¹], ![E_p, 0]]]]
    let invBlk : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
      ![![Matrix.of ![![1, α / 2], ![0, 1]], Matrix.of ![![0, C₀ / 2], ![0, 0]]],
        ![0, Matrix.of ![![0, E_p⁻¹], ![1200, 1200 * α]]]]
    have hC : esimOpPlus B E A 1 0 = Matrix.of fun p q ↦ cBlk p.1 q.1 p.2 q.2 := by
      ext ⟨i, a⟩ ⟨j, b⟩
      rw [esimOpPlus_apply, Matrix.of_apply]
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, cBlk]
      · rw [hB00 0]; simp
      · rw [hB01 0]; simp
      · rw [hB10]; rfl
      · rw [hB11]; rfl
    rw [hC]
    refine isUnit_iff_exists.mpr ⟨Matrix.of fun p q ↦ invBlk p.1 q.1 p.2 q.2, ?_, ?_⟩
    · ext ⟨i, a⟩ ⟨j, b⟩
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.one_apply, Prod.mk.injEq, cBlk, invBlk]
      fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
        simp <;> field_simp [hEp] <;> ring
    · ext ⟨i, a⟩ ⟨j, b⟩
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.one_apply, Prod.mk.injEq, cBlk, invBlk]
      fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
        simp <;> field_simp [hEp] <;> ring

/-! ### Right-going Cauchy initial data -/

/-- Right-going Cauchy initial data `𝐔(x, 0) = ((Z(x))⁻¹ S(t₀ - x / c(x)), -S(t₀ - x / c(x)))ᵀ`
associated with a pure right-propagating pulse `S`. -/
noncomputable def rightGoingCauchyData (M : ElasticMedium) (t₀ : ℝ) (S : ℝ → ℝ)
    (x : ℝ) : Fin 2 → ℝ :=
  ![(M.impedance x)⁻¹ * S (t₀ - x / M.soundSpeed x), -S (t₀ - x / M.soundSpeed x)]

/-- `rightGoingCauchyData` lies everywhere in the `+c(x)` right-going eigenspace of
`bulkFluxMatrix M x` and has vanishing left-going component `v + σ / Z(x) = 0`. -/
theorem bulkFluxMatrix_mulVec_rightGoingCauchyData (M : ElasticMedium) (t₀ : ℝ)
    (S : ℝ → ℝ) (x : ℝ) :
    bulkFluxMatrix M x *ᵥ rightGoingCauchyData M t₀ S x =
      M.soundSpeed x • rightGoingCauchyData M t₀ S x ∧
    rightGoingCauchyData M t₀ S x 0 +
      rightGoingCauchyData M t₀ S x 1 / M.impedance x = 0 := by
  have hZ : M.impedance x ≠ 0 := (M.impedance_pos x).ne'
  have hvec : rightGoingCauchyData M t₀ S x =
      ((M.impedance x)⁻¹ * S (t₀ - x / M.soundSpeed x)) • ![1, -M.impedance x] := by
    ext i; fin_cases i <;> simp [rightGoingCauchyData]
    field_simp [hZ]
  refine ⟨?_, ?_⟩
  · rw [hvec, Matrix.mulVec_smul, bulkFluxMatrix_mulVec_rightEigenvec, smul_comm]
  · simp only [rightGoingCauchyData, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hZ]; ring

/-- Literal printed Cauchy initial vector `𝐔(x, 0) = (ρ, -1 / c)ᵀ S(t₀ - x / c)`. -/
noncomputable def printedCauchyData (ρ c t₀ : ℝ) (S : ℝ → ℝ) (x : ℝ) : Fin 2 → ℝ :=
  ![ρ * S (t₀ - x / c), -(1 / c) * S (t₀ - x / c)]

/-- On `plexiglassMedium` (`ρ = 1200`, `c = 2800`) and `truncatedSinusoidPulse 45` (`f_c = 45` Hz),
`printedCauchyData` is not a right-going eigenmode of `bulkFluxMatrix` and carries a nonzero
left-going wave component `v + σ / Z ≠ 0`. -/
theorem printedCauchyData_not_rightGoing_plexiglass :
    let S := truncatedSinusoidPulse 45
    let t₀ : ℝ := 1 / (4 * 45)
    let U₀ := printedCauchyData 1200 2800 t₀ S 0
    bulkFluxMatrix plexiglassMedium 0 *ᵥ U₀ ≠
      plexiglassMedium.soundSpeed 0 • U₀ ∧
    U₀ 0 + U₀ 1 / plexiglassMedium.impedance 0 ≠ 0 := by
  intro S t₀ U₀
  have hS : S (t₀ - 0 / 2800) = 1 := by
    simpa [S, t₀] using truncatedSinusoidPulse_quarter_inv (by norm_num : (0 : ℝ) < 45)
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have h0 := congr_fun heq 0
    simp only [U₀, printedCauchyData, hS, mul_one, bulkFluxMatrix_mulVec,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul,
      plexiglassMedium_density, plexiglassMedium_soundSpeed] at h0
    norm_num at h0
  · simp only [U₀, printedCauchyData, hS, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      plexiglassMedium_impedance]
    norm_num

end Papers.arxiv_2503_23129
