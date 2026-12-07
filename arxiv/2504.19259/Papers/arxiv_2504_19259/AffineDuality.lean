module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adwait Datar, Nihat Ay, "Convergence
   Properties of Natural Gradient Descent for Minimizing KL Divergence", arXiv:2504.19259 (v2),
   https://arxiv.org/abs/2504.19259. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2504_19259.ContinuousFlow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.Calculus.Gradient
/-! # Affine Coordinate Transformations and Optimally Conditioned Dual Coordinates

Formalizes the affine coordinate transformation analysis and Theorem 4
(`theom:optimally_conditioned_coordinates`) of `arXiv:2504.19259v2` under standard Lean axioms,
corresponding to `conv_analysis.tex` (lines 91–143) and
`proofs.tex` (lines 173–183):

1. **Affine reparameterization of dual potentials, charts, and Bregman–KL divergence**:
   transformed exponential potential `psiAffine` (`θ = A θ̄ + b`), chart `phiEAffine` and inverse
   `phiEAffineInv`, transformed mixture domain `etaDomainAffine` (`η̄ = Aᵀ η`), chart `phiMAffine`
   and inverse `phiMAffineInv`, Legendre conjugate `varphiAffine`, five-way Bregman–KL invariance,
   exact optimum Hessians `hessianMat_lossLqThetaAffine_at_opt` (`Aᵀ ∇²ψ(θ_q) A`) and
   `hessianMat_lossLqEtaAffine_at_opt` (`A⁻¹ ∇²φ(η_q) A⁻ᵀ`), and coordinate invariance of the
   Fisher–Rao natural gradient trajectory `natGradFlowEtaAffine` at rate `2`.
2. **Source discrepancy note on intermediate display equations (22)–(23)**:
   `conv_analysis.tex` line 101 states `∇²ψ̄(θ̄) = Aᵀ ∇²ψ(θ) A`, whereas intermediate equations
   (22)–(23) (`conv_analysis.tex` lines 111–112) swap the congruence factors `Aᵀ · A` and
   `A⁻¹ · A⁻ᵀ` (`eq7_eq8_swapped_factors_counterexample`); setting `optAffineMatrix c q :=
   (1 / √c) • D_q⁻¹` with `D_q = posDefSqrt (posDef_hessianMat_psi (phiE q))` restores equation
   (24) (`∇²L_q(η̄_q) = (∇²L_q(θ̄_q))⁻¹ = c • 1`) and proves Theorem 4 unchanged. -/
public section
namespace Papers.arxiv_2504_19259
open Filter InnerProductSpace Matrix Optimization Real Set
open scoped Gradient Matrix NNReal RealInnerProductSpace Topology

local notation "𝔼[" m "]" => EuclideanSpace ℝ (Fin m)
local notation "Δ[" m "]" => Fin (m + 1) → ℝ
local notation "S[" m "]" => openSimplex m
local notation "E[" m "]" => etaDomain m
local notation "hess" => hessianMat

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {b : 𝔼[n]} {p q p₀ : Δ[n]}

/-! ### 1. Affine Reparameterization of Dual Potentials, Charts, and Bregman Divergence -/

private noncomputable def coordCLM (i : Fin n) : 𝔼[n] →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  ((LinearMap.proj i).comp (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap)
@[simp] private lemma coordCLM_apply (i : Fin n) (w : 𝔼[n]) : coordCLM i w = w.ofLp i := rfl
private lemma ofLp_toEuclideanLin (M : Matrix (Fin n) (Fin n) ℝ) (v : 𝔼[n]) :
    (M.toEuclideanLin v).ofLp = M *ᵥ v.ofLp := rfl
private lemma toEuc_mul (M N : Matrix (Fin n) (Fin n) ℝ) (v : 𝔼[n]) :
    (M * N).toEuclideanLin v = M.toEuclideanLin (N.toEuclideanLin v) := by
  ext i; simp [Matrix.mulVec_mulVec]
private lemma toEuc_one (v : 𝔼[n]) : (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin v = v := by
  ext i; simp
private lemma isUnit_det_of_isUnit {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M) :
    IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
private lemma isUnit_of_mul_one {M N : Matrix (Fin n) (Fin n) ℝ} (h : M * N = 1) : IsUnit M :=
  (Matrix.isUnit_iff_isUnit_det M).mpr (Matrix.isUnit_det_of_right_inverse h)
private lemma isUnit_transpose (hA : IsUnit A) : IsUnit Aᵀ :=
  (Matrix.isUnit_iff_isUnit_det Aᵀ).mpr (Matrix.isUnit_det_transpose A (isUnit_det_of_isUnit hA))
private lemma isUnit_inv (hA : IsUnit A) : IsUnit A⁻¹ :=
  isUnit_of_mul_one (Matrix.nonsing_inv_mul _ (isUnit_det_of_isUnit hA))
private lemma transpose_inv_transpose (M : Matrix (Fin n) (Fin n) ℝ) : ((Mᵀ)⁻¹)ᵀ = M⁻¹ := by
  rw [← Matrix.transpose_nonsing_inv, Matrix.transpose_transpose]

private lemma toEuc_inv_cancel (hA : IsUnit A) (v : 𝔼[n]) :
    A.toEuclideanLin (A⁻¹.toEuclideanLin v) = v ∧ A⁻¹.toEuclideanLin (A.toEuclideanLin v) = v := by
  have hd := isUnit_det_of_isUnit hA
  rw [← toEuc_mul, ← toEuc_mul, Matrix.mul_nonsing_inv _ hd, Matrix.nonsing_inv_mul _ hd]
  exact ⟨toEuc_one v, toEuc_one v⟩

private lemma inner_toEuc_left (M : Matrix (Fin n) (Fin n) ℝ) (u v : 𝔼[n]) :
    ⟪M.toEuclideanLin u, v⟫_ℝ = ⟪u, Mᵀ.toEuclideanLin v⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, ofLp_toEuclideanLin,
    Matrix.dotProduct_mulVec]; rw [← Matrix.mulVec_transpose, dotProduct_comm]

private lemma hasGradientAt_comp_affine {g : 𝔼[n] → ℝ} {M : Matrix (Fin n) (Fin n) ℝ}
    {c x v : 𝔼[n]} (hg : HasGradientAt g v (M.toEuclideanLin x + c)) :
    HasGradientAt (fun y ↦ g (M.toEuclideanLin y + c)) (Mᵀ.toEuclideanLin v) x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hg ⊢
  refine (hg.comp x
    (M.toEuclideanLin.toContinuousLinearMap.hasFDerivAt.add_const c)).congr_fderiv ?_
  ext u; simp [toDual_apply_apply, inner_toEuc_left]

private lemma gradient_comp_affine {g : 𝔼[n] → ℝ} {M : Matrix (Fin n) (Fin n) ℝ} {c x : 𝔼[n]}
    (hg : DifferentiableAt ℝ g (M.toEuclideanLin x + c)) :
    ∇ (fun y ↦ g (M.toEuclideanLin y + c)) x = Mᵀ.toEuclideanLin (∇ g (M.toEuclideanLin x + c)) :=
  (hasGradientAt_comp_affine hg.hasGradientAt).gradient

private lemma hessianMat_eq_of_hasFDerivAt_gradient {f : 𝔼[n] → ℝ} {x : 𝔼[n]}
    {M : Matrix (Fin n) (Fin n) ℝ}
    (hH : HasFDerivAt (∇ f) M.toEuclideanLin.toContinuousLinearMap x) : hess f x = M := by
  ext i j; have hv := congrArg (· i) (hessianMat_mulVec f x (EuclideanSpace.single j (1 : ℝ)))
  rw [← TauCeti.fderiv_gradient, hH.fderiv] at hv
  simpa [ofLp_toEuclideanLin, Matrix.mulVec, dotProduct, Pi.single_apply] using hv

private lemma hessianMat_comp_affine {F g : 𝔼[n] → ℝ} {M : Matrix (Fin n) (Fin n) ℝ}
    {c d x : 𝔼[n]} (hg : ContDiffAt ℝ 2 g (M.toEuclideanLin x + c))
    (hev : ∇ F =ᶠ[𝓝 x] fun y ↦ Mᵀ.toEuclideanLin (∇ g (M.toEuclideanLin y + c)) - d) :
    hess F x = Mᵀ * hess g (M.toEuclideanLin x + c) * M := by
  set z := M.toEuclideanLin x + c
  have hgrad : HasFDerivAt (∇ g) (hess g z).toEuclideanLin.toContinuousLinearMap z := by
    refine hg.hasStrictFDerivAt_gradient.hasFDerivAt.congr_fderiv ?_
    ext v i; simpa [ofLp_toEuclideanLin] using (congrArg (· i) (hessianMat_mulVec g z v)).symm
  have hcomp := (Mᵀ.toEuclideanLin.toContinuousLinearMap.hasFDerivAt.comp x
    (hgrad.comp x (M.toEuclideanLin.toContinuousLinearMap.hasFDerivAt.add_const c))).sub_const d
  refine hessianMat_eq_of_hasFDerivAt_gradient ((hcomp.congr_of_eventuallyEq hev).congr_fderiv ?_)
  ext u i; simp [Matrix.mulVec_mulVec]

/-- Affine-reparameterized exponential potential `ψ̄(θ̄) = ψ(A θ̄ + b)`. -/
noncomputable def psiAffine (A : Matrix (Fin n) (Fin n) ℝ) (b θBar : 𝔼[n]) : ℝ :=
  psi (A.toEuclideanLin θBar + b)
theorem psiAffine_def (A : Matrix (Fin n) (Fin n) ℝ) (b : 𝔼[n]) :
    psiAffine A b = fun θBar ↦ psi (A.toEuclideanLin θBar + b) := by rfl
@[simp, grind =] theorem psiAffine_apply (A : Matrix (Fin n) (Fin n) ℝ) (b θBar : 𝔼[n]) :
    psiAffine A b θBar = psi (A.toEuclideanLin θBar + b) := by rfl

/-- Transformed exponential coordinate chart `φ̄_e(p) = A⁻¹ (φ_e(p) - b)`. -/
noncomputable def phiEAffine (A : Matrix (Fin n) (Fin n) ℝ) (b : 𝔼[n]) (p : Δ[n]) : 𝔼[n] :=
  A⁻¹.toEuclideanLin (phiE p - b)
theorem phiEAffine_def (A : Matrix (Fin n) (Fin n) ℝ) (b : 𝔼[n]) :
    phiEAffine A b = fun p ↦ A⁻¹.toEuclideanLin (phiE p - b) := by rfl
@[simp, grind =] theorem phiEAffine_apply (A : Matrix (Fin n) (Fin n) ℝ) (b : 𝔼[n]) (p : Δ[n]) :
    phiEAffine A b p = A⁻¹.toEuclideanLin (phiE p - b) := by rfl

/-- Inverse transformed exponential chart `φ̄_e⁻¹(θ̄) = φ_e⁻¹(A θ̄ + b)`. -/
noncomputable def phiEAffineInv (A : Matrix (Fin n) (Fin n) ℝ) (b θBar : 𝔼[n]) : Δ[n] :=
  phiEInv (A.toEuclideanLin θBar + b)
theorem phiEAffineInv_def (A : Matrix (Fin n) (Fin n) ℝ) (b : 𝔼[n]) :
    phiEAffineInv A b = fun θBar ↦ phiEInv (A.toEuclideanLin θBar + b) := by rfl
@[simp, grind =] theorem phiEAffineInv_apply (A : Matrix (Fin n) (Fin n) ℝ) (b θBar : 𝔼[n]) :
    phiEAffineInv A b θBar = phiEInv (A.toEuclideanLin θBar + b) := by rfl

/-- Right-inverse identity `φ̄_e(φ̄_e⁻¹(θ̄)) = θ̄` when `A` is invertible. -/
theorem phiEAffine_phiEAffineInv (hA : IsUnit A) (b θBar : 𝔼[n]) :
    phiEAffine A b (phiEAffineInv A b θBar) = θBar := by
  rw [phiEAffine_apply, phiEAffineInv_apply, phiE_phiEInv, add_sub_cancel_right,
    (toEuc_inv_cancel hA θBar).2]

/-- Left-inverse identity `φ̄_e⁻¹(φ̄_e(p)) = p` on `openSimplex n` when `A` is invertible. -/
theorem phiEAffineInv_phiEAffine (hA : IsUnit A) (b : 𝔼[n]) (hp : p ∈ S[n]) :
    phiEAffineInv A b (phiEAffine A b p) = p := by
  rw [phiEAffineInv_apply, phiEAffine_apply, (toEuc_inv_cancel hA _).1, sub_add_cancel,
    phiEInv_phiE hp]

/-- `phiEAffineInv A b` maps every `θBar : 𝔼[n]` into `openSimplex n`. -/
theorem phiEAffineInv_mem_openSimplex (A : Matrix (Fin n) (Fin n) ℝ) (b θBar : 𝔼[n]) :
    phiEAffineInv A b θBar ∈ S[n] := phiEInv_mem_openSimplex _

/-- `psiAffine A b` is globally `C^∞`. -/
theorem contDiff_psiAffine (A : Matrix (Fin n) (Fin n) ℝ) (b : 𝔼[n]) :
    ContDiff ℝ (⊤ : ℕ∞) (psiAffine A b) :=
  psiAffine_def A b ▸
    contDiff_psi.comp (A.toEuclideanLin.toContinuousLinearMap.contDiff.add contDiff_const)

/-- Chain-rule formula `∇ψ̄(θ̄) = Aᵀ ∇ψ(A θ̄ + b)` for `psiAffine`. -/
theorem gradient_psiAffine (A : Matrix (Fin n) (Fin n) ℝ) (b θBar : 𝔼[n]) :
    ∇ (psiAffine A b) θBar = Aᵀ.toEuclideanLin (∇ psi (A.toEuclideanLin θBar + b)) :=
  psiAffine_def A b ▸ gradient_comp_affine (hasGradientAt_psi _).differentiableAt

/-- Chain-rule formula `∇²ψ̄(θ̄) = Aᵀ ∇²ψ(A θ̄ + b) A` for `psiAffine`. -/
theorem hessianMat_psiAffine (A : Matrix (Fin n) (Fin n) ℝ) (b θBar : 𝔼[n]) :
    hess (psiAffine A b) θBar = Aᵀ * hess psi (A.toEuclideanLin θBar + b) * A :=
  hessianMat_comp_affine (d := 0) (contDiff_psi.contDiffAt.of_le (by norm_num))
    (Eventually.of_forall fun y ↦ by dsimp only; rw [gradient_psiAffine, sub_zero])

/-- When `A` is invertible, `∇²ψ̄(θ̄)` is positive definite iff `∇²ψ(A θ̄ + b)` is. -/
theorem posDef_hessianMat_psiAffine_iff (hA : IsUnit A) (b θBar : 𝔼[n]) :
    (hess (psiAffine A b) θBar).PosDef ↔ (hess psi (A.toEuclideanLin θBar + b)).PosDef := by
  rw [hessianMat_psiAffine, show Aᵀ = star A by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]]
  exact hA.posDef_star_left_conjugate_iff

/-- When `A` is invertible, `∇²ψ̄(θ̄)` is positive definite for all `θBar`. -/
theorem posDef_hessianMat_psiAffine (hA : IsUnit A) (b θBar : 𝔼[n]) :
    (hess (psiAffine A b) θBar).PosDef :=
  (posDef_hessianMat_psiAffine_iff hA b θBar).mpr (posDef_hessianMat_psi _)

/-- When `A` is invertible, `psiAffine A b` is strictly convex on `𝔼[n]`. -/
theorem strictConvexOn_psiAffine (hA : IsUnit A) (b : 𝔼[n]) :
    StrictConvexOn ℝ univ (psiAffine A b) :=
  strictConvexOn_univ_of_posDef_hessianMat ((contDiff_psiAffine A b).of_le (by norm_num))
    (posDef_hessianMat_psiAffine hA b)

/-- Transformed mixture domain `Ē_A = {Aᵀ η | η ∈ etaDomain n}`. -/
noncomputable def etaDomainAffine (A : Matrix (Fin n) (Fin n) ℝ) : Set 𝔼[n] :=
  (fun η ↦ Aᵀ.toEuclideanLin η) '' E[n]
theorem etaDomainAffine_def (A : Matrix (Fin n) (Fin n) ℝ) :
    etaDomainAffine A = (fun η ↦ Aᵀ.toEuclideanLin η) '' E[n] := by rfl

/-- Preimage characterization `η̄ ∈ etaDomainAffine A ↔ A⁻ᵀ η̄ ∈ etaDomain n` for invertible `A`. -/
theorem mem_etaDomainAffine_iff (hA : IsUnit A) {ηBar : 𝔼[n]} :
    ηBar ∈ etaDomainAffine A ↔ (Aᵀ)⁻¹.toEuclideanLin ηBar ∈ E[n] :=
  ⟨by rintro ⟨η, hη, rfl⟩; rwa [(toEuc_inv_cancel (isUnit_transpose hA) η).2],
   fun hη ↦ ⟨(Aᵀ)⁻¹.toEuclideanLin ηBar, hη, (toEuc_inv_cancel (isUnit_transpose hA) ηBar).1⟩⟩

/-- When `A` is invertible, `etaDomainAffine A` is open. -/
theorem isOpen_etaDomainAffine (hA : IsUnit A) : IsOpen (etaDomainAffine A) := by
  rw [show etaDomainAffine A = (fun x ↦ (Aᵀ)⁻¹.toEuclideanLin x) ⁻¹' E[n] from
    Set.ext fun _ ↦ mem_etaDomainAffine_iff hA]
  exact (isOpen_etaDomain n).preimage (Aᵀ)⁻¹.toEuclideanLin.toContinuousLinearMap.continuous

/-- The transformed mixture domain `etaDomainAffine A` is convex. -/
theorem convex_etaDomainAffine (A : Matrix (Fin n) (Fin n) ℝ) : Convex ℝ (etaDomainAffine A) :=
  (convex_etaDomain n).linear_image Aᵀ.toEuclideanLin

/-- Transformed mixture coordinate chart `φ̄_m(p) = Aᵀ φ_m(p)`. -/
noncomputable def phiMAffine (A : Matrix (Fin n) (Fin n) ℝ) (p : Δ[n]) : 𝔼[n] :=
  Aᵀ.toEuclideanLin (phiM p)
theorem phiMAffine_def (A : Matrix (Fin n) (Fin n) ℝ) :
    phiMAffine A = fun p ↦ Aᵀ.toEuclideanLin (phiM p) := by rfl
@[simp, grind =] theorem phiMAffine_apply (A : Matrix (Fin n) (Fin n) ℝ) (p : Δ[n]) :
    phiMAffine A p = Aᵀ.toEuclideanLin (phiM p) := by rfl

/-- `phiMAffine A` maps `openSimplex n` into `etaDomainAffine A`. -/
theorem phiMAffine_mem_etaDomainAffine (A : Matrix (Fin n) (Fin n) ℝ) (hp : p ∈ S[n]) :
    phiMAffine A p ∈ etaDomainAffine A := ⟨phiM p, phiM_mem_etaDomain hp, rfl⟩

/-- Inverse transformed mixture chart `φ̄_m⁻¹(η̄) = φ_m⁻¹(A⁻ᵀ η̄)`. -/
noncomputable def phiMAffineInv (A : Matrix (Fin n) (Fin n) ℝ) (ηBar : 𝔼[n]) : Δ[n] :=
  phiMInv ((Aᵀ)⁻¹.toEuclideanLin ηBar)
theorem phiMAffineInv_def (A : Matrix (Fin n) (Fin n) ℝ) :
    phiMAffineInv A = fun ηBar ↦ phiMInv ((Aᵀ)⁻¹.toEuclideanLin ηBar) := by rfl
@[simp, grind =] theorem phiMAffineInv_apply (A : Matrix (Fin n) (Fin n) ℝ) (ηBar : 𝔼[n]) :
    phiMAffineInv A ηBar = phiMInv ((Aᵀ)⁻¹.toEuclideanLin ηBar) := by rfl

/-- Right-inverse identity `φ̄_m(φ̄_m⁻¹(η̄)) = η̄` when `A` is invertible. -/
theorem phiMAffine_phiMAffineInv (hA : IsUnit A) (ηBar : 𝔼[n]) :
    phiMAffine A (phiMAffineInv A ηBar) = ηBar := by
  rw [phiMAffine_apply, phiMAffineInv_apply, phiM_phiMInv,
    (toEuc_inv_cancel (isUnit_transpose hA) ηBar).1]

/-- Left-inverse identity `φ̄_m⁻¹(φ̄_m(p)) = p` on `openSimplex n` when `A` is invertible. -/
theorem phiMAffineInv_phiMAffine (hA : IsUnit A) (hp : p ∈ S[n]) :
    phiMAffineInv A (phiMAffine A p) = p := by
  rw [phiMAffineInv_apply, phiMAffine_apply, (toEuc_inv_cancel (isUnit_transpose hA) _).2,
    phiMInv_phiM hp]

/-- `phiMAffineInv A` maps `etaDomainAffine A` into `openSimplex n` when `A` is invertible. -/
theorem phiMAffineInv_mem_openSimplex (hA : IsUnit A) {ηBar : 𝔼[n]}
    (hηBar : ηBar ∈ etaDomainAffine A) : phiMAffineInv A ηBar ∈ S[n] :=
  phiMInv_mem_openSimplex ((mem_etaDomainAffine_iff hA).mp hηBar)

/-- Dual Legendre conjugate potential `φ̄(η̄) = φ(A⁻ᵀ η̄) - ⟪A⁻ᵀ η̄, b⟫` of `psiAffine A b`. -/
noncomputable def varphiAffine (A : Matrix (Fin n) (Fin n) ℝ) (b ηBar : 𝔼[n]) : ℝ :=
  varphi ((Aᵀ)⁻¹.toEuclideanLin ηBar) - ⟪(Aᵀ)⁻¹.toEuclideanLin ηBar, b⟫_ℝ
theorem varphiAffine_def (A : Matrix (Fin n) (Fin n) ℝ) (b : 𝔼[n]) : varphiAffine A b =
    fun ηBar ↦ varphi ((Aᵀ)⁻¹.toEuclideanLin ηBar) - ⟪(Aᵀ)⁻¹.toEuclideanLin ηBar, b⟫_ℝ := by rfl
@[simp, grind =] theorem varphiAffine_apply (A : Matrix (Fin n) (Fin n) ℝ) (b ηBar : 𝔼[n]) :
    varphiAffine A b ηBar =
      varphi ((Aᵀ)⁻¹.toEuclideanLin ηBar) - ⟪(Aᵀ)⁻¹.toEuclideanLin ηBar, b⟫_ℝ := by rfl

/-- Dual coordinate gradient relation `∇ψ̄(φ̄_e(p)) = φ̄_m(p)` on `openSimplex n`. -/
theorem gradient_psiAffine_phiEAffine (hA : IsUnit A) (b : 𝔼[n]) (hp : p ∈ S[n]) :
    ∇ (psiAffine A b) (phiEAffine A b p) = phiMAffine A p := by
  rw [gradient_psiAffine, phiEAffine_apply, (toEuc_inv_cancel hA _).1, sub_add_cancel,
    gradient_psi_phiE hp, phiMAffine_apply]

private lemma inner_sub_psiAffine_eq (hA : IsUnit A) (b ηBar ϑBar : 𝔼[n]) :
    ⟪ηBar, ϑBar⟫_ℝ - psiAffine A b ϑBar =
      (⟪(Aᵀ)⁻¹.toEuclideanLin ηBar, A.toEuclideanLin ϑBar + b⟫_ℝ -
        psi (A.toEuclideanLin ϑBar + b)) - ⟪(Aᵀ)⁻¹.toEuclideanLin ηBar, b⟫_ℝ := by
  have hη : ηBar = Aᵀ.toEuclideanLin ((Aᵀ)⁻¹.toEuclideanLin ηBar) :=
    ((toEuc_inv_cancel (isUnit_transpose hA) ηBar).1).symm
  conv_lhs => rw [hη, inner_toEuc_left, Matrix.transpose_transpose]
  rw [psiAffine_apply, inner_add_right]; ring

/-- Unique maximizer characterization for the Legendre transform `varphiAffine A b ηBar`. -/
theorem inner_sub_psiAffine_eq_varphiAffine_iff (hA : IsUnit A) {ηBar ϑBar : 𝔼[n]}
    (hηBar : ηBar ∈ etaDomainAffine A) :
    ⟪ηBar, ϑBar⟫_ℝ - psiAffine A b ϑBar = varphiAffine A b ηBar ↔
      ϑBar = A⁻¹.toEuclideanLin (∇ varphi ((Aᵀ)⁻¹.toEuclideanLin ηBar) - b) := by
  have hη := (mem_etaDomainAffine_iff hA).mp hηBar
  rw [inner_sub_psiAffine_eq hA, varphiAffine_apply, sub_left_inj, inner_sub_psi_eq_varphi_iff hη]
  exact ⟨fun h ↦ by rw [← h, add_sub_cancel_right, (toEuc_inv_cancel hA ϑBar).2],
    fun h ↦ by rw [h, (toEuc_inv_cancel hA _).1, sub_add_cancel]⟩

/-- Legendre conjugacy `φ̄(η̄) = max_ϑ̄ (⟪η̄, ϑ̄⟫ - ψ̄(ϑ̄))` on `etaDomainAffine A`. -/
theorem varphiAffine_eq_max_legendre (hA : IsUnit A) (b : 𝔼[n]) {ηBar : 𝔼[n]}
    (hηBar : ηBar ∈ etaDomainAffine A) :
    IsGreatest (Set.range fun ϑBar ↦ ⟪ηBar, ϑBar⟫_ℝ - psiAffine A b ϑBar)
      (varphiAffine A b ηBar) := by
  have hη := (mem_etaDomainAffine_iff hA).mp hηBar
  refine ⟨⟨A⁻¹.toEuclideanLin (∇ varphi ((Aᵀ)⁻¹.toEuclideanLin ηBar) - b),
    (inner_sub_psiAffine_eq_varphiAffine_iff hA hηBar).mpr rfl⟩, ?_⟩
  rintro _ ⟨ϑBar, rfl⟩; dsimp only; rw [inner_sub_psiAffine_eq hA, varphiAffine_apply]
  exact sub_le_sub_right ((varphi_eq_max_legendre hη).2 ⟨_, rfl⟩) _

/-- `varphiAffine A b` is `C^∞` on `etaDomainAffine A` when `A` is invertible. -/
theorem contDiffOn_varphiAffine (hA : IsUnit A) (b : 𝔼[n]) :
    ContDiffOn ℝ (⊤ : ℕ∞) (varphiAffine A b) (etaDomainAffine A) := by
  rw [varphiAffine_def]
  have hL : ContDiff ℝ (⊤ : ℕ∞) (Aᵀ)⁻¹.toEuclideanLin.toContinuousLinearMap :=
    ContinuousLinearMap.contDiff _
  exact (contDiffOn_varphi.comp hL.contDiffOn fun _ h ↦ (mem_etaDomainAffine_iff hA).mp h).sub
    (hL.inner ℝ contDiff_const).contDiffOn

/-- Gradient formula `∇φ̄(η̄) = A⁻¹ (∇φ(A⁻ᵀ η̄) - b)` on `etaDomainAffine A`. -/
theorem gradient_varphiAffine (hA : IsUnit A) (b : 𝔼[n]) {ηBar : 𝔼[n]}
    (hηBar : ηBar ∈ etaDomainAffine A) :
    ∇ (varphiAffine A b) ηBar = A⁻¹.toEuclideanLin (∇ varphi ((Aᵀ)⁻¹.toEuclideanLin ηBar) - b) := by
  have hη := (mem_etaDomainAffine_iff hA).mp hηBar
  have hgφ : HasGradientAt varphi (∇ varphi ((Aᵀ)⁻¹.toEuclideanLin ηBar + 0))
      ((Aᵀ)⁻¹.toEuclideanLin ηBar + 0) := by
    simpa [← gradient_varphi hη] using hasGradientAt_varphi hη
  have h1 := (hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_comp_affine hgφ))
  rw [add_zero, transpose_inv_transpose] at h1
  have h2 := (innerSL ℝ (A⁻¹.toEuclideanLin b)).hasFDerivAt (x := ηBar)
  have hsub : HasGradientAt (varphiAffine A b)
      (A⁻¹.toEuclideanLin (∇ varphi ((Aᵀ)⁻¹.toEuclideanLin ηBar) - b)) ηBar := by
    rw [hasGradientAt_iff_hasFDerivAt, map_sub]
    refine ((h1.sub h2).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_fderiv
      (by ext u; simp [toDual_apply_apply])
    dsimp only [Pi.sub_apply]
    rw [add_zero, varphiAffine_apply, innerSL_apply_apply, inner_toEuc_left,
      transpose_inv_transpose, real_inner_comm]
  exact hsub.gradient

/-- Dual coordinate gradient relation `∇φ̄(φ̄_m(p)) = φ̄_e(p)` on `openSimplex n`. -/
theorem gradient_varphiAffine_phiMAffine (hA : IsUnit A) (b : 𝔼[n]) (hp : p ∈ S[n]) :
    ∇ (varphiAffine A b) (phiMAffine A p) = phiEAffine A b p := by
  rw [gradient_varphiAffine hA b (phiMAffine_mem_etaDomainAffine A hp), phiMAffine_apply,
    (toEuc_inv_cancel (isUnit_transpose hA) _).2, gradient_varphi_phiM hp, phiEAffine_apply]

/-- Hessian formula `∇²φ̄(η̄) = A⁻¹ ∇²φ(A⁻ᵀ η̄) A⁻ᵀ` on `etaDomainAffine A`. -/
theorem hessianMat_varphiAffine (hA : IsUnit A) (b : 𝔼[n]) {ηBar : 𝔼[n]}
    (hηBar : ηBar ∈ etaDomainAffine A) :
    hess (varphiAffine A b) ηBar = A⁻¹ * hess varphi ((Aᵀ)⁻¹.toEuclideanLin ηBar) * (A⁻¹)ᵀ := by
  have hη := (mem_etaDomainAffine_iff hA).mp hηBar
  have hev : ∇ (varphiAffine A b) =ᶠ[𝓝 ηBar] fun y ↦
      ((Aᵀ)⁻¹)ᵀ.toEuclideanLin (∇ varphi ((Aᵀ)⁻¹.toEuclideanLin y + 0)) - A⁻¹.toEuclideanLin b :=
    ((isOpen_etaDomainAffine hA).eventually_mem hηBar).mono fun y hy ↦ by
      dsimp only; rw [gradient_varphiAffine hA b hy, map_sub, add_zero, transpose_inv_transpose]
  simpa [transpose_inv_transpose, Matrix.transpose_nonsing_inv] using
    hessianMat_comp_affine (M := (Aᵀ)⁻¹) (c := 0) (d := A⁻¹.toEuclideanLin b)
      (by simpa using (contDiffAt_varphi hη).of_le (by norm_num)) hev

/-- On `etaDomainAffine A`, `∇²φ̄(η̄)` is symmetric positive definite when `A` is invertible. -/
theorem posDef_hessianMat_varphiAffine (hA : IsUnit A) (b : 𝔼[n]) {ηBar : 𝔼[n]}
    (hηBar : ηBar ∈ etaDomainAffine A) : (hess (varphiAffine A b) ηBar).PosDef := by
  rw [hessianMat_varphiAffine hA b hηBar, show (A⁻¹)ᵀ = star A⁻¹ by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]]
  exact (isUnit_inv hA).posDef_star_right_conjugate_iff.mpr
    (posDef_hessianMat_varphi ((mem_etaDomainAffine_iff hA).mp hηBar))

/-- `varphiAffine A b` is strictly convex on `etaDomainAffine A` when `A` is invertible. -/
theorem strictConvexOn_varphiAffine (hA : IsUnit A) (b : 𝔼[n]) :
    StrictConvexOn ℝ (etaDomainAffine A) (varphiAffine A b) :=
  strictConvexOn_of_posDef_hessianMat (isOpen_etaDomainAffine hA) (convex_etaDomainAffine A)
    ((contDiffOn_varphiAffine hA b).of_le (by norm_num)) fun _ h ↦
      posDef_hessianMat_varphiAffine hA b h

/-- Bregman divergence `D_ψ̄(θ̄_p ‖ θ̄_q)` of `psiAffine A b`. -/
noncomputable def bregmanPsiAffine (A : Matrix (Fin n) (Fin n) ℝ) (b θpBar θqBar : 𝔼[n]) : ℝ :=
  psiAffine A b θpBar - psiAffine A b θqBar - ⟪∇ (psiAffine A b) θqBar, θpBar - θqBar⟫_ℝ
theorem bregmanPsiAffine_def (A : Matrix (Fin n) (Fin n) ℝ) (b θpBar θqBar : 𝔼[n]) :
    bregmanPsiAffine A b θpBar θqBar =
      psiAffine A b θpBar - psiAffine A b θqBar - ⟪∇ (psiAffine A b) θqBar, θpBar - θqBar⟫_ℝ := by
  rfl
@[simp, grind =] theorem bregmanPsiAffine_self (A : Matrix (Fin n) (Fin n) ℝ) (b θBar : 𝔼[n]) :
    bregmanPsiAffine A b θBar θBar = 0 := by simp [bregmanPsiAffine_def]

/-- Bregman divergence `D_φ̄(η̄_q ‖ η̄_p)` of `varphiAffine A b`. -/
noncomputable def bregmanVarphiAffine (A : Matrix (Fin n) (Fin n) ℝ) (b ηqBar ηpBar : 𝔼[n]) : ℝ :=
  varphiAffine A b ηqBar - varphiAffine A b ηpBar - ⟪∇ (varphiAffine A b) ηpBar, ηqBar - ηpBar⟫_ℝ
theorem bregmanVarphiAffine_def (A : Matrix (Fin n) (Fin n) ℝ) (b ηqBar ηpBar : 𝔼[n]) :
    bregmanVarphiAffine A b ηqBar ηpBar = varphiAffine A b ηqBar - varphiAffine A b ηpBar -
      ⟪∇ (varphiAffine A b) ηpBar, ηqBar - ηpBar⟫_ℝ := by rfl
@[simp, grind =] theorem bregmanVarphiAffine_self (A : Matrix (Fin n) (Fin n) ℝ) (b ηBar : 𝔼[n]) :
    bregmanVarphiAffine A b ηBar ηBar = 0 := by simp [bregmanVarphiAffine_def]

/-- Pointwise affine invariance `D_ψ̄(θ̄_p ‖ θ̄_q) = D_ψ(A θ̄_p + b ‖ A θ̄_q + b)`. -/
theorem bregmanPsiAffine_eq_bregmanPsi (A : Matrix (Fin n) (Fin n) ℝ) (b θpBar θqBar : 𝔼[n]) :
    bregmanPsiAffine A b θpBar θqBar =
      bregmanPsi (A.toEuclideanLin θpBar + b) (A.toEuclideanLin θqBar + b) := by
  rw [bregmanPsiAffine_def, bregmanPsi_def, psiAffine_apply, psiAffine_apply, gradient_psiAffine,
    inner_toEuc_left, Matrix.transpose_transpose, map_sub, add_sub_add_right_eq_sub]

/-- Pointwise affine invariance `D_φ̄(η̄_q ‖ η̄_p) = D_φ(A⁻ᵀ η̄_q ‖ A⁻ᵀ η̄_p)` on
`etaDomainAffine A`. -/
theorem bregmanVarphiAffine_eq_bregmanVarphi (hA : IsUnit A) (b : 𝔼[n]) {ηqBar ηpBar : 𝔼[n]}
    (hηpBar : ηpBar ∈ etaDomainAffine A) :
    bregmanVarphiAffine A b ηqBar ηpBar =
      bregmanVarphi ((Aᵀ)⁻¹.toEuclideanLin ηqBar) ((Aᵀ)⁻¹.toEuclideanLin ηpBar) := by
  have hin : ⟪∇ (varphiAffine A b) ηpBar, ηqBar - ηpBar⟫_ℝ =
      ⟪∇ varphi ((Aᵀ)⁻¹.toEuclideanLin ηpBar),
        (Aᵀ)⁻¹.toEuclideanLin ηqBar - (Aᵀ)⁻¹.toEuclideanLin ηpBar⟫_ℝ -
      (⟪(Aᵀ)⁻¹.toEuclideanLin ηqBar, b⟫_ℝ - ⟪(Aᵀ)⁻¹.toEuclideanLin ηpBar, b⟫_ℝ) := by
    rw [gradient_varphiAffine hA b hηpBar, inner_toEuc_left, Matrix.transpose_nonsing_inv,
      map_sub, inner_sub_left, inner_sub_right, real_inner_comm b, real_inner_comm b,
      inner_sub_right]
  rw [bregmanVarphiAffine_def, bregmanVarphi_def, varphiAffine_apply, varphiAffine_apply, hin]; ring

/-- Five-way invariance of Bregman divergences and KL divergence under affine reparameterization. -/
theorem bregman_kl_invariance (hA : IsUnit A) (b : 𝔼[n]) (hp : p ∈ S[n]) (hq : q ∈ S[n]) :
    bregmanPsiAffine A b (phiEAffine A b p) (phiEAffine A b q) = simplexKL q p ∧
      bregmanVarphiAffine A b (phiMAffine A q) (phiMAffine A p) = simplexKL q p ∧
      bregmanPsi (phiE p) (phiE q) = simplexKL q p ∧
      bregmanVarphi (phiM q) (phiM p) = simplexKL q p := by
  refine ⟨?_, ?_, bregmanPsi_phiE_eq_simplexKL hp hq, bregmanVarphi_phiM_eq_simplexKL hq hp⟩
  · rw [bregmanPsiAffine_eq_bregmanPsi, phiEAffine_apply, phiEAffine_apply,
      (toEuc_inv_cancel hA _).1, (toEuc_inv_cancel hA _).1, sub_add_cancel, sub_add_cancel,
      bregmanPsi_phiE_eq_simplexKL hp hq]
  · rw [bregmanVarphiAffine_eq_bregmanVarphi hA b (phiMAffine_mem_etaDomainAffine A hp),
      phiMAffine_apply, phiMAffine_apply, (toEuc_inv_cancel (isUnit_transpose hA) _).2,
      (toEuc_inv_cancel (isUnit_transpose hA) _).2, bregmanVarphi_phiM_eq_simplexKL hq hp]

/-- Forward KL loss `L_q(η̄) = D(q ‖ φ̄_m⁻¹(η̄))` in transformed mixture coordinates. -/
noncomputable def lossLqEtaAffine (A : Matrix (Fin n) (Fin n) ℝ) (q : Δ[n]) (ηBar : 𝔼[n]) : ℝ :=
  simplexKL q (phiMAffineInv A ηBar)
theorem lossLqEtaAffine_def (A : Matrix (Fin n) (Fin n) ℝ) (q : Δ[n]) :
    lossLqEtaAffine A q = fun ηBar ↦ simplexKL q (phiMAffineInv A ηBar) := by rfl
@[simp, grind =] theorem lossLqEtaAffine_apply (A : Matrix (Fin n) (Fin n) ℝ) (q : Δ[n])
    (ηBar : 𝔼[n]) : lossLqEtaAffine A q ηBar = simplexKL q (phiMAffineInv A ηBar) := by rfl

/-- Reduction `lossLqEtaAffine A q ηBar = lossLqEta q (A⁻ᵀ ηBar)`. -/
theorem lossLqEtaAffine_eq_lossLqEta (A : Matrix (Fin n) (Fin n) ℝ) (q : Δ[n]) (ηBar : 𝔼[n]) :
    lossLqEtaAffine A q ηBar = lossLqEta q ((Aᵀ)⁻¹.toEuclideanLin ηBar) := by
  rw [lossLqEtaAffine_apply, phiMAffineInv_apply, lossLqEta_def]

/-- Forward KL loss `L_q(θ̄) = D(q ‖ φ̄_e⁻¹(θ̄))` in transformed exponential coordinates. -/
noncomputable def lossLqThetaAffine (A : Matrix (Fin n) (Fin n) ℝ) (b : 𝔼[n]) (q : Δ[n])
    (θBar : 𝔼[n]) : ℝ := simplexKL q (phiEAffineInv A b θBar)
theorem lossLqThetaAffine_def (A : Matrix (Fin n) (Fin n) ℝ) (b : 𝔼[n]) (q : Δ[n]) :
    lossLqThetaAffine A b q = fun θBar ↦ simplexKL q (phiEAffineInv A b θBar) := by rfl
@[simp, grind =] theorem lossLqThetaAffine_apply (A : Matrix (Fin n) (Fin n) ℝ) (b : 𝔼[n])
    (q : Δ[n]) (θBar : 𝔼[n]) :
    lossLqThetaAffine A b q θBar = simplexKL q (phiEAffineInv A b θBar) := by rfl

/-- Reduction `lossLqThetaAffine A b q θBar = lossLqTheta q (A θBar + b)`. -/
theorem lossLqThetaAffine_eq_lossLqTheta (A : Matrix (Fin n) (Fin n) ℝ) (b : 𝔼[n]) (q : Δ[n])
    (θBar : 𝔼[n]) : lossLqThetaAffine A b q θBar = lossLqTheta q (A.toEuclideanLin θBar + b) := by
  rw [lossLqThetaAffine_apply, phiEAffineInv_apply, lossLqTheta_def]

/-- `lossLqThetaAffine A b q` is globally `C^∞` for `q ∈ openSimplex n`. -/
theorem contDiff_lossLqThetaAffine (A : Matrix (Fin n) (Fin n) ℝ) (b : 𝔼[n]) (hq : q ∈ S[n]) :
    ContDiff ℝ (⊤ : ℕ∞) (lossLqThetaAffine A b q) :=
  (funext (lossLqThetaAffine_eq_lossLqTheta A b q)) ▸
    (contDiff_lossLqTheta hq).comp
      (A.toEuclideanLin.toContinuousLinearMap.contDiff.add contDiff_const)

/-- `lossLqEtaAffine A q` is `C^∞` on `etaDomainAffine A` for invertible `A` and `q ∈ S[n]`. -/
theorem contDiffOn_lossLqEtaAffine (hA : IsUnit A) (hq : q ∈ S[n]) :
    ContDiffOn ℝ (⊤ : ℕ∞) (lossLqEtaAffine A q) (etaDomainAffine A) :=
  (funext (lossLqEtaAffine_eq_lossLqEta A q)) ▸ (contDiffOn_lossLqEta hq).comp
    (Aᵀ)⁻¹.toEuclideanLin.toContinuousLinearMap.contDiff.contDiffOn fun _ h ↦
      (mem_etaDomainAffine_iff hA).mp h

/-- Euclidean gradient `∇L_q(θ̄) = Aᵀ ∇L_q(A θ̄ + b)` of `lossLqThetaAffine`. -/
theorem gradient_lossLqThetaAffine (A : Matrix (Fin n) (Fin n) ℝ) (b : 𝔼[n]) (hq : q ∈ S[n])
    (θBar : 𝔼[n]) : ∇ (lossLqThetaAffine A b q) θBar =
      Aᵀ.toEuclideanLin (∇ (lossLqTheta q) (A.toEuclideanLin θBar + b)) :=
  (funext (lossLqThetaAffine_eq_lossLqTheta A b q)) ▸
    gradient_comp_affine ((contDiff_lossLqTheta hq).differentiable (by simp) _)

/-- Euclidean gradient `∇L_q(η̄) = A⁻¹ ∇L_q(A⁻ᵀ η̄)` of `lossLqEtaAffine` on `etaDomainAffine A`. -/
theorem gradient_lossLqEtaAffine (hA : IsUnit A) (hq : q ∈ S[n]) {ηBar : 𝔼[n]}
    (hηBar : ηBar ∈ etaDomainAffine A) : ∇ (lossLqEtaAffine A q) ηBar =
      A⁻¹.toEuclideanLin (∇ (lossLqEta q) ((Aᵀ)⁻¹.toEuclideanLin ηBar)) := by
  rw [funext (lossLqEtaAffine_eq_lossLqEta A q)]
  have hη := (mem_etaDomainAffine_iff hA).mp hηBar
  have hd := ((contDiffOn_lossLqEta hq).contDiffAt
    ((isOpen_etaDomain n).mem_nhds hη)).differentiableAt (by simp)
  simpa [transpose_inv_transpose] using
    gradient_comp_affine (M := (Aᵀ)⁻¹) (c := 0) (x := ηBar) (by simpa using hd)

/-- Hessian formula `∇²L_q(θ̄) = Aᵀ ∇²ψ(A θ̄ + b) A` for `lossLqThetaAffine`. -/
theorem hessianMat_lossLqThetaAffine (A : Matrix (Fin n) (Fin n) ℝ) (b : 𝔼[n]) (hq : q ∈ S[n])
    (θBar : 𝔼[n]) :
    hess (lossLqThetaAffine A b q) θBar = Aᵀ * hess psi (A.toEuclideanLin θBar + b) * A := by
  rw [← hessianMat_lossLqTheta hq]
  exact hessianMat_comp_affine (d := 0) ((contDiff_lossLqTheta hq).contDiffAt.of_le (by norm_num))
    (Eventually.of_forall fun y ↦ by dsimp only; rw [gradient_lossLqThetaAffine A b hq, sub_zero])

/-- At `θ̄_q = φ̄_e(q)`, `∇²L_q(θ̄_q) = Aᵀ ∇²ψ(φ_e(q)) A`. -/
theorem hessianMat_lossLqThetaAffine_at_opt (hA : IsUnit A) (b : 𝔼[n]) (hq : q ∈ S[n]) :
    hess (lossLqThetaAffine A b q) (phiEAffine A b q) = Aᵀ * hess psi (phiE q) * A := by
  rw [hessianMat_lossLqThetaAffine A b hq, phiEAffine_apply, (toEuc_inv_cancel hA _).1,
    sub_add_cancel]

/-- Hessian formula `∇²L_q(η̄) = A⁻¹ ∇²L_q(A⁻ᵀ η̄) A⁻ᵀ` on `etaDomainAffine A`. -/
theorem hessianMat_lossLqEtaAffine (hA : IsUnit A) (hq : q ∈ S[n]) {ηBar : 𝔼[n]}
    (hηBar : ηBar ∈ etaDomainAffine A) : hess (lossLqEtaAffine A q) ηBar =
      A⁻¹ * hess (lossLqEta q) ((Aᵀ)⁻¹.toEuclideanLin ηBar) * (A⁻¹)ᵀ := by
  have hη := (mem_etaDomainAffine_iff hA).mp hηBar
  have hev : ∇ (lossLqEtaAffine A q) =ᶠ[𝓝 ηBar] fun y ↦
      ((Aᵀ)⁻¹)ᵀ.toEuclideanLin (∇ (lossLqEta q) ((Aᵀ)⁻¹.toEuclideanLin y + 0)) - 0 :=
    ((isOpen_etaDomainAffine hA).eventually_mem hηBar).mono fun y hy ↦ by
      dsimp only; rw [gradient_lossLqEtaAffine hA hq hy, sub_zero, add_zero,
        transpose_inv_transpose]
  simpa [transpose_inv_transpose, Matrix.transpose_nonsing_inv] using
    hessianMat_comp_affine (M := (Aᵀ)⁻¹) (c := 0) (d := 0) (by simpa using
      ((contDiffOn_lossLqEta hq).contDiffAt ((isOpen_etaDomain n).mem_nhds hη)).of_le (by norm_num))
      hev

/-- At `η̄_q = φ̄_m(q)`, `∇²L_q(η̄_q) = A⁻¹ ∇²φ(φ_m(q)) A⁻ᵀ`. -/
theorem hessianMat_lossLqEtaAffine_at_opt (hA : IsUnit A) (hq : q ∈ S[n]) :
    hess (lossLqEtaAffine A q) (phiMAffine A q) = A⁻¹ * hess varphi (phiM q) * (A⁻¹)ᵀ := by
  rw [hessianMat_lossLqEtaAffine hA hq (phiMAffine_mem_etaDomainAffine A hq), phiMAffine_apply,
    (toEuc_inv_cancel (isUnit_transpose hA) _).2, hessianMat_lossLqEta_at_opt hq]

/-- Inverse Hessian duality `∇²L_q(φ̄_m(q)) = (∇²L_q(φ̄_e(q)))⁻¹` in transformed coordinates. -/
theorem hessianMat_lossLqEtaAffine_at_opt_eq_inv (hA : IsUnit A) (b : 𝔼[n]) (hq : q ∈ S[n]) :
    hess (lossLqEtaAffine A q) (phiMAffine A q) =
      (hess (lossLqThetaAffine A b q) (phiEAffine A b q))⁻¹ := by
  rw [hessianMat_lossLqEtaAffine_at_opt hA hq, hessianMat_lossLqThetaAffine_at_opt hA b hq]
  have hd := isUnit_det_of_isUnit hA
  refine (Matrix.inv_eq_right_inv ?_).symm
  calc (Aᵀ * hess psi (phiE q) * A) * (A⁻¹ * hess varphi (phiM q) * (A⁻¹)ᵀ)
      = Aᵀ * hess psi (phiE q) * (A * A⁻¹) * hess varphi (phiM q) * (A⁻¹)ᵀ := by simp [mul_assoc]
    _ = Aᵀ * (hess psi (phiE q) * hess varphi (∇ psi (phiE q))) * (A⁻¹)ᵀ := by
        rw [Matrix.mul_nonsing_inv _ hd, mul_one, gradient_psi_phiE hq]; simp [mul_assoc]
    _ = 1 := by rw [hessianMat_psi_mul_hessianMat_varphi, mul_one, ← Matrix.transpose_mul,
                  Matrix.nonsing_inv_mul _ hd, Matrix.transpose_one]

/-- Concrete `n = 1` counterexample showing that the congruence factors `Aᵀ · A` and `A⁻¹ · A⁻ᵀ`
cannot be swapped in the optimum Hessian identities for `lossLqThetaAffine` and
`lossLqEtaAffine`. -/
theorem eq7_eq8_swapped_factors_counterexample :
    uniformDist 1 ∈ S[1] ∧ IsUnit ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
      hess (lossLqThetaAffine ((2 : ℝ) • 1) 0 (uniformDist 1))
          (phiEAffine ((2 : ℝ) • 1) 0 (uniformDist 1)) ≠
        ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ * hess psi (phiE (uniformDist 1)) *
          (((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹)ᵀ ∧
      hess (lossLqEtaAffine ((2 : ℝ) • 1) (uniformDist 1))
          (phiMAffine ((2 : ℝ) • 1) (uniformDist 1)) ≠
        ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))ᵀ * hess varphi (phiM (uniformDist 1)) *
          ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  have hq := uniformDist_mem_openSimplex 1
  let A₁ : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
  have hmul : A₁ * ((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) = 1 := by ext; simp [A₁]
  have hA₁ : IsUnit A₁ := isUnit_of_mul_one hmul
  have hinv : A₁⁻¹ = (1 / 2 : ℝ) • 1 := Matrix.inv_eq_right_inv hmul
  have hψ : 0 < hess psi (phiE (uniformDist 1)) 0 0 := (posDef_hessianMat_psi _).diag_pos
  have hφ : 0 < hess varphi (phiM (uniformDist 1)) 0 0 :=
    (posDef_hessianMat_varphi (phiM_mem_etaDomain hq)).diag_pos
  refine ⟨hq, hA₁, fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · have h := congrArg (fun M ↦ M 0 0)
      ((hessianMat_lossLqThetaAffine_at_opt hA₁ 0 hq).symm.trans h1)
    simp only [A₁, hinv, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul,
      Matrix.mul_smul, one_mul, mul_one, Matrix.smul_apply, smul_eq_mul] at h
    linarith
  · have h := congrArg (fun M ↦ M 0 0) ((hessianMat_lossLqEtaAffine_at_opt hA₁ hq).symm.trans h2)
    simp only [A₁, hinv, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul,
      Matrix.mul_smul, one_mul, mul_one, Matrix.smul_apply, smul_eq_mul] at h
    linarith

/-- Riemannian natural gradient `(∇²φ̄(η̄))⁻¹ ∇L_q(η̄)` in transformed mixture coordinates. -/
noncomputable def natGradLqEtaAffine (A : Matrix (Fin n) (Fin n) ℝ) (b : 𝔼[n]) (q : Δ[n])
    (ηBar : 𝔼[n]) : 𝔼[n] :=
  (hess (varphiAffine A b) ηBar)⁻¹.toEuclideanLin (∇ (lossLqEtaAffine A q) ηBar)
theorem natGradLqEtaAffine_def (A : Matrix (Fin n) (Fin n) ℝ) (b : 𝔼[n]) (q : Δ[n]) (ηBar : 𝔼[n]) :
    natGradLqEtaAffine A b q ηBar =
      (hess (varphiAffine A b) ηBar)⁻¹.toEuclideanLin (∇ (lossLqEtaAffine A q) ηBar) := by rfl

/-- Pushforward formula `natGradLqEtaAffine A b q ηBar = Aᵀ natGradLqEta q (A⁻ᵀ ηBar) =
ηBar - η̄_q`, independent of the shift `b`. -/
theorem natGradLqEtaAffine_eq (hA : IsUnit A) (b : 𝔼[n]) (hq : q ∈ S[n]) {ηBar : 𝔼[n]}
    (hηBar : ηBar ∈ etaDomainAffine A) :
    natGradLqEtaAffine A b q ηBar = Aᵀ.toEuclideanLin (natGradLqEta q ((Aᵀ)⁻¹.toEuclideanLin ηBar))
      ∧ natGradLqEtaAffine A b q ηBar = ηBar - phiMAffine A q := by
  set η := (Aᵀ)⁻¹.toEuclideanLin ηBar
  have hη : η ∈ E[n] := (mem_etaDomainAffine_iff hA).mp hηBar
  have hd := isUnit_det_of_isUnit hA
  have hdH := isUnit_det_of_isUnit (posDef_hessianMat_varphi hη).isUnit
  have hinv : (hess (varphiAffine A b) ηBar)⁻¹ = Aᵀ * (hess varphi η)⁻¹ * A := by
    rw [hessianMat_varphiAffine hA b hηBar]; refine Matrix.inv_eq_left_inv ?_
    calc (Aᵀ * (hess varphi η)⁻¹ * A) * (A⁻¹ * hess varphi η * (A⁻¹)ᵀ)
        = Aᵀ * (hess varphi η)⁻¹ * (A * A⁻¹) * hess varphi η * (A⁻¹)ᵀ := by simp [mul_assoc]
      _ = Aᵀ * ((hess varphi η)⁻¹ * hess varphi η) * (A⁻¹)ᵀ := by
          rw [Matrix.mul_nonsing_inv _ hd, mul_one]; simp [mul_assoc]
      _ = 1 := by rw [Matrix.nonsing_inv_mul _ hdH, mul_one, ← Matrix.transpose_mul,
                    Matrix.nonsing_inv_mul _ hd, Matrix.transpose_one]
  have heq : natGradLqEtaAffine A b q ηBar = Aᵀ.toEuclideanLin (natGradLqEta q η) := by
    rw [natGradLqEtaAffine_def, hinv, gradient_lossLqEtaAffine hA hq hηBar, natGradLqEta_def,
      toEuc_mul, toEuc_mul, (toEuc_inv_cancel hA _).1]
  refine ⟨heq, heq.trans ?_⟩
  rw [natGradLqEta_eq_sub hq hη, map_sub, (toEuc_inv_cancel (isUnit_transpose hA) ηBar).1,
    phiMAffine_apply]

/-- Pushforward trajectory `η̄_ng(t) = Aᵀ η_ng(t)` of the natural gradient flow in `η̄`. -/
noncomputable def natGradFlowEtaAffine (A : Matrix (Fin n) (Fin n) ℝ) (q p₀ : Δ[n]) (t : ℝ) :
    𝔼[n] := Aᵀ.toEuclideanLin (natGradFlowEta q p₀ t)
theorem natGradFlowEtaAffine_def (A : Matrix (Fin n) (Fin n) ℝ) (q p₀ : Δ[n]) :
    natGradFlowEtaAffine A q p₀ = fun t ↦ Aᵀ.toEuclideanLin (natGradFlowEta q p₀ t) := by rfl
@[simp, grind =] theorem natGradFlowEtaAffine_apply (A : Matrix (Fin n) (Fin n) ℝ) (q p₀ : Δ[n])
    (t : ℝ) : natGradFlowEtaAffine A q p₀ t = Aᵀ.toEuclideanLin (natGradFlowEta q p₀ t) := by rfl
/-- Initial condition `natGradFlowEtaAffine A q p₀ 0 = phiMAffine A p₀` at `t = 0`. -/
theorem natGradFlowEtaAffine_zero (A : Matrix (Fin n) (Fin n) ℝ) (q p₀ : Δ[n]) :
    natGradFlowEtaAffine A q p₀ 0 = phiMAffine A p₀ := by simp

/-- Coordinate invariance of Fisher–Rao natural gradient flow and its rate-`2` KL convergence. -/
theorem natGradFlowEtaAffine_invariance (hA : IsUnit A) (b : 𝔼[n]) (hq : q ∈ S[n])
    (hp₀ : p₀ ∈ S[n]) :
    (∀ t ≥ 0, natGradFlowEtaAffine A q p₀ t ∈ etaDomainAffine A ∧
      HasDerivAt (natGradFlowEtaAffine A q p₀)
        (-natGradLqEtaAffine A b q (natGradFlowEtaAffine A q p₀ t)) t ∧
      lossLqEtaAffine A q (natGradFlowEtaAffine A q p₀ t) =
        lossLqEta q (natGradFlowEta q p₀ t)) ∧
    ([NeZero n] → p₀ ≠ q → ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ t ≥ 0,
      c₁ * exp (-2 * t) ≤ lossLqEtaAffine A q (natGradFlowEtaAffine A q p₀ t) ∧
      lossLqEtaAffine A q (natGradFlowEtaAffine A q p₀ t) ≤ c₂ * exp (-2 * t)) := by
  have hpoint (t : ℝ) (ht : 0 ≤ t) : natGradFlowEtaAffine A q p₀ t ∈ etaDomainAffine A ∧
      HasDerivAt (natGradFlowEtaAffine A q p₀)
        (-natGradLqEtaAffine A b q (natGradFlowEtaAffine A q p₀ t)) t ∧
      lossLqEtaAffine A q (natGradFlowEtaAffine A q p₀ t) =
        lossLqEta q (natGradFlowEta q p₀ t) := by
    have hm : natGradFlowEtaAffine A q p₀ t ∈ etaDomainAffine A :=
      ⟨natGradFlowEta q p₀ t, natGradFlowEta_mem_etaDomain hq hp₀ ht, rfl⟩
    have hd := Aᵀ.toEuclideanLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_natGradFlowEta hq hp₀ ht)
    have hng := (natGradLqEtaAffine_eq hA b hq hm).1
    rw [natGradFlowEtaAffine_apply, (toEuc_inv_cancel (isUnit_transpose hA) _).2] at hng
    refine ⟨hm, (hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_, ?_⟩
    · simp [hng]
    · rw [lossLqEtaAffine_eq_lossLqEta, natGradFlowEtaAffine_apply,
        (toEuc_inv_cancel (isUnit_transpose hA) _).2]
  refine ⟨hpoint, fun hp₀q ↦ ?_⟩
  obtain ⟨c₁, c₂, hc₁, hc₂, hbnd⟩ := conv_analysis_natGrad_flow hq hp₀ hp₀q
  exact ⟨c₁, c₂, hc₁, hc₂, fun t ht ↦ by rw [(hpoint t ht).2.2]; exact hbnd t ht⟩

/-! ### 2. Symmetric Matrix Square Root and Theorem 4 (Optimally Conditioned Dual Coordinates) -/

/-- Symmetric positive-definite matrix square root `H^{1/2}` via continuous functional calculus. -/
noncomputable def posDefSqrt {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) :
    Matrix (Fin n) (Fin n) ℝ := hH.isHermitian.cfc Real.sqrt
theorem posDefSqrt_def {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) :
    posDefSqrt hH = hH.isHermitian.cfc Real.sqrt := by rfl

/-- `posDefSqrt hH` is positive definite. -/
theorem posDef_posDefSqrt {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) :
    (posDefSqrt hH).PosDef := by
  rw [posDefSqrt_def, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  have hU : IsUnit (hH.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) :=
    Unitary.isUnit_coe
  exact hU.posDef_star_right_conjugate_iff.mpr
    (Matrix.PosDef.diagonal fun i ↦ Real.sqrt_pos.mpr (hH.eigenvalues_pos i))

/-- `posDefSqrt hH` is symmetric. -/
theorem isSymm_posDefSqrt {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) :
    (posDefSqrt hH).IsSymm := by
  have h := (posDef_posDefSqrt hH).isHermitian
  rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h

/-- Defining square-root identity `posDefSqrt hH * posDefSqrt hH = H`. -/
theorem posDefSqrt_mul_self {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) :
    posDefSqrt hH * posDefSqrt hH = H := by
  rw [posDefSqrt_def, Matrix.IsHermitian.cfc, ← map_mul, Matrix.diagonal_mul_diagonal]
  conv_rhs => rw [hH.isHermitian.spectral_theorem]
  congr 2; ext i; simp [Real.mul_self_sqrt (hH.eigenvalues_pos i).le]

/-- Optimal conditioning matrix `(1 / √c) • (∇²ψ(φ_e(q)))^{-1/2}` yielding `c • I` / `(1/c) • I`
optimum Hessians. -/
noncomputable def optAffineMatrix (c : ℝ) (q : Δ[n]) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / Real.sqrt c) • (posDefSqrt (posDef_hessianMat_psi (phiE q)))⁻¹
theorem optAffineMatrix_def (c : ℝ) (q : Δ[n]) : optAffineMatrix c q =
    (1 / Real.sqrt c) • (posDefSqrt (posDef_hessianMat_psi (phiE q)))⁻¹ := by rfl

private lemma optAffineMatrix_mul_sqrt {c : ℝ} (hc : 0 < c) (q : Δ[n]) :
    optAffineMatrix c q * (Real.sqrt c • posDefSqrt (posDef_hessianMat_psi (phiE q))) = 1 := by
  set D := posDefSqrt (posDef_hessianMat_psi (phiE q))
  have hd := isUnit_det_of_isUnit (posDef_posDefSqrt (posDef_hessianMat_psi (phiE q))).isUnit
  rw [optAffineMatrix_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    one_div_mul_cancel (Real.sqrt_pos.mpr hc).ne', Matrix.nonsing_inv_mul D hd, one_smul]

/-- For `c > 0`, `optAffineMatrix c q` is invertible. -/
theorem isUnit_optAffineMatrix {c : ℝ} (hc : 0 < c) (q : Δ[n]) : IsUnit (optAffineMatrix c q) :=
  isUnit_of_mul_one (optAffineMatrix_mul_sqrt hc q)

/-- Identity-scaled optimum Hessians `∇²L_q(η̄_q) = c • I` and `(∇²L_q(θ̄_q))⁻¹ = c • I` for
`optAffineMatrix c q`. -/
theorem hessianMat_optAffineMatrix {c : ℝ} (hc : 0 < c) (hq : q ∈ S[n]) :
    hess (lossLqThetaAffine (optAffineMatrix c q) 0 q) (phiEAffine (optAffineMatrix c q) 0 q) =
        (1 / c) • 1 ∧
      hess (lossLqEtaAffine (optAffineMatrix c q) q) (phiMAffine (optAffineMatrix c q) q) = c • 1 ∧
      (hess (lossLqThetaAffine (optAffineMatrix c q) 0 q)
        (phiEAffine (optAffineMatrix c q) 0 q))⁻¹ = c • 1 := by
  have hA := isUnit_optAffineMatrix hc q
  set D := posDefSqrt (posDef_hessianMat_psi (phiE q))
  have hd := isUnit_det_of_isUnit (posDef_posDefSqrt (posDef_hessianMat_psi (phiE q))).isUnit
  have hDsym : D⁻¹ᵀ = D⁻¹ := (isSymm_posDefSqrt _).inv.eq
  have hA_eq : optAffineMatrix c q = (1 / Real.sqrt c) • D⁻¹ := rfl
  have hθ : hess (lossLqThetaAffine (optAffineMatrix c q) 0 q)
      (phiEAffine (optAffineMatrix c q) 0 q) = (1 / c) • 1 := by
    rw [hessianMat_lossLqThetaAffine_at_opt hA 0 hq, hA_eq, Matrix.transpose_smul, hDsym,
      ← posDefSqrt_mul_self (posDef_hessianMat_psi (phiE q))]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [show D⁻¹ * (D * D) * D⁻¹ = (D⁻¹ * D) * (D * D⁻¹) by simp [mul_assoc],
      Matrix.nonsing_inv_mul D hd, Matrix.mul_nonsing_inv D hd, mul_one,
      show 1 / Real.sqrt c * (1 / Real.sqrt c) = 1 / c by
        rw [one_div_mul_one_div, Real.mul_self_sqrt hc.le]]
  have hinv : ((1 / c) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = c • 1 :=
    Matrix.inv_eq_right_inv (by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_mul,
      one_div_mul_cancel hc.ne', one_smul])
  exact ⟨hθ, (hessianMat_lossLqEtaAffine_at_opt_eq_inv hA 0 hq).trans (hθ ▸ hinv), hθ ▸ hinv⟩

/-- Every sublevel set of `lossLqEtaAffine A q` inside `etaDomainAffine A` is compact when `A` is
invertible and `q ∈ openSimplex n`. -/
theorem isCompact_sublevelOn_lossLqEtaAffine (hA : IsUnit A) (hq : q ∈ S[n]) (C : ℝ) :
    IsCompact (sublevelOn (etaDomainAffine A) (lossLqEtaAffine A q) C) := by
  have himg : sublevelOn (etaDomainAffine A) (lossLqEtaAffine A q) C =
      (fun η ↦ Aᵀ.toEuclideanLin η) '' sublevelOn E[n] (lossLqEta q) C := by
    ext ηBar; simp only [mem_sublevelOn_iff, Set.mem_image]
    refine ⟨fun h ↦ ⟨(Aᵀ)⁻¹.toEuclideanLin ηBar, ⟨(mem_etaDomainAffine_iff hA).mp h.1,
      by rw [← lossLqEtaAffine_eq_lossLqEta]; exact h.2⟩,
      (toEuc_inv_cancel (isUnit_transpose hA) ηBar).1⟩, ?_⟩
    rintro ⟨η, hη, rfl⟩; exact ⟨⟨η, hη.1, rfl⟩, by
      rw [lossLqEtaAffine_eq_lossLqEta, (toEuc_inv_cancel (isUnit_transpose hA) η).2]; exact hη.2⟩
  exact himg ▸ (isCompact_sublevelOn_lossLqEta hq C).image
    Aᵀ.toEuclideanLin.toContinuousLinearMap.continuous

/-- Every sublevel set of `lossLqThetaAffine A b q` on `𝔼[n]` is compact when `A` is invertible and
`q ∈ openSimplex n`. -/
theorem isCompact_sublevelOn_lossLqThetaAffine (hA : IsUnit A) (b : 𝔼[n]) (hq : q ∈ S[n]) (C : ℝ) :
    IsCompact (sublevelOn univ (lossLqThetaAffine A b q) C) := by
  have himg : sublevelOn univ (lossLqThetaAffine A b q) C =
      (fun θ ↦ A⁻¹.toEuclideanLin (θ - b)) '' sublevelOn univ (lossLqTheta q) C := by
    ext θBar; simp only [mem_sublevelOn_iff, Set.mem_image, mem_univ, true_and]
    refine ⟨fun h ↦ ⟨A.toEuclideanLin θBar + b, by rwa [← lossLqThetaAffine_eq_lossLqTheta], by
      rw [add_sub_cancel_right, (toEuc_inv_cancel hA θBar).2]⟩, ?_⟩
    rintro ⟨θ, hθ, rfl⟩
    rw [lossLqThetaAffine_eq_lossLqTheta, (toEuc_inv_cancel hA _).1, sub_add_cancel]; exact hθ
  exact himg ▸ (isCompact_sublevelOn_lossLqTheta hq C).image
    (A⁻¹.toEuclideanLin.toContinuousLinearMap.continuous.comp (continuous_id.sub continuous_const))

private def FlowHyp (U : Set 𝔼[n]) (f : 𝔼[n] → ℝ) (x₀ : 𝔼[n]) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ 2 f U ∧ x₀ ∈ U ∧ IsCompact (sublevelOn U f (f x₀))

private noncomputable def mkFlow (U : Set 𝔼[n]) (f : 𝔼[n] → ℝ) (x₀ : 𝔼[n]) (t : ℝ) : 𝔼[n] := by
  classical exact if h : FlowHyp U f x₀ then
    (exists_gradFlowOn_of_isCompact_sublevel (t₀ := 0) h.1 h.2.1 h.2.2.1 h.2.2.2).choose t else x₀

private lemma mkFlow_isGradFlowOn {U : Set 𝔼[n]} {f : 𝔼[n] → ℝ} {x₀ : 𝔼[n]} (h : FlowHyp U f x₀) :
    IsGradFlowOn f U 0 x₀ (mkFlow U f x₀) := by
  classical
  have hex := exists_gradFlowOn_of_isCompact_sublevel (t₀ := 0) h.1 h.2.1 h.2.2.1 h.2.2.2
  rw [show mkFlow U f x₀ = hex.choose from funext fun _ ↦ by simp [mkFlow, h]]
  exact IsGradFlowOn.of_hasDerivAt hex.choose_spec.1 hex.choose_spec.2

/-- Canonical global mixture-coordinate gradient flow in `etaDomainAffine A` from `φ̄_m(p₀)`. -/
noncomputable def etaAffineGradFlow (A : Matrix (Fin n) (Fin n) ℝ) (q p₀ : Δ[n]) (t : ℝ) : 𝔼[n] :=
  mkFlow (etaDomainAffine A) (lossLqEtaAffine A q) (phiMAffine A p₀) t

/-- `etaAffineGradFlow A q p₀` solves the gradient flow ODE on `[0, ∞)` and is unique. -/
theorem etaAffineGradFlow_isGradFlowOn (hA : IsUnit A) (hq : q ∈ S[n]) (hp₀ : p₀ ∈ S[n]) :
    IsGradFlowOn (lossLqEtaAffine A q) (etaDomainAffine A) 0 (phiMAffine A p₀)
      (etaAffineGradFlow A q p₀) ∧
    ∀ ηBar, IsGradFlowOn (lossLqEtaAffine A q) (etaDomainAffine A) 0 (phiMAffine A p₀) ηBar →
      EqOn ηBar (etaAffineGradFlow A q p₀) (Ici 0) := by
  have hF : FlowHyp (etaDomainAffine A) (lossLqEtaAffine A q) (phiMAffine A p₀) :=
    ⟨isOpen_etaDomainAffine hA, (contDiffOn_lossLqEtaAffine hA hq).of_le (by norm_num),
      phiMAffine_mem_etaDomainAffine A hp₀, isCompact_sublevelOn_lossLqEtaAffine hA hq _⟩
  exact ⟨mkFlow_isGradFlowOn hF, fun _ hη ↦
    gradFlowOn_eqOn_of_isCompact_sublevel hF.1 hF.2.1 hF.2.2.2 hη (mkFlow_isGradFlowOn hF)⟩

/-- Canonical global exponential-coordinate gradient flow on `𝔼[n]` from `φ̄_e(p₀)`. -/
noncomputable def thetaAffineGradFlow (A : Matrix (Fin n) (Fin n) ℝ) (b : 𝔼[n]) (q p₀ : Δ[n])
    (t : ℝ) : 𝔼[n] := mkFlow univ (lossLqThetaAffine A b q) (phiEAffine A b p₀) t

/-- `thetaAffineGradFlow A b q p₀` solves the gradient flow ODE on `[0, ∞)` and is unique. -/
theorem thetaAffineGradFlow_isGradFlowOn (hA : IsUnit A) (b : 𝔼[n]) (hq : q ∈ S[n]) :
    IsGradFlowOn (lossLqThetaAffine A b q) univ 0 (phiEAffine A b p₀)
      (thetaAffineGradFlow A b q p₀) ∧
    ∀ θBar, IsGradFlowOn (lossLqThetaAffine A b q) univ 0 (phiEAffine A b p₀) θBar →
      EqOn θBar (thetaAffineGradFlow A b q p₀) (Ici 0) := by
  have hF : FlowHyp univ (lossLqThetaAffine A b q) (phiEAffine A b p₀) :=
    ⟨isOpen_univ, (contDiff_lossLqThetaAffine A b hq).contDiffOn.of_le (by norm_num), mem_univ _,
      isCompact_sublevelOn_lossLqThetaAffine hA b hq _⟩
  exact ⟨mkFlow_isGradFlowOn hF, fun _ hθ ↦
    gradFlowOn_eqOn_of_isCompact_sublevel hF.1 hF.2.1 hF.2.2.2 hθ (mkFlow_isGradFlowOn hF)⟩

private lemma psd_sandwich_of_entry_bound [NeZero n] {H : Matrix (Fin n) (Fin n) ℝ} {r ε : ℝ}
    (hε : 0 < ε) (hH : H.IsHermitian)
    (hb : ∀ i j, |H i j - (r • (1 : Matrix (Fin n) (Fin n) ℝ)) i j| ≤ ε / (n : ℝ)) :
    (H - (r - ε) • 1).PosSemidef ∧ ((r + ε) • 1 - H).PosSemidef := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hH1 (s : ℝ) : (s • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian := by
    ext; simp [Matrix.one_apply, eq_comm]
  let E := H - r • 1
  have hquad (u : Fin n → ℝ) : |u ⬝ᵥ (E *ᵥ u)| ≤ ε * (u ⬝ᵥ u) := by
    have hexp : u ⬝ᵥ (E *ᵥ u) = ∑ i, ∑ j, E i j * (u i * u j) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsum1 : |u ⬝ᵥ (E *ᵥ u)| ≤ (ε / (n : ℝ)) * ∑ i, ∑ j, |u i| * |u j| := by
      rw [hexp, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [Finset.mul_sum]; refine (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_right (hb i j) (by positivity)
    have hsum2 : (∑ i : Fin n, ∑ j : Fin n, |u i| * |u j|) ≤ (n : ℝ) * (u ⬝ᵥ u) := by
      have hpair (i j : Fin n) : |u i| * |u j| ≤ (1 / 2 : ℝ) * (u i * u i + u j * u j) := by
        have hsq := sq_nonneg (|u i| - |u j|); rw [sub_sq, sq_abs, sq_abs] at hsq; linarith
      have hs1 : (∑ i : Fin n, ∑ _j : Fin n, u i * u i) = (n : ℝ) * (u ⬝ᵥ u) := by
        simp [dotProduct, Finset.mul_sum]
      have hs2 : (∑ _i : Fin n, ∑ j : Fin n, u j * u j) = (n : ℝ) * (u ⬝ᵥ u) := by
        simp [dotProduct]
      calc (∑ i : Fin n, ∑ j : Fin n, |u i| * |u j|)
          ≤ ∑ i : Fin n, ∑ j : Fin n, (1 / 2 : ℝ) * (u i * u i + u j * u j) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpair i j
        _ = (1 / 2 : ℝ) * ((∑ i : Fin n, ∑ _j : Fin n, u i * u i) +
              ∑ _i : Fin n, ∑ j : Fin n, u j * u j) := by
            rw [Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.mul_sum, Finset.sum_add_distrib],
              ← Finset.mul_sum, Finset.sum_add_distrib]
        _ = (n : ℝ) * (u ⬝ᵥ u) := by rw [hs1, hs2]; ring
    exact hsum1.trans ((mul_le_mul_of_nonneg_left hsum2 (div_pos hε hn).le).trans_eq
      (by field_simp))
  refine ⟨Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hH.sub (hH1 _)) fun u ↦ ?_,
    Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ((hH1 _).sub hH) fun u ↦ ?_⟩
  · have hq := (abs_le.mp (hquad u)).1
    rw [star_trivial, show H - (r - ε) • 1 = E + ε • 1 by dsimp [E]; ext; simp; ring,
      Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]; linarith
  · have hq := (abs_le.mp (hquad u)).2
    rw [star_trivial, show (r + ε) • 1 - H = ε • 1 - E by dsimp [E]; ext; simp; ring,
      Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul]; linarith

private lemma asymp_decay_of_hessian_eq_smul [NeZero n] {U : Set 𝔼[n]} {f : 𝔼[n] → ℝ}
    {x₀ xStar : 𝔼[n]} {r ε : ℝ} {x : ℝ → 𝔼[n]} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    (hconv : ConvexOn ℝ U f) (hcomp : ∀ C, IsCompact (sublevelOn U f C))
    (hpd : ∀ y ∈ U, (hess f y).PosDef) (hxStar : xStar ∈ U) (hfStar : f xStar = 0)
    (hpos : ∀ y ∈ U, y ≠ xStar → 0 < f y) (hr : 0 < r) (hHStar : hess f xStar = r • 1)
    (hx₀ : x₀ ∈ U) (hx₀_pos : 0 < f x₀) (hflow : IsGradFlowOn f U 0 x₀ x) (hε : 0 < ε) :
    ∃ c₁ c₂ T : ℝ, 0 < T ∧ 0 < c₁ ∧ 0 < c₂ ∧ ∀ t ≥ T,
      c₁ * exp (-2 * (r + ε) * t) ≤ f (x t) ∧ f (x t) ≤ c₂ * exp (-2 * (r - ε) * t) := by
  set ε' := min ε (r / 2)
  have hε'_pos : 0 < ε' := lt_min hε (half_pos hr)
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hmr : 0 < r - ε' := by linarith [min_le_right ε (r / 2)]
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hc_hess (i j : Fin n) : ContinuousAt (fun y ↦ hess f y i j) xStar := by
    have hc := (hf.contDiffAt (hU.mem_nhds hxStar)).continuousAt_fderiv_gradient le_rfl
    let evalCLM :=
      (coordCLM i).comp (ContinuousLinearMap.apply ℝ 𝔼[n] (EuclideanSpace.single j (1 : ℝ)))
    have heq (y : 𝔼[n]) : hess f y i j = evalCLM (fderiv ℝ (∇ f) y) := by
      have hv := congrArg (· i) (hessianMat_mulVec f y (EuclideanSpace.single j (1 : ℝ)))
      rw [← TauCeti.fderiv_gradient] at hv; simpa [evalCLM, Matrix.mulVec, dotProduct] using hv
    simpa only [Function.comp_def, ← heq] using evalCLM.continuous.continuousAt.comp hc
  have hev : ∀ᶠ y in 𝓝 xStar, y ∈ U ∧
      ∀ i j, |hess f y i j - (r • (1 : Matrix (Fin n) (Fin n) ℝ)) i j| ≤ ε' / (n : ℝ) := by
    refine (eventually_mem_set.mpr (hU.mem_nhds hxStar)).and (eventually_all.mpr fun i ↦
      eventually_all.mpr fun j ↦ ?_)
    have hca : ContinuousAt (fun y ↦ |hess f y i j - (r • (1 : Matrix (Fin n) (Fin n) ℝ)) i j|)
        xStar := ((hc_hess i j).sub continuousAt_const).abs
    have hlt : |hess f xStar i j - (r • (1 : Matrix (Fin n) (Fin n) ℝ)) i j| < ε' / (n : ℝ) := by
      rw [hHStar, sub_self, abs_zero]; exact div_pos hε'_pos hn
    exact (hca.tendsto.eventually (Iio_mem_nhds hlt)).mono fun _ h ↦ le_of_lt h
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_ball.eventually_iff.mp hev
  set S₀ := sublevelOn U f (f x₀)
  have hμ_ex : ∃ μ > 0, ∀ y ∈ S₀, f y < μ → y ∈ Metric.ball xStar δ := by
    set K := S₀ \ Metric.ball xStar δ
    rcases K.eq_empty_or_nonempty with hK0 | hKne
    · exact ⟨1, zero_lt_one, fun y hy _ ↦ by_contra fun hnb ↦ hK0.subset ⟨hy, hnb⟩⟩
    · obtain ⟨z, hzK, hzmin⟩ := ((hcomp (f x₀)).diff Metric.isOpen_ball).exists_isMinOn hKne
        (hf.continuousOn.mono fun _ hy ↦ (mem_sublevelOn_iff.mp hy.1).1)
      have hzne : z ≠ xStar := fun heq ↦ hzK.2 (heq ▸ Metric.mem_ball_self hδ)
      exact ⟨f z, hpos z (mem_sublevelOn_iff.mp hzK.1).1 hzne, fun y hy hlt ↦
        by_contra fun hnb ↦ not_le_of_gt hlt (hzmin ⟨hy, hnb⟩)⟩
  obtain ⟨μ, hμ, hsub_ball⟩ := hμ_ex
  have hmin (y : 𝔼[n]) (hy : y ∈ U) : f xStar ≤ f y := by
    rw [hfStar]; exact if h : y = xStar then (h ▸ hfStar.ge) else (hpos y hy h).le
  have hconvS (C : ℝ) : Convex ℝ (sublevelOn U f C) := sublevelOn_def U f C ▸ hconv.convex_le C
  obtain ⟨m₀, L₀, _, hH₀, hm₀p, _, _⟩ := exists_hessianMat_eigenvalue_bounds_of_isCompact hU hf
    (hcomp (f x₀)) ⟨x₀, mem_sublevelOn_iff.mpr ⟨hx₀, le_rfl⟩⟩
    fun _ hy ↦ (mem_sublevelOn_iff.mp hy).1
  have hm₀ : 0 < m₀ := hm₀p fun _ hy ↦ hpd _ (mem_sublevelOn_iff.mp hy).1
  have hdec₀ := prop_exp_decay_rate_gen hU hf hxStar hmin hm₀ (hconvS _) hH₀ hflow
  have htend0 : Tendsto (fun t : ℝ ↦ f x₀ * exp (-2 * m₀ * t)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by linarith : -2 * m₀ < 0))).const_mul (f x₀)
  obtain ⟨T₀, hT₀⟩ := ((tendsto_order.mp htend0).2 μ hμ).exists_forall_of_atTop
  set T : ℝ := max T₀ 1; have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right T₀ 1)
  have hT_bnds := hdec₀.2 T hT_pos.le; simp only [hfStar, sub_zero] at hT_bnds
  have hfT_pos : 0 < f (x T) := (mul_pos hx₀_pos (exp_pos _)).trans_le hT_bnds.1
  have hfT_lt : f (x T) < μ := hT_bnds.2.trans_lt (hT₀ T (le_max_left T₀ 1))
  have hHT (y : 𝔼[n]) (hy : y ∈ sublevelOn U f (f (x T))) :
      (hess f y - (r - ε') • 1).PosSemidef ∧ ((r + ε') • 1 - hess f y).PosSemidef := by
    obtain ⟨hyU, hyf⟩ := mem_sublevelOn_iff.mp hy
    have hyS₀ : y ∈ S₀ := mem_sublevelOn_iff.mpr
      ⟨hyU, hyf.trans (mem_sublevelOn_iff.mp (hdec₀.1 T hT_pos.le)).2⟩
    exact psd_sandwich_of_entry_bound hε'_pos
      (isHermitian_hessianMat (hf.contDiffAt (hU.mem_nhds hyU)))
      (hball (hsub_ball y hyS₀ (hyf.trans_lt hfT_lt))).2
  have hdecT := (prop_exp_decay_rate_gen hU hf hxStar hmin hmr (hconvS _) hHT
    (hflow.shift_init hT_pos.le)).2
  refine ⟨f (x T) * exp (2 * (r + ε') * T), f (x T) * exp (2 * (r - ε') * T), T, hT_pos,
    mul_pos hfT_pos (exp_pos _), mul_pos hfT_pos (exp_pos _), fun t ht ↦ ?_⟩
  have hdt := hdecT t ht; simp only [hfStar, sub_zero] at hdt
  have ht0 : 0 ≤ t := hT_pos.le.trans ht
  have hexp (a : ℝ) : f (x T) * exp (2 * a * T) * exp (-2 * a * t) =
      f (x T) * exp (-2 * a * (t - T)) := by rw [mul_assoc, ← exp_add]; congr 2; ring
  refine ⟨?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith))
      (mul_pos hfT_pos (exp_pos _)).le).trans ((hexp (r + ε')) ▸ hdt.1)
  · exact ((hexp (r - ε')) ▸ hdt.2).trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith))
        (mul_pos hfT_pos (exp_pos _)).le)

/-- Dual coordinates with identity-scaled Hessians and rates `2c` and `2 / c`. -/
theorem thm_optimally_conditioned_coordinates [NeZero n] {c : ℝ} (hc : 0 < c) (hq : q ∈ S[n])
    (hp₀ : p₀ ∈ S[n]) (hp₀q : p₀ ≠ q) :
    ∃ (A : Matrix (Fin n) (Fin n) ℝ) (b : 𝔼[n]),
      IsUnit A ∧ StrictConvexOn ℝ univ (psiAffine A b) ∧
      StrictConvexOn ℝ (etaDomainAffine A) (varphiAffine A b) ∧
      (∀ ηBar ∈ etaDomainAffine A,
        IsGreatest (Set.range fun ϑBar ↦ ⟪ηBar, ϑBar⟫_ℝ - psiAffine A b ϑBar)
          (varphiAffine A b ηBar)) ∧
      (∀ p ∈ S[n], ∇ (psiAffine A b) (phiEAffine A b p) = phiMAffine A p ∧
        ∇ (varphiAffine A b) (phiMAffine A p) = phiEAffine A b p) ∧
      hess (lossLqEtaAffine A q) (phiMAffine A q) = c • 1 ∧
      (hess (lossLqThetaAffine A b q) (phiEAffine A b q))⁻¹ = c • 1 ∧
      (∃ ηBar₀, IsGradFlowOn (lossLqEtaAffine A q) (etaDomainAffine A) 0 (phiMAffine A p₀) ηBar₀ ∧
        ∀ ηBar, IsGradFlowOn (lossLqEtaAffine A q) (etaDomainAffine A) 0 (phiMAffine A p₀) ηBar →
          EqOn ηBar ηBar₀ (Ici 0)) ∧
      (∃ θBar₀, IsGradFlowOn (lossLqThetaAffine A b q) univ 0 (phiEAffine A b p₀) θBar₀ ∧
        ∀ θBar, IsGradFlowOn (lossLqThetaAffine A b q) univ 0 (phiEAffine A b p₀) θBar →
          EqOn θBar θBar₀ (Ici 0)) ∧
      ∀ ηBar θBar,
        IsGradFlowOn (lossLqEtaAffine A q) (etaDomainAffine A) 0 (phiMAffine A p₀) ηBar →
        IsGradFlowOn (lossLqThetaAffine A b q) univ 0 (phiEAffine A b p₀) θBar →
        ∀ ε > 0, ∃ c₁ c₂ c₃ c₄ T : ℝ,
          0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₄ ∧ 0 < T ∧ ∀ t ≥ T,
            (c₁ * exp (-2 * (c + ε) * t) ≤ lossLqEtaAffine A q (ηBar t) ∧
              lossLqEtaAffine A q (ηBar t) ≤ c₂ * exp (-2 * (c - ε) * t)) ∧
            (c₃ * exp (-2 * (1 / c + ε) * t) ≤ lossLqThetaAffine A b q (θBar t) ∧
              lossLqThetaAffine A b q (θBar t) ≤ c₄ * exp (-2 * (1 / c - ε) * t)) := by
  let A := optAffineMatrix c q
  have hA : IsUnit A := isUnit_optAffineMatrix hc q
  obtain ⟨hHθ, hHη, hHθ_inv⟩ := hessianMat_optAffineMatrix hc hq
  refine ⟨A, 0, hA, strictConvexOn_psiAffine hA 0, strictConvexOn_varphiAffine hA 0,
    fun _ h ↦ varphiAffine_eq_max_legendre hA 0 h,
    fun p hp ↦ ⟨gradient_psiAffine_phiEAffine hA 0 hp, gradient_varphiAffine_phiMAffine hA 0 hp⟩,
    hHη, hHθ_inv, ⟨_, etaAffineGradFlow_isGradFlowOn hA hq hp₀⟩,
    ⟨_, thetaAffineGradFlow_isGradFlowOn hA 0 hq⟩, fun ηBar θBar hηBar hθBar ε hε ↦ ?_⟩
  have hpd_η (y : 𝔼[n]) (hy : y ∈ etaDomainAffine A) : (hess (lossLqEtaAffine A q) y).PosDef := by
    rw [hessianMat_lossLqEtaAffine hA hq hy, show (A⁻¹)ᵀ = star A⁻¹ by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]]
    exact (isUnit_inv hA).posDef_star_right_conjugate_iff.mpr
      (posDef_hessianMat_lossLqEta hq ((mem_etaDomainAffine_iff hA).mp hy))
  have hpd_θ (y : 𝔼[n]) (_ : y ∈ (univ : Set 𝔼[n])) :
      (hess (lossLqThetaAffine A 0 q) y).PosDef := by
    rw [hessianMat_lossLqThetaAffine A 0 hq, show Aᵀ = star A by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]]
    exact hA.posDef_star_left_conjugate_iff.mpr (posDef_hessianMat_psi _)
  have hconv_η : ConvexOn ℝ (etaDomainAffine A) (lossLqEtaAffine A q) :=
    (strictConvexOn_of_posDef_hessianMat (isOpen_etaDomainAffine hA) (convex_etaDomainAffine A)
      ((contDiffOn_lossLqEtaAffine hA hq).of_le (by norm_num)) hpd_η).convexOn
  have hconv_θ : ConvexOn ℝ univ (lossLqThetaAffine A 0 q) :=
    (strictConvexOn_univ_of_posDef_hessianMat
      ((contDiff_lossLqThetaAffine A 0 hq).of_le (by norm_num)) fun y ↦ hpd_θ y trivial).convexOn
  have hpos_η (y : 𝔼[n]) (hy : y ∈ etaDomainAffine A) (hne : y ≠ phiMAffine A q) :
      0 < lossLqEtaAffine A q y :=
    simplexKL_pos_of_ne hq (phiMAffineInv_mem_openSimplex hA hy) fun heq ↦
      hne (by rw [← phiMAffine_phiMAffineInv hA y, ← heq])
  have hpos_θ (y : 𝔼[n]) (_ : y ∈ (univ : Set 𝔼[n])) (hne : y ≠ phiEAffine A 0 q) :
      0 < lossLqThetaAffine A 0 q y :=
    simplexKL_pos_of_ne hq (phiEAffineInv_mem_openSimplex A 0 y) fun heq ↦
      hne (by rw [← phiEAffine_phiEAffineInv hA 0 y, ← heq])
  have hp₀_η : 0 < lossLqEtaAffine A q (phiMAffine A p₀) :=
    hpos_η _ (phiMAffine_mem_etaDomainAffine A hp₀) fun h ↦
      hp₀q (by rw [← phiMAffineInv_phiMAffine hA hp₀, h, phiMAffineInv_phiMAffine hA hq])
  have hp₀_θ : 0 < lossLqThetaAffine A 0 q (phiEAffine A 0 p₀) :=
    hpos_θ _ trivial fun h ↦
      hp₀q (by rw [← phiEAffineInv_phiEAffine hA 0 hp₀, h, phiEAffineInv_phiEAffine hA 0 hq])
  obtain ⟨c₁, c₂, T₁, hT₁, hc₁, hc₂, hb₁⟩ := asymp_decay_of_hessian_eq_smul
    (isOpen_etaDomainAffine hA) ((contDiffOn_lossLqEtaAffine hA hq).of_le (by norm_num)) hconv_η
    (isCompact_sublevelOn_lossLqEtaAffine hA hq) hpd_η (phiMAffine_mem_etaDomainAffine A hq)
    (by rw [lossLqEtaAffine_apply, phiMAffineInv_phiMAffine hA hq, simplexKL_self hq]) hpos_η hc
    hHη (phiMAffine_mem_etaDomainAffine A hp₀) hp₀_η hηBar hε
  obtain ⟨c₃, c₄, T₂, hT₂, hc₃, hc₄, hb₂⟩ := asymp_decay_of_hessian_eq_smul isOpen_univ
    ((contDiff_lossLqThetaAffine A 0 hq).contDiffOn.of_le (by norm_num)) hconv_θ
    (isCompact_sublevelOn_lossLqThetaAffine hA 0 hq) hpd_θ (mem_univ _)
    (by rw [lossLqThetaAffine_apply, phiEAffineInv_phiEAffine hA 0 hq, simplexKL_self hq]) hpos_θ
    (one_div_pos.mpr hc) hHθ (mem_univ _) hp₀_θ hθBar hε
  exact ⟨c₁, c₂, c₃, c₄, max T₁ T₂, hc₁, hc₂, hc₃, hc₄, lt_of_lt_of_le hT₁ (le_max_left _ _),
    fun t ht ↦ ⟨hb₁ t ((le_max_left _ _).trans ht), hb₂ t ((le_max_right _ _).trans ht)⟩⟩

/-- Unit-conditioning specialization (`c = 1`): there exist dual coordinates in which both primal
and dual Euclidean gradient flows match the natural-gradient convergence rate `2`. -/
theorem thm_optimally_conditioned_coordinates_unit [NeZero n] (hq : q ∈ S[n]) (hp₀ : p₀ ∈ S[n])
    (hp₀q : p₀ ≠ q) :
    ∃ (A : Matrix (Fin n) (Fin n) ℝ) (b : 𝔼[n]),
      IsUnit A ∧ hess (lossLqEtaAffine A q) (phiMAffine A q) = 1 ∧
      (hess (lossLqThetaAffine A b q) (phiEAffine A b q))⁻¹ = 1 ∧
      ∀ ε > 0, ∃ c₁ c₂ c₃ c₄ T : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₄ ∧ 0 < T ∧ ∀ t ≥ T,
        (c₁ * exp (-2 * (1 + ε) * t) ≤ lossLqEtaAffine A q (etaAffineGradFlow A q p₀ t) ∧
          lossLqEtaAffine A q (etaAffineGradFlow A q p₀ t) ≤ c₂ * exp (-2 * (1 - ε) * t)) ∧
        (c₃ * exp (-2 * (1 + ε) * t) ≤ lossLqThetaAffine A b q (thetaAffineGradFlow A b q p₀ t) ∧
          lossLqThetaAffine A b q (thetaAffineGradFlow A b q p₀ t) ≤
            c₄ * exp (-2 * (1 - ε) * t)) := by
  obtain ⟨A, b, hA, _, _, _, _, hHη, hHθ, _, _, hrate⟩ :=
    thm_optimally_conditioned_coordinates one_pos hq hp₀ hp₀q
  refine ⟨A, b, hA, by simpa using hHη, by simpa using hHθ, fun ε hε ↦ ?_⟩
  simpa [one_div_one] using hrate (etaAffineGradFlow A q p₀) (thetaAffineGradFlow A b q p₀)
    (etaAffineGradFlow_isGradFlowOn hA hq hp₀).1 (thetaAffineGradFlow_isGradFlowOn hA b hq).1 ε hε

end Papers.arxiv_2504_19259
