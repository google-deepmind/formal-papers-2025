module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Magueresse, Santiago Badia, "A
   convergence framework for energy minimisation of linear self-adjoint elliptic PDEs in
   nonlinear approximation spaces", arXiv:2508.17687 (v2), https://arxiv.org/abs/2508.17687v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2508_17687.SettingAndAlgorithm
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Matrix.Normed
import TauCeti.Analysis.Calculus.Bilinear
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Matrix.EuclideanLin
/-!
# Sufficient Conditions for Energy Regularity, Reduced Regularity, and Directional Convexity

Formalization of `arXiv:2508.17687v2` (§4.4, `4.convergence.tex` lines 313–418; `7.proofs.tex`
lines 141–245): basis-sum bounds and nonlinear derivatives, Lemma 6 and `3 + 4b => 4a`, Lemma 7
and `ν`-Hölder regularity of `∇K^red`, and Lemma 8 with curvature
dominance on Bregman basins. All results hold under standard Lean axioms; `maxConditionBound`
squares `basisSupNorm ϕ X` (see `Papers/arxiv_2508_17687/README.md`).
-/
public section
noncomputable section
namespace Papers.arxiv_2508_17687
open Filter Matrix Optimization Set
open scoped InnerProductSpace Topology

/-! ### Basis-sum Cauchy–Schwarz, triangle bounds, and derivative formulas -/
section BasisAndDerivatives
variable {U XAmb : Type*} {nL nNL : ℕ}
private lemma sqrt_sum_norm_add_sq_le {ι : Type*} [Fintype ι] [SeminormedAddCommGroup U]
    (f g : ι → U) : Real.sqrt (∑ i : ι, ‖f i + g i‖ ^ 2) ≤
      Real.sqrt (∑ i : ι, ‖f i‖ ^ 2) + Real.sqrt (∑ i : ι, ‖g i‖ ^ 2) := by
  have h1 : ∑ i : ι, ‖f i + g i‖ ^ 2 ≤ ∑ i : ι, (‖f i‖ + ‖g i‖) ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
  have hprod : ∑ i : ι, ‖f i‖ * ‖g i‖ ≤
      Real.sqrt (∑ i : ι, ‖f i‖ ^ 2) * Real.sqrt (∑ i : ι, ‖g i‖ ^ 2) := by
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _)
  have hexp : ∑ i : ι, (‖f i‖ + ‖g i‖) ^ 2 =
      ∑ i : ι, ‖f i‖ ^ 2 + 2 * ∑ i : ι, ‖f i‖ * ‖g i‖ + ∑ i : ι, ‖g i‖ ^ 2 := by
    simp only [add_sq, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]; linarith only [h1, hprod, hexp]
private lemma norm_toLp_of_abs_le {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) {c : ℝ}
    (hc : 0 ≤ c) (f : ι → ℝ) (hf : ∀ i, |x i| ≤ c * f i) :
    ‖x‖ ≤ c * Real.sqrt (∑ i : ι, f i ^ 2) := by
  have hsq : ‖x‖ ^ 2 ≤ (c * Real.sqrt (∑ i : ι, f i ^ 2)) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ by
      simpa only [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg (x i)) (hf i) 2
  exact (abs_of_nonneg (norm_nonneg x)) ▸
    (abs_of_nonneg (mul_nonneg hc (Real.sqrt_nonneg _))) ▸ sq_le_sq.mp hsq
private lemma norm_toLp_dual_of_bounds {ι : Type*} [Fintype ι] [NormedAddCommGroup U]
    [NormedSpace ℝ U] (ℓ : StrongDual ℝ U) {ψ : ι → U} {Bψ : ℝ}
    (hψ : Real.sqrt (∑ i : ι, ‖ψ i‖ ^ 2) ≤ Bψ) : ‖WithLp.toLp 2 fun i ↦ ℓ (ψ i)‖ ≤ ‖ℓ‖ * Bψ :=
  (norm_toLp_of_abs_le _ (norm_nonneg ℓ) (fun i ↦ ‖ψ i‖) fun i ↦ by
    simpa only [Real.norm_eq_abs] using ℓ.le_opNorm (ψ i)).trans
    (mul_le_mul_of_nonneg_left hψ (norm_nonneg ℓ))
private lemma norm_toLp_bilin_of_bounds {ι : Type*} [Fintype ι] [NormedAddCommGroup U]
    [NormedSpace ℝ U] (a : U →L[ℝ] U →L[ℝ] ℝ) {u : U} {ψ : ι → U} {Bu Bψ : ℝ}
    (hu : ‖u‖ ≤ Bu) (hψ : Real.sqrt (∑ i : ι, ‖ψ i‖ ^ 2) ≤ Bψ) :
    ‖WithLp.toLp 2 fun i ↦ a u (ψ i)‖ ≤ ‖a‖ * Bu * Bψ := by
  have h := norm_toLp_of_abs_le (WithLp.toLp 2 fun i ↦ a u (ψ i)) (mul_nonneg (norm_nonneg a)
    (norm_nonneg u)) (fun i ↦ ‖ψ i‖) fun i ↦ by
      simpa only [Real.norm_eq_abs] using a.le_opNorm₂ u (ψ i)
  refine h.trans ?_; simp only [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hu hψ (Real.sqrt_nonneg _)
    ((norm_nonneg u).trans hu)) (norm_nonneg a)
private lemma basisNorm_add_le [SeminormedAddCommGroup U] (φ₁ φ₂ : Fin nL → U) :
    basisNorm (fun k ↦ φ₁ k + φ₂ k) ≤ basisNorm φ₁ + basisNorm φ₂ := by
  simpa only [basisNorm_def] using sqrt_sum_norm_add_sq_le φ₁ φ₂
private lemma basisMatrixNorm_add_le [SeminormedAddCommGroup U] (M₁ M₂ : Fin nNL → Fin nL → U) :
    basisMatrixNorm (fun i k ↦ M₁ i k + M₂ i k) ≤ basisMatrixNorm M₁ + basisMatrixNorm M₂ := by
  simp only [basisMatrixNorm_def, ← Fintype.sum_prod_type']
  exact sqrt_sum_norm_add_sq_le (fun p : Fin nNL × Fin nL ↦ M₁ p.1 p.2) (fun p ↦ M₂ p.1 p.2)
private lemma basisSupNorm_nonneg [SeminormedAddCommGroup U] {ϕ : XAmb → Fin nL → U}
    {X : Set XAmb} : 0 ≤ basisSupNorm ϕ X := by
  rw [basisSupNorm_def]; exact Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ basisNorm_nonneg _
private lemma basisJacSupNorm_nonneg [NormedAddCommGroup U] [NormedSpace ℝ U]
    {ϕ : EuclideanSpace ℝ (Fin nNL) → Fin nL → U} {X : Set (EuclideanSpace ℝ (Fin nNL))} :
    0 ≤ basisJacSupNorm ϕ X := by
  rw [basisJacSupNorm_def]; exact Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ basisMatrixNorm_nonneg _
/-- Cauchy–Schwarz upper bound `‖R(w, ξ)‖_U ≤ ‖w‖_2 * ‖ϕ(ξ)‖_{U, 2}`. -/
theorem norm_realisation_le_norm_mul_basisNorm [NormedAddCommGroup U] [NormedSpace ℝ U]
    (ϕ : XAmb → Fin nL → U) (w : EuclideanSpace ℝ (Fin nL)) (ξ : XAmb) :
    ‖realisation ϕ w ξ‖ ≤ ‖w‖ * basisNorm (ϕ ξ) := by
  rw [realisation_def, basisNorm_def]
  have htri : ‖∑ k : Fin nL, w k • ϕ ξ k‖ ≤ ∑ k : Fin nL, ‖w k‖ * ‖ϕ ξ k‖ :=
    (norm_sum_le _ _).trans <| Finset.sum_le_sum fun k _ ↦ by rw [norm_smul]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k ↦ ‖w k‖) (fun k ↦ ‖ϕ ξ k‖)
  rw [show ∑ k : Fin nL, ‖w k‖ ^ 2 = ‖w‖ ^ 2 by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]] at hcs
  refine htri.trans ?_; rw [← Real.sqrt_sq (norm_nonneg w), ← Real.sqrt_mul (sq_nonneg ‖w‖)]
  exact Real.le_sqrt_of_sq_le hcs
/-- Cauchy–Schwarz difference bound `‖R(w, ξ) - R(w, η)‖_U ≤ ‖w‖_2 * ‖ϕ(ξ) - ϕ(η)‖_{U, 2}`. -/
theorem norm_realisation_sub_le [NormedAddCommGroup U] [NormedSpace ℝ U] (ϕ : XAmb → Fin nL → U)
    (w : EuclideanSpace ℝ (Fin nL)) (ξ η : XAmb) :
    ‖realisation ϕ w ξ - realisation ϕ w η‖ ≤ ‖w‖ * basisNorm (fun k ↦ ϕ ξ k - ϕ η k) := by
  rw [show realisation ϕ w ξ - realisation ϕ w η = realisation (fun (_ : Unit) k ↦
    ϕ ξ k - ϕ η k) w () by simp only [realisation_def, ← Finset.sum_sub_distrib, smul_sub]]
  exact norm_realisation_le_norm_mul_basisNorm (fun (_ : Unit) k ↦ ϕ ξ k - ϕ η k) w ()
private lemma norm_realisation_le_of_bounds [NormedAddCommGroup U] [NormedSpace ℝ U]
    (ϕ : XAmb → Fin nL → U) {w : EuclideanSpace ℝ (Fin nL)} {ξ : XAmb} {Bw Bφ : ℝ}
    (hw : ‖w‖ ≤ Bw) (hφ : basisNorm (ϕ ξ) ≤ Bφ) : ‖realisation ϕ w ξ‖ ≤ Bw * Bφ :=
  (norm_realisation_le_norm_mul_basisNorm ϕ w ξ).trans
    (mul_le_mul hw hφ (basisNorm_nonneg _) ((norm_nonneg w).trans hw))
private lemma hasFDerivAt_dirichletEnergy [NormedAddCommGroup U] [NormedSpace ℝ U]
    {a : U →L[ℝ] U →L[ℝ] ℝ} (ha_symm : ∀ x y : U, a x y = a y x) (ℓ : StrongDual ℝ U)
    (u₀ : U) : HasFDerivAt (a.dirichletEnergy ℓ) (a u₀ - ℓ) u₀ := by
  have haa : HasFDerivAt (fun u ↦ a u u) ((a u₀).comp (ContinuousLinearMap.id ℝ U) + a.flip u₀)
    u₀ := by simpa using (a.hasFDerivAt (x := u₀)).clm_apply (hasFDerivAt_id (𝕜 := ℝ) u₀)
  rw [show a.dirichletEnergy ℓ = fun u ↦ (1 / 2 : ℝ) * a u u - ℓ u from
    funext fun u ↦ ContinuousLinearMap.dirichletEnergy_def a ℓ u]
  refine ((haa.const_mul (1 / 2 : ℝ)).sub (ℓ.hasFDerivAt (x := u₀))).congr_fderiv
    (ContinuousLinearMap.ext fun h ↦ ?_)
  simp only [sub_apply, smul_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
  linarith [ha_symm h u₀]
/-- Fréchet derivative of `η ↦ K(w, η)` at `ξ` when each `ϕ_k` is differentiable into `U`. -/
theorem hasFDerivAt_discreteEnergy_nonlinear_of_differentiableAt [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [NormedAddCommGroup XAmb] [NormedSpace ℝ XAmb]
    {a : U →L[ℝ] U →L[ℝ] ℝ} (ha_symm : ∀ x y : U, a x y = a y x) (ℓ : StrongDual ℝ U)
    {ϕ : XAmb → Fin nL → U} (w : EuclideanSpace ℝ (Fin nL)) {ξ : XAmb}
    (hϕ : ∀ k : Fin nL, DifferentiableAt ℝ (fun η ↦ ϕ η k) ξ) :
    HasFDerivAt (discreteEnergy a ℓ ϕ w) ((a (realisation ϕ w ξ) - ℓ).comp
      (∑ k : Fin nL, w k • fderiv ℝ (fun η ↦ ϕ η k) ξ)) ξ := by
  have hR : HasFDerivAt (fun η ↦ realisation ϕ w η)
      (∑ k : Fin nL, w k • fderiv ℝ (fun η ↦ ϕ η k) ξ) ξ := by
    rw [show (fun η ↦ realisation ϕ w η) = fun η ↦ ∑ k : Fin nL, w k • ϕ η k from
      funext fun η ↦ realisation_def ϕ w η]
    exact HasFDerivAt.fun_sum fun k _ ↦ (hϕ k).hasFDerivAt.const_smul (w k)
  rw [show discreteEnergy a ℓ ϕ w = fun η ↦ a.dirichletEnergy ℓ (realisation ϕ w η) from
    funext fun η ↦ discreteEnergy_def a ℓ ϕ w η]
  exact (hasFDerivAt_dirichletEnergy ha_symm ℓ (realisation ϕ w ξ)).comp ξ hR
/-- Differentiability of `η ↦ K(w, η)` at `ξ` when each `ϕ_k` is differentiable into `U`. -/
theorem differentiableAt_discreteEnergy_nonlinear_of_differentiableAt [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [NormedAddCommGroup XAmb] [NormedSpace ℝ XAmb]
    {a : U →L[ℝ] U →L[ℝ] ℝ} (ha_symm : ∀ x y : U, a x y = a y x) (ℓ : StrongDual ℝ U)
    {ϕ : XAmb → Fin nL → U} (w : EuclideanSpace ℝ (Fin nL)) {ξ : XAmb}
    (hϕ : ∀ k : Fin nL, DifferentiableAt ℝ (fun η ↦ ϕ η k) ξ) :
    DifferentiableAt ℝ (discreteEnergy a ℓ ϕ w) ξ :=
  (hasFDerivAt_discreteEnergy_nonlinear_of_differentiableAt ha_symm ℓ w hϕ).differentiableAt
/-- Partial derivative formula for `∂_i K(w, ξ)` on `XAmb = EuclideanSpace ℝ (Fin nNL)`. -/
theorem fderiv_discreteEnergy_nonlinear_apply_single [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {a : U →L[ℝ] U →L[ℝ] ℝ} (ha_symm : ∀ x y : U, a x y = a y x) (ℓ : StrongDual ℝ U)
    {ϕ : EuclideanSpace ℝ (Fin nNL) → Fin nL → U} (w : EuclideanSpace ℝ (Fin nL))
    {ξ : EuclideanSpace ℝ (Fin nNL)} (hϕ : ∀ k : Fin nL, DifferentiableAt ℝ (fun η ↦ ϕ η k) ξ)
    (i : Fin nNL) : fderiv ℝ (discreteEnergy a ℓ ϕ w) ξ (EuclideanSpace.single i 1) =
      a (realisation ϕ w ξ) (∑ k : Fin nL, w k • basisPartial ϕ ξ i k) -
        ℓ (∑ k : Fin nL, w k • basisPartial ϕ ξ i k) := by
  rw [(hasFDerivAt_discreteEnergy_nonlinear_of_differentiableAt ha_symm ℓ w hϕ).fderiv]
  simp [basisPartial_def]
end BasisAndDerivatives

/-! ### Lemma 6: Energy gradient regularity -/
section Lemma6RegularityEnergy
private lemma sum_sub_add_sum_add_sub {U : Type*} {nL : ℕ} [AddCommGroup U] [Module ℝ U]
    (v w : EuclideanSpace ℝ (Fin nL)) (f₁ f₂ : Fin nL → U) :
    realisation (fun (_ : Unit) k ↦ f₁ k + f₂ k) (v - w) () +
        realisation (fun (_ : Unit) k ↦ f₁ k - f₂ k) (v + w) () =
      2 • (realisation (fun (_ : Unit) k ↦ f₁ k) v () -
        realisation (fun (_ : Unit) k ↦ f₂ k) w ()) := by
  simp only [realisation_def, PiLp.sub_apply, PiLp.add_apply, two_smul,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by simp only [sub_smul, add_smul, smul_add, smul_sub]; abel
private lemma norm_realisation_add_le_two_mul_max {U XAmb : Type*} {nL : ℕ}
    [NormedAddCommGroup U] [NormedSpace ℝ U] (ϕ : XAmb → Fin nL → U)
    (v w : EuclideanSpace ℝ (Fin nL)) (ξ η : XAmb) : ‖realisation ϕ v ξ + realisation ϕ w η‖ ≤
      2 * max ‖v‖ ‖w‖ * max (basisNorm (ϕ ξ)) (basisNorm (ϕ η)) := by
  have hv := norm_realisation_le_of_bounds ϕ (le_max_left ‖v‖ ‖w‖)
    (le_max_left (basisNorm (ϕ ξ)) (basisNorm (ϕ η)))
  have hw := norm_realisation_le_of_bounds ϕ (le_max_right ‖v‖ ‖w‖)
    (le_max_right (basisNorm (ϕ ξ)) (basisNorm (ϕ η)))
  linarith only [hv, hw, norm_add_le (realisation ϕ v ξ) (realisation ϕ w η)]
private lemma sqrt_sum_realisation_sq_le {U : Type*} {nL nNL : ℕ} [NormedAddCommGroup U]
    [NormedSpace ℝ U] (M : Fin nNL → Fin nL → U) {z : EuclideanSpace ℝ (Fin nL)} {Bz BM : ℝ}
    (hz : ‖z‖ ≤ Bz) (hM : basisMatrixNorm M ≤ BM) :
    Real.sqrt (∑ i : Fin nNL, ‖realisation (fun _ k ↦ M i k) z ()‖ ^ 2) ≤ Bz * BM := by
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg ((norm_nonneg z).trans hz)
    ((basisMatrixNorm_nonneg M).trans hM), ?_⟩
  calc ∑ i : Fin nNL, ‖realisation (fun _ k ↦ M i k) z ()‖ ^ 2
      ≤ ∑ i : Fin nNL, (‖z‖ * basisNorm (M i)) ^ 2 := Finset.sum_le_sum fun i _ ↦
        pow_le_pow_left₀ (norm_nonneg _) (norm_realisation_le_norm_mul_basisNorm _ z ()) 2
    _ = ‖z‖ ^ 2 * basisMatrixNorm M ^ 2 := by
        simp only [mul_pow, basisNorm_sq, basisMatrixNorm_sq, Finset.mul_sum]
    _ ≤ (Bz * BM) ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg z)
          (basisMatrixNorm_nonneg M)) (mul_le_mul hz hM (basisMatrixNorm_nonneg M)
            ((norm_nonneg z).trans hz)) 2
variable {U : Type*} {nL : ℕ} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {a : U →L[ℝ] U →L[ℝ] ℝ} (ha_symm : ∀ x y : U, a x y = a y x) (ℓ : StrongDual ℝ U)
include ha_symm ℓ
/-- Lemma 6, part 1 (`4.convergence.tex` lines 339–340): continuity bound on `∇_W K(v, ξ) -
∇_W K(w, η)` in `(v, ξ)` and `(w, η)`. -/
theorem norm_fderiv_discreteEnergy_linear_sub_le {XAmb : Type*} (ϕ : XAmb → Fin nL → U)
    (v w : EuclideanSpace ℝ (Fin nL)) (ξ η : XAmb) :
    ‖fderiv ℝ (fun z ↦ discreteEnergy a ℓ ϕ z ξ) v -
        fderiv ℝ (fun z ↦ discreteEnergy a ℓ ϕ z η) w‖ ≤
      ‖a‖ * max (basisNorm (ϕ ξ)) (basisNorm (ϕ η)) ^ 2 * ‖v - w‖ +
        (2 * ‖a‖ * max ‖v‖ ‖w‖ * max (basisNorm (ϕ ξ)) (basisNorm (ϕ η)) + ‖ℓ‖) *
          basisNorm (fun k ↦ ϕ ξ k - ϕ η k) := by
  rw [fderiv_discreteEnergy_linear ha_symm, fderiv_discreteEnergy_linear ha_symm, ← map_sub,
    LinearIsometryEquiv.norm_map]
  set Mϕ := max (basisNorm (ϕ ξ)) (basisNorm (ϕ η)); set MW := max ‖v‖ ‖w‖
  let ϕP : Unit → Fin nL → U := fun _ k ↦ ϕ ξ k + ϕ η k
  let ϕM : Unit → Fin nL → U := fun _ k ↦ ϕ ξ k - ϕ η k
  let d₁ := WithLp.toLp 2 fun i ↦ a (realisation ϕP (v - w) ()) (ϕP () i)
  let d₂ := WithLp.toLp 2 fun i ↦ a (realisation ϕM (v + w) ()) (ϕP () i)
  let d₃ := WithLp.toLp 2 fun i ↦ a (realisation ϕ v ξ + realisation ϕ w η) (ϕM () i)
  let d₄ := WithLp.toLp 2 fun i ↦ ℓ (ϕM () i)
  have hdecomp : (stiffnessCLM a ϕ ξ v - loadVec ℓ ϕ ξ) - (stiffnessCLM a ϕ η w - loadVec ℓ ϕ η) =
      (1 / 4 : ℝ) • (d₁ + d₂) + (1 / 2 : ℝ) • d₃ - d₄ := by
    ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      stiffnessCLM_apply_coord, loadVec_apply, d₁, d₂, d₃, d₄, ϕP, ϕM]
    have hRp : realisation ϕP (v - w) () + realisation ϕM (v + w) () =
        2 • (realisation ϕ v ξ - realisation ϕ w η) := by
      simpa only [realisation_def] using sum_sub_add_sum_add_sub v w (ϕ ξ) (ϕ η)
    have hbil : a (realisation ϕP (v - w) ()) (ϕ ξ i + ϕ η i) +
        a (realisation ϕM (v + w) ()) (ϕ ξ i + ϕ η i) =
        2 * a (realisation ϕ v ξ - realisation ϕ w η) (ϕ ξ i + ϕ η i) := by
      rw [← add_apply, ← map_add a, hRp, map_nsmul, smul_apply, nsmul_eq_mul]; norm_num
    have hsub1 : a (realisation ϕ v ξ) (ϕ ξ i) - a (realisation ϕ w η) (ϕ η i) =
        (1 / 2 : ℝ) * a (realisation ϕ v ξ - realisation ϕ w η) (ϕ ξ i + ϕ η i) +
          (1 / 2 : ℝ) * a (realisation ϕ v ξ + realisation ϕ w η) (ϕ ξ i - ϕ η i) := by
      simp only [map_sub, map_add, sub_apply, add_apply]; ring
    rw [map_sub (f := ℓ)]; linarith only [hbil, hsub1]
  have hϕP : basisNorm (ϕP ()) ≤ 2 * Mϕ := (basisNorm_add_le (ϕ ξ) (ϕ η)).trans
    ((add_le_add (le_max_left _ _) (le_max_right _ _)).trans_eq (two_mul Mϕ).symm)
  have hvw : ‖v + w‖ ≤ 2 * MW := (norm_add_le v w).trans
    ((add_le_add (le_max_left _ _) (le_max_right _ _)).trans_eq (two_mul MW).symm)
  have hd₁ : ‖d₁‖ ≤ 4 * ‖a‖ * Mϕ ^ 2 * ‖v - w‖ := (norm_toLp_bilin_of_bounds a
    (norm_realisation_le_of_bounds ϕP le_rfl hϕP) ((basisNorm_def _).symm.trans_le hϕP)).trans_eq
    (by ring)
  have hd₂ : ‖d₂‖ ≤ 4 * ‖a‖ * MW * Mϕ * basisNorm (ϕM ()) := (norm_toLp_bilin_of_bounds a
    (norm_realisation_le_of_bounds ϕM hvw le_rfl) ((basisNorm_def _).symm.trans_le hϕP)).trans_eq
    (by ring)
  have hd₃ : ‖d₃‖ ≤ 2 * ‖a‖ * MW * Mϕ * basisNorm (ϕM ()) := (norm_toLp_bilin_of_bounds a
    (norm_realisation_add_le_two_mul_max ϕ v w ξ η) (basisNorm_def _).symm.le).trans_eq (by ring)
  have hd₄ : ‖d₄‖ ≤ ‖ℓ‖ * basisNorm (ϕM ()) :=
    norm_toLp_dual_of_bounds ℓ (basisNorm_def _).symm.le
  have htri : ‖(1 / 4 : ℝ) • (d₁ + d₂) + (1 / 2 : ℝ) • d₃ - d₄‖ ≤
      (1 / 4 : ℝ) * (‖d₁‖ + ‖d₂‖) + (1 / 2 : ℝ) * ‖d₃‖ + ‖d₄‖ := by
    have h1 := norm_sub_le ((1 / 4 : ℝ) • (d₁ + d₂) + (1 / 2 : ℝ) • d₃) d₄
    have h2 := norm_add_le ((1 / 4 : ℝ) • (d₁ + d₂)) ((1 / 2 : ℝ) • d₃)
    have h3 := norm_add_le d₁ d₂
    simp only [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4),
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h1 h2; linarith only [h1, h2, h3]
  rw [hdecomp]; linarith only [htri, hd₁, hd₂, hd₃, hd₄]
section Lemma6Euclidean
variable {nNL : ℕ} {ϕ : EuclideanSpace ℝ (Fin nNL) → Fin nL → U}
/-- Lemma 6, part 2 (`4.convergence.tex` lines 344–351): continuity bound on `∇_X K(v, ξ) -
∇_X K(w, η)` in `(v, ξ)` and `(w, η)` under differentiability of `ϕ` into `U`. -/
theorem norm_fderiv_discreteEnergy_nonlinear_sub_le (v w : EuclideanSpace ℝ (Fin nL))
    {ξ η : EuclideanSpace ℝ (Fin nNL)} (hϕξ : ∀ k : Fin nL, DifferentiableAt ℝ (fun ζ ↦ ϕ ζ k) ξ)
    (hϕη : ∀ k : Fin nL, DifferentiableAt ℝ (fun ζ ↦ ϕ ζ k) η) :
    let Mϕ := max (basisNorm (ϕ ξ)) (basisNorm (ϕ η)); let MW := max ‖v‖ ‖w‖
    let MDϕ := max (basisMatrixNorm (basisPartial ϕ ξ)) (basisMatrixNorm (basisPartial ϕ η))
    ‖fderiv ℝ (discreteEnergy a ℓ ϕ v) ξ - fderiv ℝ (discreteEnergy a ℓ ϕ w) η‖ ≤
      (2 * ‖a‖ * MW * Mϕ + ‖ℓ‖) * MDϕ * ‖v - w‖ + ‖a‖ * MW ^ 2 * MDϕ *
        basisNorm (fun k ↦ ϕ ξ k - ϕ η k) + MW * (‖a‖ * MW * Mϕ + ‖ℓ‖) *
        basisMatrixNorm (fun i k ↦ basisPartial ϕ ξ i k - basisPartial ϕ η i k) := by
  dsimp only; set Mϕ := max (basisNorm (ϕ ξ)) (basisNorm (ϕ η)); set MW := max ‖v‖ ‖w‖
  set MDϕ := max (basisMatrixNorm (basisPartial ϕ ξ)) (basisMatrixNorm (basisPartial ϕ η))
  let F := fderiv ℝ (discreteEnergy a ℓ ϕ v) ξ - fderiv ℝ (discreteEnergy a ℓ ϕ w) η
  let x := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin nNL))).symm F
  have hFx : ‖F‖ = ‖x‖ :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin nNL))).symm.norm_map F).symm
  let ϕP : Unit → Fin nL → U := fun _ k ↦ ϕ ξ k + ϕ η k
  let ϕM : Unit → Fin nL → U := fun _ k ↦ ϕ ξ k - ϕ η k; let dφ := basisPartial ϕ
  let dP : Fin nNL → Fin nL → U := fun i k ↦ dφ ξ i k + dφ η i k
  let dM : Fin nNL → Fin nL → U := fun i k ↦ dφ ξ i k - dφ η i k
  let uSum := realisation ϕ v ξ + realisation ϕ w η
  let pξ (i : Fin nNL) := realisation (fun (_ : Unit) k ↦ dφ ξ i k) v ()
  let pη (i : Fin nNL) := realisation (fun (_ : Unit) k ↦ dφ η i k) w ()
  let rP (i : Fin nNL) := realisation (fun _ k ↦ dP i k) (v - w) ()
  let rM (i : Fin nNL) := realisation (fun _ k ↦ dM i k) (v + w) ()
  let x₁ := WithLp.toLp 2 fun i ↦ a uSum (rP i); let x₂ := WithLp.toLp 2 fun i ↦ a uSum (rM i)
  let x₃ := WithLp.toLp 2 fun i ↦ a (realisation ϕP (v - w) ()) (pξ i + pη i)
  let x₄ := WithLp.toLp 2 fun i ↦ a (realisation ϕM (v + w) ()) (pξ i + pη i)
  let x₅ := WithLp.toLp 2 fun i ↦ ℓ (rP i); let x₆ := WithLp.toLp 2 fun i ↦ ℓ (rM i)
  have hdecomp : x = (1 / 4 : ℝ) • (x₁ + x₂ + x₃ + x₄) - (1 / 2 : ℝ) • (x₅ + x₆) := by
    ext i
    have hxi : x i = F (EuclideanSpace.single i 1) := by
      have heq : ⟪x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = F (EuclideanSpace.single i 1) := by
        rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), LinearIsometryEquiv.apply_symm_apply]
      simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] using heq
    rw [hxi]; simp only [F, sub_apply, fderiv_discreteEnergy_nonlinear_apply_single ha_symm ℓ v hϕξ,
      fderiv_discreteEnergy_nonlinear_apply_single ha_symm ℓ w hϕη, PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, x₁, x₂, x₃, x₄, x₅, x₆]
    have hp_sum : rP i + rM i = 2 • (pξ i - pη i) := sum_sub_add_sum_add_sub v w (dφ ξ i) (dφ η i)
    have hu_sum : realisation ϕP (v - w) () + realisation ϕM (v + w) () =
        2 • (realisation ϕ v ξ - realisation ϕ w η) := by
      simpa only [realisation_def] using sum_sub_add_sum_add_sub v w (ϕ ξ) (ϕ η)
    have h12 : a uSum (rP i) + a uSum (rM i) = 2 * a uSum (pξ i - pη i) := by
      rw [← map_add, hp_sum, map_nsmul, nsmul_eq_mul]; norm_num
    have h34 : a (realisation ϕP (v - w) ()) (pξ i + pη i) +
        a (realisation ϕM (v + w) ()) (pξ i + pη i) =
        2 * a (realisation ϕ v ξ - realisation ϕ w η) (pξ i + pη i) := by
      rw [← add_apply, ← map_add a, hu_sum, map_nsmul, smul_apply, nsmul_eq_mul]; norm_num
    have h56 : ℓ (rP i) + ℓ (rM i) = 2 * (ℓ (pξ i) - ℓ (pη i)) := by
      rw [← map_add, hp_sum, map_nsmul, nsmul_eq_mul, map_sub]; norm_num
    have hbil : a (realisation ϕ v ξ) (pξ i) - a (realisation ϕ w η) (pη i) = (1 / 2 : ℝ) *
        a uSum (pξ i - pη i) + (1 / 2 : ℝ) * a (realisation ϕ v ξ - realisation ϕ w η)
        (pξ i + pη i) := by simp only [uSum, map_add, map_sub, add_apply, sub_apply]; ring
    rw [show ∑ k : Fin nL, v k • dφ ξ i k = pξ i by simp [pξ, realisation_def],
      show ∑ k : Fin nL, w k • dφ η i k = pη i by simp [pη, realisation_def]]
    linarith only [h12, h34, h56, hbil]
  have huSum : ‖uSum‖ ≤ 2 * MW * Mϕ := norm_realisation_add_le_two_mul_max ϕ v w ξ η
  have hvw : ‖v + w‖ ≤ 2 * MW := (norm_add_le v w).trans
    ((add_le_add (le_max_left _ _) (le_max_right _ _)).trans_eq (two_mul MW).symm)
  have hϕP : basisNorm (ϕP ()) ≤ 2 * Mϕ := (basisNorm_add_le (ϕ ξ) (ϕ η)).trans
    ((add_le_add (le_max_left _ _) (le_max_right _ _)).trans_eq (two_mul Mϕ).symm)
  have hdP : basisMatrixNorm dP ≤ 2 * MDϕ := (basisMatrixNorm_add_le (dφ ξ) (dφ η)).trans
    ((add_le_add (le_max_left _ _) (le_max_right _ _)).trans_eq (two_mul MDϕ).symm)
  have hsum_p : Real.sqrt (∑ i : Fin nNL, ‖pξ i + pη i‖ ^ 2) ≤ 2 * MW * MDϕ := by
    have h1 : Real.sqrt (∑ i : Fin nNL, ‖pξ i‖ ^ 2) ≤ MW * MDϕ :=
      sqrt_sum_realisation_sq_le (dφ ξ) (le_max_left ‖v‖ ‖w‖)
        (le_max_left (basisMatrixNorm (dφ ξ)) (basisMatrixNorm (dφ η)))
    have h2 : Real.sqrt (∑ i : Fin nNL, ‖pη i‖ ^ 2) ≤ MW * MDϕ :=
      sqrt_sum_realisation_sq_le (dφ η) (le_max_right ‖v‖ ‖w‖)
        (le_max_right (basisMatrixNorm (dφ ξ)) (basisMatrixNorm (dφ η)))
    linarith only [h1, h2, sqrt_sum_norm_add_sq_le pξ pη]
  have hx₁ : ‖x₁‖ ≤ 4 * ‖a‖ * MW * Mϕ * MDϕ * ‖v - w‖ :=
    (norm_toLp_bilin_of_bounds a huSum (sqrt_sum_realisation_sq_le dP le_rfl hdP)).trans_eq
      (by ring)
  have hx₂ : ‖x₂‖ ≤ 4 * ‖a‖ * MW ^ 2 * Mϕ * basisMatrixNorm dM :=
    (norm_toLp_bilin_of_bounds a huSum (sqrt_sum_realisation_sq_le dM hvw le_rfl)).trans_eq
      (by ring)
  have hx₃ : ‖x₃‖ ≤ 4 * ‖a‖ * MW * Mϕ * MDϕ * ‖v - w‖ :=
    (norm_toLp_bilin_of_bounds a (norm_realisation_le_of_bounds ϕP le_rfl hϕP) hsum_p).trans_eq
      (by ring)
  have hx₄ : ‖x₄‖ ≤ 4 * ‖a‖ * MW ^ 2 * MDϕ * basisNorm (ϕM ()) :=
    (norm_toLp_bilin_of_bounds a (norm_realisation_le_of_bounds ϕM hvw le_rfl) hsum_p).trans_eq
      (by ring)
  have hx₅ : ‖x₅‖ ≤ 2 * ‖ℓ‖ * MDϕ * ‖v - w‖ :=
    (norm_toLp_dual_of_bounds ℓ (sqrt_sum_realisation_sq_le dP le_rfl hdP)).trans_eq (by ring)
  have hx₆ : ‖x₆‖ ≤ 2 * ‖ℓ‖ * MW * basisMatrixNorm dM :=
    (norm_toLp_dual_of_bounds ℓ (sqrt_sum_realisation_sq_le dM hvw le_rfl)).trans_eq (by ring)
  have htri : ‖(1 / 4 : ℝ) • (x₁ + x₂ + x₃ + x₄) - (1 / 2 : ℝ) • (x₅ + x₆)‖ ≤
      (1 / 4 : ℝ) * (‖x₁‖ + ‖x₂‖ + ‖x₃‖ + ‖x₄‖) + (1 / 2 : ℝ) * (‖x₅‖ + ‖x₆‖) := by
    have h1 := norm_sub_le ((1 / 4 : ℝ) • (x₁ + x₂ + x₃ + x₄)) ((1 / 2 : ℝ) • (x₅ + x₆))
    have h2 := norm_add_le (x₁ + x₂ + x₃) x₄; have h3 := norm_add_le (x₁ + x₂) x₃
    have h4 := norm_add_le x₁ x₂; have h5 := norm_add_le x₅ x₆
    simp only [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4),
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h1
    linarith only [h1, h2, h3, h4, h5]
  rw [hFx, hdecomp]; linarith only [htri, hx₁, hx₂, hx₃, hx₄, hx₅, hx₆]
/-- Assumptions 3 and 4b imply Assumption 4a (`4.convergence.tex` line 362) with explicit local
Hölder constant `L(w)`. -/
theorem holder_fderiv_discreteEnergy_of_basis_regularity {X : Set (EuclideanSpace ℝ (Fin nNL))}
    {Lϕ Ldϕ ν : ℝ} (hϕ_bdd : BddAbove ((fun ζ ↦ basisNorm (ϕ ζ)) '' X))
    (hϕ_hol : ∀ ξ ∈ X, ∀ η ∈ X, basisNorm (fun k ↦ ϕ ξ k - ϕ η k) ≤ Lϕ * ‖ξ - η‖ ^ ν)
    (hdϕ_diff : ∀ ξ ∈ X, ∀ k : Fin nL, DifferentiableAt ℝ (fun ζ ↦ ϕ ζ k) ξ)
    (hdϕ_bdd : BddAbove ((fun ζ ↦ basisMatrixNorm (basisPartial ϕ ζ)) '' X))
    (hdϕ_hol : ∀ ξ ∈ X, ∀ η ∈ X,
      basisMatrixNorm (fun i k ↦ basisPartial ϕ ξ i k - basisPartial ϕ η i k) ≤ Ldϕ * ‖ξ - η‖ ^ ν)
    (w : EuclideanSpace ℝ (Fin nL)) {ξ η : EuclideanSpace ℝ (Fin nNL)}
    (hξ : ξ ∈ X) (hη : η ∈ X) :
    ‖fderiv ℝ (discreteEnergy a ℓ ϕ w) ξ - fderiv ℝ (discreteEnergy a ℓ ϕ w) η‖ ≤
      (‖a‖ * ‖w‖ ^ 2 * basisJacSupNorm ϕ X * Lϕ +
        ‖w‖ * (‖a‖ * ‖w‖ * basisSupNorm ϕ X + ‖ℓ‖) * Ldϕ) * ‖ξ - η‖ ^ ν := by
  have hmain := norm_fderiv_discreteEnergy_nonlinear_sub_le ha_symm ℓ w w
    (hdϕ_diff ξ hξ) (hdϕ_diff η hη)
  simp only [sub_self, norm_zero, mul_zero, zero_add, max_self] at hmain
  have hMϕ : max (basisNorm (ϕ ξ)) (basisNorm (ϕ η)) ≤ basisSupNorm ϕ X := by
    rw [basisSupNorm_def]
    exact max_le (le_csSup hϕ_bdd ⟨ξ, hξ, rfl⟩) (le_csSup hϕ_bdd ⟨η, hη, rfl⟩)
  have hMDϕ : max (basisMatrixNorm (basisPartial ϕ ξ)) (basisMatrixNorm (basisPartial ϕ η)) ≤
      basisJacSupNorm ϕ X := by
    rw [basisJacSupNorm_def]
    exact max_le (le_csSup hdϕ_bdd ⟨ξ, hξ, rfl⟩) (le_csSup hdϕ_bdd ⟨η, hη, rfl⟩)
  have ht1 := mul_le_mul (mul_le_mul_of_nonneg_left hMDϕ (mul_nonneg (norm_nonneg a)
    (sq_nonneg ‖w‖))) (hϕ_hol ξ hξ η hη) (basisNorm_nonneg _)
    (mul_nonneg (mul_nonneg (norm_nonneg a) (sq_nonneg ‖w‖)) basisJacSupNorm_nonneg)
  have ht2 := mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hMϕ (mul_nonneg (norm_nonneg a) (norm_nonneg w))) le_rfl)
    (norm_nonneg w)) (hdϕ_hol ξ hξ η hη) (basisMatrixNorm_nonneg _)
    (mul_nonneg (norm_nonneg w) (add_nonneg (mul_nonneg (mul_nonneg (norm_nonneg a) (norm_nonneg w))
      basisSupNorm_nonneg) (norm_nonneg ℓ)))
  exact hmain.trans ((add_le_add ht1 ht2).trans_eq (by ring))
end Lemma6Euclidean
end Lemma6RegularityEnergy

/-! ### Lemma 7: Best linear parameters and reduced energy -/
section Lemma7BoundsBestLinear
variable {U : Type*} {nL : ℕ} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {a : U →L[ℝ] U →L[ℝ] ℝ}
private lemma norm_loadVec_le {XAmb : Type*} (ℓ : StrongDual ℝ U) (ϕ : XAmb → Fin nL → U)
    (ξ : XAmb) : ‖loadVec ℓ ϕ ξ‖ ≤ ‖ℓ‖ * basisNorm (ϕ ξ) := by
  rw [loadVec_def]; exact norm_toLp_dual_of_bounds ℓ (basisNorm_def _).symm.le
private lemma norm_loadVec_sub_le {XAmb : Type*} (ℓ : StrongDual ℝ U) (ϕ : XAmb → Fin nL → U)
    (ξ η : XAmb) : ‖loadVec ℓ ϕ ξ - loadVec ℓ ϕ η‖ ≤ ‖ℓ‖ * basisNorm (fun k ↦ ϕ ξ k - ϕ η k) := by
  rw [show loadVec ℓ ϕ ξ - loadVec ℓ ϕ η = loadVec ℓ (fun (_ : Unit) k ↦ ϕ ξ k - ϕ η k) () by
    ext j; simp [loadVec_apply, map_sub]]
  exact norm_loadVec_le ℓ (fun (_ : Unit) k ↦ ϕ ξ k - ϕ η k) ()
private lemma maxConditionBound_nonneg {XAmb : Type*} {α ω_min : ℝ} (hα : 0 < α) (hω : 0 < ω_min)
    (ϕ : XAmb → Fin nL → U) (X : Set XAmb) : 0 ≤ maxConditionBound a α ϕ X ω_min := by
  rw [maxConditionBound_def]; have := basisSupNorm_nonneg (ϕ := ϕ) (X := X); positivity
/-- Frobenius-norm bound (`7.proofs.tex` lines 205–217) on `‖A(ξ) - A(η)‖_{2 → 2}`. -/
theorem opNorm_stiffnessCLM_sub_le {XAmb : Type*} (ha_symm : ∀ x y : U, a x y = a y x)
    (ϕ : XAmb → Fin nL → U) (ξ η : XAmb) : ‖stiffnessCLM a ϕ ξ - stiffnessCLM a ϕ η‖ ≤
      ‖a‖ * basisNorm (fun k ↦ ϕ ξ k - ϕ η k) * basisNorm (fun k ↦ ϕ ξ k + ϕ η k) := by
  open scoped Matrix.Norms.Frobenius in
  have hfrob : ‖stiffnessCLM a ϕ ξ - stiffnessCLM a ϕ η‖ ≤ Real.sqrt (∑ i : Fin nL, ∑ j : Fin nL,
      (stiffnessMatrix a ϕ ξ i j - stiffnessMatrix a ϕ η i j) ^ 2) := by
    rw [stiffnessCLM_def, stiffnessCLM_def, ← map_sub]
    refine (Matrix.frobenius_norm_sandwich_opNorm_toEuclideanCLM
      (n := Fin nL) (𝕜 := ℝ) _).1.trans_eq ?_
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]; simp [Matrix.sub_apply]
  refine hfrob.trans ?_
  let x : Fin nL → Fin nL → ℝ := fun i j ↦ a (ϕ ξ j - ϕ η j) (ϕ ξ i + ϕ η i)
  let y : Fin nL → Fin nL → ℝ := fun i j ↦ a (ϕ ξ j + ϕ η j) (ϕ ξ i - ϕ η i)
  have hentry_sq (i j : Fin nL) : (stiffnessMatrix a ϕ ξ i j - stiffnessMatrix a ϕ η i j) ^ 2 ≤
      (1 / 2 : ℝ) * (x i j ^ 2 + y i j ^ 2) := by
    have hid : stiffnessMatrix a ϕ ξ i j - stiffnessMatrix a ϕ η i j =
        (1 / 2 : ℝ) * x i j + (1 / 2 : ℝ) * y i j := by
      simp only [x, y, stiffnessMatrix_apply, map_sub, map_add, sub_apply, add_apply]; ring
    rw [hid]; nlinarith [sq_nonneg (x i j - y i j)]
  have hsum_yx : ∑ i : Fin nL, ∑ j : Fin nL, y i j ^ 2 = ∑ i : Fin nL, ∑ j : Fin nL, x i j ^ 2 :=
    by simp_rw [show ∀ i j, y i j = x j i from fun i j ↦ ha_symm _ _]; exact Finset.sum_comm
  have hsum_sq : ∑ i : Fin nL, ∑ j : Fin nL,
      (stiffnessMatrix a ϕ ξ i j - stiffnessMatrix a ϕ η i j) ^ 2 ≤
      ‖a‖ ^ 2 * basisNorm (fun k ↦ ϕ ξ k - ϕ η k) ^ 2 *
        basisNorm (fun k ↦ ϕ ξ k + ϕ η k) ^ 2 := calc
    _ ≤ ∑ i : Fin nL, ∑ j : Fin nL, (1 / 2 : ℝ) * (x i j ^ 2 + y i j ^ 2) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry_sq i j
    _ = ∑ i : Fin nL, ∑ j : Fin nL, x i j ^ 2 := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib, hsum_yx]; ring
    _ ≤ ∑ i : Fin nL, ∑ j : Fin nL, ‖a‖ ^ 2 * ‖ϕ ξ j - ϕ η j‖ ^ 2 * ‖ϕ ξ i + ϕ η i‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      have h := pow_le_pow_left₀ (abs_nonneg (x i j))
        (by simpa only [Real.norm_eq_abs] using a.le_opNorm₂ (ϕ ξ j - ϕ η j) (ϕ ξ i + ϕ η i)) 2
      rw [sq_abs] at h; exact h.trans_eq (by ring)
    _ = _ := by
      rw [basisNorm_sq, basisNorm_sq]; simp only [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [← Real.sqrt_sq (mul_nonneg (mul_nonneg (norm_nonneg a) (basisNorm_nonneg _))
    (basisNorm_nonneg _))]
  exact Real.sqrt_le_sqrt (hsum_sq.trans_eq (by ring))
section BoundedBasisGeneral
variable {XAmb : Type*} {α ω_min : ℝ} (hα : 0 < α) (ha_coer : ∀ u : U, α * ‖u‖ ^ 2 ≤ a u u)
  (ha_symm : ∀ x y : U, a x y = a y x) (ℓ : StrongDual ℝ U) {ϕ : XAmb → Fin nL → U} {X : Set XAmb}
  (hω_pos : 0 < ω_min) (hω : ∀ ζ ∈ X, ω_min ≤ gramMinEig ϕ ζ)
  (hϕ_bdd : BddAbove ((fun ζ ↦ basisNorm (ϕ ζ)) '' X))
include hα ha_coer ha_symm ℓ hω_pos hω hϕ_bdd
/-- Lemma 7, part 1 (pointwise): `‖w^best(ξ)‖_2 ≤ ‖ℓ‖_U * ‖ϕ‖_{U,2,∞} / (α * ω_min)`. -/
theorem norm_bestLinearParams_le {ξ : XAmb} (hξ : ξ ∈ X) :
    ‖bestLinearParams a ℓ ϕ ξ‖ ≤ ‖ℓ‖ * basisSupNorm ϕ X / (α * ω_min) := by
  have hop := (opNorm_inv_stiffnessMatrix_le_inv_mul ha_symm hα ha_coer
    (hω_pos.trans_le (hω ξ hξ))).trans
    (inv_anti₀ (mul_pos hα hω_pos) (mul_le_mul_of_nonneg_left (hω ξ hξ) hα.le))
  have hnorm : ‖bestLinearParams a ℓ ϕ ξ‖ ≤ ‖Matrix.toEuclideanCLM (n := Fin nL) (𝕜 := ℝ)
      (stiffnessMatrix a ϕ ξ)⁻¹‖ * ‖loadVec ℓ ϕ ξ‖ := by
    rw [bestLinearParams_def]; exact ContinuousLinearMap.le_opNorm _ _
  have hbasis : basisNorm (ϕ ξ) ≤ basisSupNorm ϕ X := by
    rw [basisSupNorm_def]; exact le_csSup hϕ_bdd ⟨ξ, hξ, rfl⟩
  exact (hnorm.trans (mul_le_mul hop (norm_loadVec_le ℓ ϕ ξ) (norm_nonneg _)
    (inv_nonneg.mpr (mul_pos hα hω_pos).le))).trans
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbasis (norm_nonneg _))
      (inv_nonneg.mpr (mul_pos hα hω_pos).le)).trans_eq (by ring))
/-- Lemma 7, part 1 (`4.convergence.tex` line 374):
`sup_{ξ ∈ X} ‖w^best(ξ)‖_2 ≤ ‖ℓ‖_U * ‖ϕ‖_{U,2,∞} / (α * ω_min)`. -/
theorem sSup_norm_bestLinearParams_le :
    sSup ((fun ξ ↦ ‖bestLinearParams a ℓ ϕ ξ‖) '' X) ≤ ‖ℓ‖ * basisSupNorm ϕ X / (α * ω_min) := by
  rcases X.eq_empty_or_nonempty with rfl | hX_ne
  · simp [basisSupNorm_def]
  · refine csSup_le (hX_ne.image _) ?_; rintro _ ⟨ξ, hξ, rfl⟩
    exact norm_bestLinearParams_le hα ha_coer ha_symm ℓ hω_pos hω hϕ_bdd hξ
/-- Lemma 7, part 2 (`4.convergence.tex` line 376, squared `maxConditionBound`, Note 4). -/
theorem norm_bestLinearParams_sub_le {ξ η : XAmb} (hξ : ξ ∈ X) (hη : η ∈ X) :
    ‖bestLinearParams a ℓ ϕ ξ - bestLinearParams a ℓ ϕ η‖ ≤
      (1 + 2 * maxConditionBound a α ϕ X ω_min) * (‖ℓ‖ / (α * ω_min)) *
        basisNorm (fun k ↦ ϕ ξ k - ϕ η k) := by
  have hωξ := hω_pos.trans_le (hω ξ hξ); have hωη := hω_pos.trans_le (hω η hη)
  have hdet : (stiffnessMatrix a ϕ ξ).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_stiffnessMatrix_of_gramMinEig_pos ha_symm hα ha_coer hωξ)).ne_zero
  let e := Matrix.toEuclideanCLE (stiffnessMatrix a ϕ ξ) hdet
  have hinv_id : bestLinearParams a ℓ ϕ ξ - bestLinearParams a ℓ ϕ η =
      Matrix.toEuclideanCLM (n := Fin nL) (𝕜 := ℝ) (stiffnessMatrix a ϕ ξ)⁻¹
        ((stiffnessCLM a ϕ η - stiffnessCLM a ϕ ξ) (bestLinearParams a ℓ ϕ η) +
          (loadVec ℓ ϕ ξ - loadVec ℓ ϕ η)) := by
    have he1 : e (bestLinearParams a ℓ ϕ ξ - bestLinearParams a ℓ ϕ η) =
        (stiffnessCLM a ϕ η - stiffnessCLM a ϕ ξ) (bestLinearParams a ℓ ϕ η) +
          (loadVec ℓ ϕ ξ - loadVec ℓ ϕ η) := by
      rw [Matrix.toEuclideanCLE_apply, ← Matrix.toEuclideanCLM_apply, ← stiffnessCLM_def, map_sub,
        stiffnessCLM_bestLinearParams ha_symm hα ha_coer hωξ ℓ]
      simp only [sub_apply, stiffnessCLM_bestLinearParams ha_symm hα ha_coer hωη]; abel
    rw [← e.symm_apply_apply (bestLinearParams a ℓ ϕ ξ - bestLinearParams a ℓ ϕ η), he1,
      Matrix.toEuclideanCLE_symm_apply, ← Matrix.toEuclideanCLM_apply]
  have hop := (opNorm_inv_stiffnessMatrix_le_inv_mul ha_symm hα ha_coer hωξ).trans
    (inv_anti₀ (mul_pos hα hω_pos) (mul_le_mul_of_nonneg_left (hω ξ hξ) hα.le))
  have hϕ_sum : basisNorm (fun k ↦ ϕ ξ k + ϕ η k) ≤ 2 * basisSupNorm ϕ X := by
    rw [basisSupNorm_def]; exact (basisNorm_add_le (ϕ ξ) (ϕ η)).trans
      ((add_le_add (le_csSup hϕ_bdd ⟨ξ, hξ, rfl⟩) (le_csSup hϕ_bdd ⟨η, hη, rfl⟩)).trans_eq
        (two_mul _).symm)
  have hA_diff : ‖stiffnessCLM a ϕ η - stiffnessCLM a ϕ ξ‖ ≤
      2 * ‖a‖ * basisSupNorm ϕ X * basisNorm (fun k ↦ ϕ ξ k - ϕ η k) := by
    rw [norm_sub_rev]; exact ((opNorm_stiffnessCLM_sub_le ha_symm ϕ ξ η).trans
      (mul_le_mul_of_nonneg_left hϕ_sum (mul_nonneg (norm_nonneg a) (basisNorm_nonneg _)))).trans_eq
      (by ring)
  have hAw := (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hA_diff
    (norm_bestLinearParams_le hα ha_coer ha_symm ℓ hω_pos hω hϕ_bdd hη) (norm_nonneg _)
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg a)) basisSupNorm_nonneg)
      (basisNorm_nonneg _)))
  have hrhs : ‖(stiffnessCLM a ϕ η - stiffnessCLM a ϕ ξ) (bestLinearParams a ℓ ϕ η) +
      (loadVec ℓ ϕ ξ - loadVec ℓ ϕ η)‖ ≤ (2 * ‖a‖ * basisSupNorm ϕ X ^ 2 *
        (‖ℓ‖ / (α * ω_min)) + ‖ℓ‖) * basisNorm (fun k ↦ ϕ ξ k - ϕ η k) :=
    (norm_add_le _ _).trans ((add_le_add hAw (norm_loadVec_sub_le ℓ ϕ ξ η)).trans_eq (by ring))
  have hcoeff : (α * ω_min)⁻¹ * (2 * ‖a‖ * basisSupNorm ϕ X ^ 2 * (‖ℓ‖ / (α * ω_min)) + ‖ℓ‖) =
      (1 + 2 * maxConditionBound a α ϕ X ω_min) * (‖ℓ‖ / (α * ω_min)) := by
    rw [maxConditionBound_def]; simp only [div_eq_mul_inv, mul_inv]; ring
  exact (by rw [hinv_id]; exact ContinuousLinearMap.le_opNorm _ _ :
      ‖bestLinearParams a ℓ ϕ ξ - bestLinearParams a ℓ ϕ η‖ ≤ _).trans
    ((mul_le_mul hop hrhs (norm_nonneg _) (inv_nonneg.mpr (mul_pos hα hω_pos).le)).trans_eq
      (by rw [← mul_assoc, hcoeff]))
/-- Lipschitz-type bound on `R^red` (`4.convergence.tex` line 408). -/
theorem norm_reducedRealisation_sub_le {ξ η : XAmb} (hξ : ξ ∈ X) (hη : η ∈ X) :
    ‖reducedRealisation a ℓ ϕ ξ - reducedRealisation a ℓ ϕ η‖ ≤
      2 * (1 + maxConditionBound a α ϕ X ω_min) * (‖ℓ‖ / (α * ω_min)) *
        basisSupNorm ϕ X * basisNorm (fun k ↦ ϕ ξ k - ϕ η k) := by
  have hsplit : reducedRealisation a ℓ ϕ ξ - reducedRealisation a ℓ ϕ η =
      realisation ϕ (bestLinearParams a ℓ ϕ ξ - bestLinearParams a ℓ ϕ η) ξ +
        (realisation ϕ (bestLinearParams a ℓ ϕ η) ξ -
          realisation ϕ (bestLinearParams a ℓ ϕ η) η) := by
    rw [reducedRealisation_def, reducedRealisation_def, realisation_sub_left]; abel
  have hbasis_le : basisNorm (ϕ ξ) ≤ basisSupNorm ϕ X := by
    rw [basisSupNorm_def]; exact le_csSup hϕ_bdd ⟨ξ, hξ, rfl⟩
  have h1 := norm_realisation_le_of_bounds ϕ
    (norm_bestLinearParams_sub_le hα ha_coer ha_symm ℓ hω_pos hω hϕ_bdd hξ hη) hbasis_le
  have h2 := (norm_realisation_sub_le ϕ (bestLinearParams a ℓ ϕ η) ξ η).trans
    (mul_le_mul_of_nonneg_right (norm_bestLinearParams_le hα ha_coer ha_symm ℓ hω_pos hω hϕ_bdd hη)
      (basisNorm_nonneg _))
  rw [hsplit]; exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
end BoundedBasisGeneral
section BoundedBasisEuclidean
variable {nNL : ℕ} {α ω_min : ℝ} (hα : 0 < α) (ha_coer : ∀ u : U, α * ‖u‖ ^ 2 ≤ a u u)
  (ha_symm : ∀ x y : U, a x y = a y x) (ℓ : StrongDual ℝ U)
  {ϕ : EuclideanSpace ℝ (Fin nNL) → Fin nL → U} {X : Set (EuclideanSpace ℝ (Fin nNL))}
  (hω_pos : 0 < ω_min) (hω : ∀ ζ ∈ X, ω_min ≤ gramMinEig ϕ ζ)
  (hϕ_bdd : BddAbove ((fun ζ ↦ basisNorm (ϕ ζ)) '' X))
  (hdϕ_diff : ∀ ζ ∈ X, ∀ k : Fin nL, DifferentiableAt ℝ (fun ζ' ↦ ϕ ζ' k) ζ)
  (hdϕ_bdd : BddAbove ((fun ζ ↦ basisMatrixNorm (basisPartial ϕ ζ)) '' X))
include hα ha_coer ha_symm ℓ hω_pos hω hϕ_bdd hdϕ_diff hdϕ_bdd
/-- Lemma 7, part 3 (`4.convergence.tex` lines 379–380): explicit continuity bound on
`∇K^red(ξ) - ∇K^red(η)`. -/
theorem norm_fderiv_reducedEnergy_sub_le {ξ η : EuclideanSpace ℝ (Fin nNL)}
    (hξ : ξ ∈ X) (hη : η ∈ X) : let κ := maxConditionBound a α ϕ X ω_min
    ‖fderiv ℝ (reducedEnergy a ℓ ϕ) ξ - fderiv ℝ (reducedEnergy a ℓ ϕ) η‖ ≤
      (κ + (1 + 2 * κ) ^ 2) * (‖ℓ‖ ^ 2 / (α * ω_min)) * basisJacSupNorm ϕ X *
        basisNorm (fun k ↦ ϕ ξ k - ϕ η k) + (1 + κ) * (‖ℓ‖ ^ 2 / (α * ω_min)) *
        basisSupNorm ϕ X *
          basisMatrixNorm (fun i k ↦ basisPartial ϕ ξ i k - basisPartial ϕ η i k) := by
  dsimp only; set κ := maxConditionBound a α ϕ X ω_min; set Bϕ := basisSupNorm ϕ X
  set Bdϕ := basisJacSupNorm ϕ X; set Wmax := ‖ℓ‖ * Bϕ / (α * ω_min)
  set v := bestLinearParams a ℓ ϕ ξ; set w := bestLinearParams a ℓ ϕ η
  set Mϕ := max (basisNorm (ϕ ξ)) (basisNorm (ϕ η)); set MW := max ‖v‖ ‖w‖
  set MDϕ := max (basisMatrixNorm (basisPartial ϕ ξ)) (basisMatrixNorm (basisPartial ϕ η))
  have hK_diff : ∀ ζ ∈ X, ∀ z, DifferentiableAt ℝ (discreteEnergy a ℓ ϕ z) ζ := fun ζ hζ z ↦
    differentiableAt_discreteEnergy_nonlinear_of_differentiableAt ha_symm ℓ z (hdϕ_diff ζ hζ)
  rw [fderiv_reducedEnergy_eq ha_symm hα ha_coer (hω_pos.trans_le (hω ξ hξ)) (hK_diff ξ hξ),
    fderiv_reducedEnergy_eq ha_symm hα ha_coer (hω_pos.trans_le (hω η hη)) (hK_diff η hη)]
  have hmain := norm_fderiv_discreteEnergy_nonlinear_sub_le ha_symm ℓ v w
    (hdϕ_diff ξ hξ) (hdϕ_diff η hη)
  have hBϕ_nn : 0 ≤ Bϕ := basisSupNorm_nonneg; have hBdϕ_nn : 0 ≤ Bdϕ := basisJacSupNorm_nonneg
  have hMϕ : Mϕ ≤ Bϕ := by
    dsimp only [Mϕ, Bϕ]; rw [basisSupNorm_def]
    exact max_le (le_csSup hϕ_bdd ⟨ξ, hξ, rfl⟩) (le_csSup hϕ_bdd ⟨η, hη, rfl⟩)
  have hMDϕ : MDϕ ≤ Bdϕ := by
    dsimp only [MDϕ, Bdϕ]; rw [basisJacSupNorm_def]
    exact max_le (le_csSup hdϕ_bdd ⟨ξ, hξ, rfl⟩) (le_csSup hdϕ_bdd ⟨η, hη, rfl⟩)
  have hMW : MW ≤ Wmax := max_le (norm_bestLinearParams_le hα ha_coer ha_symm ℓ hω_pos hω hϕ_bdd hξ)
    (norm_bestLinearParams_le hα ha_coer ha_symm ℓ hω_pos hω hϕ_bdd hη)
  have hMϕ_nn : 0 ≤ Mϕ := (basisNorm_nonneg _).trans (le_max_left _ _)
  have hMW_nn : 0 ≤ MW := (norm_nonneg _).trans (le_max_left _ _)
  have hMDϕ_nn : 0 ≤ MDϕ := (basisMatrixNorm_nonneg _).trans (le_max_left _ _)
  have hWmax_nn : 0 ≤ Wmax := div_nonneg (mul_nonneg (norm_nonneg _) hBϕ_nn) (mul_pos hα hω_pos).le
  have hκ_nn : 0 ≤ κ := maxConditionBound_nonneg hα hω_pos ϕ X
  have hprod_le : ‖a‖ * MW * Mϕ ≤ κ * ‖ℓ‖ :=
    (mul_le_mul (mul_le_mul_of_nonneg_left hMW (norm_nonneg a)) hMϕ hMϕ_nn
      (mul_nonneg (norm_nonneg a) hWmax_nn)).trans_eq (by
      dsimp only [κ, Wmax]; rw [maxConditionBound_def]; simp only [div_eq_mul_inv, mul_inv]; ring)
  have hc1 : 2 * ‖a‖ * MW * Mϕ + ‖ℓ‖ ≤ (1 + 2 * κ) * ‖ℓ‖ := by linarith only [hprod_le]
  have hc3 : ‖a‖ * MW * Mϕ + ‖ℓ‖ ≤ (1 + κ) * ‖ℓ‖ := by linarith only [hprod_le]
  have ht1 : (2 * ‖a‖ * MW * Mϕ + ‖ℓ‖) * MDϕ * ‖v - w‖ ≤
      (1 + 2 * κ) ^ 2 * (‖ℓ‖ ^ 2 / (α * ω_min)) * Bdϕ * basisNorm (fun k ↦ ϕ ξ k - ϕ η k) :=
    (mul_le_mul (mul_le_mul hc1 hMDϕ hMDϕ_nn (by positivity))
      (norm_bestLinearParams_sub_le hα ha_coer ha_symm ℓ hω_pos hω hϕ_bdd hξ hη) (norm_nonneg _)
      (mul_nonneg (by positivity) hBdϕ_nn)).trans_eq (by ring)
  have ht2 : ‖a‖ * MW ^ 2 * MDϕ * basisNorm (fun k ↦ ϕ ξ k - ϕ η k) ≤
      κ * (‖ℓ‖ ^ 2 / (α * ω_min)) * Bdϕ * basisNorm (fun k ↦ ϕ ξ k - ϕ η k) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hMW_nn hMW 2) (norm_nonneg a)) hMDϕ hMDϕ_nn (by positivity))
      (basisNorm_nonneg _)).trans_eq (by
      dsimp only [κ, Wmax]; rw [maxConditionBound_def]; simp only [div_eq_mul_inv, mul_inv]; ring)
  have ht3 : MW * (‖a‖ * MW * Mϕ + ‖ℓ‖) *
      basisMatrixNorm (fun i k ↦ basisPartial ϕ ξ i k - basisPartial ϕ η i k) ≤
      (1 + κ) * (‖ℓ‖ ^ 2 / (α * ω_min)) * Bϕ *
        basisMatrixNorm (fun i k ↦ basisPartial ϕ ξ i k - basisPartial ϕ η i k) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul hMW hc3 (by positivity) hWmax_nn)
      (basisMatrixNorm_nonneg _)).trans_eq (by dsimp only [Wmax]; ring)
  exact hmain.trans ((add_le_add (add_le_add ht1 ht2) ht3).trans_eq (by ring))
/-- Assumptions 1, 3, and 4b imply `ν`-Hölder continuity of `∇K^red` on `X`
(`4.convergence.tex` line 388). -/
theorem holder_fderiv_reducedEnergy_of_basis_regularity {Lϕ Ldϕ ν : ℝ}
    (hϕ_hol : ∀ ξ ∈ X, ∀ η ∈ X, basisNorm (fun k ↦ ϕ ξ k - ϕ η k) ≤ Lϕ * ‖ξ - η‖ ^ ν)
    (hdϕ_hol : ∀ ξ ∈ X, ∀ η ∈ X,
      basisMatrixNorm (fun i k ↦ basisPartial ϕ ξ i k - basisPartial ϕ η i k) ≤ Ldϕ * ‖ξ - η‖ ^ ν)
    {ξ η : EuclideanSpace ℝ (Fin nNL)} (hξ : ξ ∈ X) (hη : η ∈ X) :
    let κ := maxConditionBound a α ϕ X ω_min
    ‖fderiv ℝ (reducedEnergy a ℓ ϕ) ξ - fderiv ℝ (reducedEnergy a ℓ ϕ) η‖ ≤
      ((κ + (1 + 2 * κ) ^ 2) * (‖ℓ‖ ^ 2 / (α * ω_min)) * basisJacSupNorm ϕ X * Lϕ +
        (1 + κ) * (‖ℓ‖ ^ 2 / (α * ω_min)) * basisSupNorm ϕ X * Ldϕ) * ‖ξ - η‖ ^ ν := by
  dsimp only; have hκ_nn : 0 ≤ maxConditionBound a α ϕ X ω_min :=
    maxConditionBound_nonneg hα hω_pos ϕ X
  have hBϕ_nn : 0 ≤ basisSupNorm ϕ X := basisSupNorm_nonneg
  have hBdϕ_nn : 0 ≤ basisJacSupNorm ϕ X := basisJacSupNorm_nonneg
  have hden := div_nonneg (sq_nonneg ‖ℓ‖) (mul_pos hα hω_pos).le
  exact (norm_fderiv_reducedEnergy_sub_le hα ha_coer ha_symm ℓ hω_pos hω hϕ_bdd hdϕ_diff
    hdϕ_bdd hξ hη).trans ((add_le_add
      (mul_le_mul_of_nonneg_left (hϕ_hol ξ hξ η hη) (mul_nonneg (mul_nonneg (by positivity) hden)
        hBdϕ_nn))
      (mul_le_mul_of_nonneg_left (hdϕ_hol ξ hξ η hη) (mul_nonneg (mul_nonneg (by positivity) hden)
        hBϕ_nn))).trans_eq (by ring))
end BoundedBasisEuclidean
private lemma exists_norm_bound_of_holderOn_compact {XAmb F : Type*} [NormedAddCommGroup XAmb]
    [NormedAddCommGroup F] {f : XAmb → F} {X : Set XAmb}
    (hX_comp : IsCompact X) {L ν : ℝ} (hν : 0 < ν) (hL : 0 ≤ L)
    (hf : ∀ ξ ∈ X, ∀ η ∈ X, ‖f ξ - f η‖ ≤ L * ‖ξ - η‖ ^ ν) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ξ ∈ X, ‖f ξ‖ ≤ M := by
  have hcont_f : ContinuousOn f X := by
    rw [Metric.continuousOn_iff]; intro ξ hξ ε hε
    refine ⟨(ε / (L + 1)) ^ ν⁻¹, Real.rpow_pos_of_pos (div_pos hε (by linarith)) _, fun η hη h ↦ ?_⟩
    rw [dist_eq_norm] at h ⊢; have hp := Real.rpow_lt_rpow (norm_nonneg _) h hν
    rw [← Real.rpow_mul (div_pos hε (by linarith)).le, inv_mul_cancel₀ hν.ne', Real.rpow_one] at hp
    calc ‖f η - f ξ‖ ≤ L * ‖η - ξ‖ ^ ν := hf η hη ξ hξ
      _ ≤ (L + 1) * ‖η - ξ‖ ^ ν :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)
      _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hp (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  exact ⟨max 0 (sSup ((fun ξ ↦ ‖f ξ‖) '' X)), le_max_left _ _, fun ξ hξ ↦ (le_csSup
    (hX_comp.image_of_continuousOn (continuous_norm.comp_continuousOn hcont_f)).bddAbove
    ⟨ξ, hξ, rfl⟩).trans (le_max_right _ _)⟩
private lemma norm_smul_sub_smul_of_bounds {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c₁ c₂ Bc Lc Lx Mx r : ℝ} (hc_sub : |c₁ - c₂| ≤ Lc * r) (hc₂ : |c₂| ≤ Bc) (hBc : 0 ≤ Bc)
    (hLc : 0 ≤ Lc) (hr : 0 ≤ r) {x₁ x₂ : F} (hx₁ : ‖x₁‖ ≤ Mx) (hx_sub : ‖x₁ - x₂‖ ≤ Lx * r) :
    ‖c₁ • x₁ - c₂ • x₂‖ ≤ (Lc * Mx + Bc * Lx) * r := by
  rw [show c₁ • x₁ - c₂ • x₂ = (c₁ - c₂) • x₁ + c₂ • (x₁ - x₂) by
    simp only [sub_smul, smul_sub]; abel]
  have h1 : ‖(c₁ - c₂) • x₁‖ ≤ Lc * Mx * r := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul hc_sub hx₁ (norm_nonneg _) (mul_nonneg hLc hr)).trans_eq (by ring)
  have h2 : ‖c₂ • (x₁ - x₂)‖ ≤ Bc * Lx * r := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul hc₂ hx_sub (norm_nonneg _) hBc).trans_eq (by ring)
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
private lemma norm_polar6_sub_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {a₁ a₂ a₃ a₄ a₅ a₆ b₁ b₂ b₃ b₄ b₅ b₆ : E} {L₁ L₂ L₃ L₄ L₅ L₆ r : ℝ}
    (h₁ : ‖a₁ - b₁‖ ≤ L₁ * r) (h₂ : ‖a₂ - b₂‖ ≤ L₂ * r) (h₃ : ‖a₃ - b₃‖ ≤ L₃ * r)
    (h₄ : ‖a₄ - b₄‖ ≤ L₄ * r) (h₅ : ‖a₅ - b₅‖ ≤ L₅ * r) (h₆ : ‖a₆ - b₆‖ ≤ L₆ * r) :
    ‖(1 / 2 : ℝ) • ((a₁ + a₂) - (a₃ + a₄) - (a₅ + a₆)) -
      (1 / 2 : ℝ) • ((b₁ + b₂) - (b₃ + b₄) - (b₅ + b₆))‖ ≤
      ((1 / 2 : ℝ) * (L₁ + L₂ + L₃ + L₄ + L₅ + L₆)) * r := by
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), show
    ((a₁ + a₂) - (a₃ + a₄) - (a₅ + a₆)) - ((b₁ + b₂) - (b₃ + b₄) - (b₅ + b₆)) =
    ((a₁ - b₁) + (a₂ - b₂)) - ((a₃ - b₃) + (a₄ - b₄)) - ((a₅ - b₅) + (a₆ - b₆)) by abel]
  have ha := norm_sub_le ((a₁ - b₁ + (a₂ - b₂)) - (a₃ - b₃ + (a₄ - b₄))) (a₅ - b₅ + (a₆ - b₆))
  have hb := norm_sub_le (a₁ - b₁ + (a₂ - b₂)) (a₃ - b₃ + (a₄ - b₄))
  have hc := norm_add_le (a₁ - b₁) (a₂ - b₂); have hd := norm_add_le (a₃ - b₃) (a₄ - b₄)
  have he := norm_add_le (a₅ - b₅) (a₆ - b₆)
  linarith only [ha, hb, hc, hd, he, h₁, h₂, h₃, h₄, h₅, h₆]
private lemma fderiv_loadVec_coord_eq_polarization {XAmb : Type*} [NormedAddCommGroup XAmb]
    [NormedSpace ℝ XAmb] (ℓ : StrongDual ℝ U) (ϕ : XAmb → Fin nL → U) {ξ : XAmb}
    (hK_diff : ∀ w, DifferentiableAt ℝ (discreteEnergy a ℓ ϕ w) ξ) (j : Fin nL) :
    let ej : EuclideanSpace ℝ (Fin nL) := EuclideanSpace.single j 1
    fderiv ℝ (fun η ↦ loadVec ℓ ϕ η j) ξ = (1 / 2 : ℝ) •
      (fderiv ℝ (discreteEnergy a ℓ ϕ (-ej)) ξ - fderiv ℝ (discreteEnergy a ℓ ϕ ej) ξ) := by
  intro ej
  rw [show (fun η ↦ loadVec ℓ ϕ η j) = fun η ↦ (1 / 2 : ℝ) *
      (discreteEnergy a ℓ ϕ (-ej) η - discreteEnergy a ℓ ϕ ej η) by
    ext η; have hneg : realisation ϕ (-ej) η = -ϕ η j := by
      simpa only [ej, neg_one_smul, realisation_single_left, one_smul] using
        realisation_smul_left ϕ (-1 : ℝ) ej η
    rw [loadVec_apply, discreteEnergy_def, discreteEnergy_def, hneg,
      show realisation ϕ ej η = ϕ η j by simp [ej],
      ContinuousLinearMap.dirichletEnergy_def, ContinuousLinearMap.dirichletEnergy_def]
    simp only [map_neg, neg_apply, neg_neg]; ring]
  exact (((hK_diff (-ej)).hasFDerivAt.sub (hK_diff ej).hasFDerivAt).const_mul (1 / 2 : ℝ)).fderiv
private lemma fderiv_stiffnessMatrix_entry_eq_polarization {XAmb : Type*} [NormedAddCommGroup XAmb]
    [NormedSpace ℝ XAmb] (ha_symm : ∀ x y : U, a x y = a y x) (ℓ : StrongDual ℝ U)
    (ϕ : XAmb → Fin nL → U) {ξ : XAmb}
    (hK_diff : ∀ w, DifferentiableAt ℝ (discreteEnergy a ℓ ϕ w) ξ) (i j : Fin nL) :
    let ei : EuclideanSpace ℝ (Fin nL) := EuclideanSpace.single i 1
    let ej : EuclideanSpace ℝ (Fin nL) := EuclideanSpace.single j 1
    let D w := fderiv ℝ (discreteEnergy a ℓ ϕ w) ξ
    fderiv ℝ (fun η ↦ stiffnessMatrix a ϕ η i j) ξ =
      (1 / 2 : ℝ) • ((D (ei + ej) + D (-(ei + ej))) - (D ei + D (-ei)) - (D ej + D (-ej))) := by
  intro ei ej D
  let s (w) (η : XAmb) := discreteEnergy a ℓ ϕ w η + discreteEnergy a ℓ ϕ (-w) η
  have hs (w) := (hK_diff w).hasFDerivAt.add (hK_diff (-w)).hasFDerivAt
  rw [show (fun η ↦ stiffnessMatrix a ϕ η i j) =
      fun η ↦ (1 / 2 : ℝ) * (s (ei + ej) η - s ei η - s ej η) by
    ext η; have hneg (w) : s w η = a (realisation ϕ w η) (realisation ϕ w η) := by
      have hr : realisation ϕ (-w) η = -realisation ϕ w η := by
        simpa only [neg_one_smul] using realisation_smul_left ϕ (-1 : ℝ) w η
      simp only [s, discreteEnergy_def, hr, ContinuousLinearMap.dirichletEnergy_def,
        map_neg, neg_apply, neg_neg]; ring
    simp only [hneg, realisation_add_left, ei, ej, realisation_single_left, one_smul,
      stiffnessMatrix_apply, map_add, add_apply]; linarith [ha_symm (ϕ η i) (ϕ η j)]]
  exact ((((hs (ei + ej)).sub (hs ei)).sub (hs ej)).const_mul (1 / 2 : ℝ)).fderiv
private lemma fderiv_discreteEnergy_eq_poly {XAmb : Type*} [NormedAddCommGroup XAmb]
    [NormedSpace ℝ XAmb] (ha_symm : ∀ x y : U, a x y = a y x) (ℓ : StrongDual ℝ U)
    (ϕ : XAmb → Fin nL → U) {ξ : XAmb}
    (hK_diff : ∀ z, DifferentiableAt ℝ (discreteEnergy a ℓ ϕ z) ξ)
    (w : EuclideanSpace ℝ (Fin nL)) : fderiv ℝ (discreteEnergy a ℓ ϕ w) ξ =
      (∑ i : Fin nL, ∑ j : Fin nL, ((1 / 2 : ℝ) * w i * w j) •
          fderiv ℝ (fun η ↦ stiffnessMatrix a ϕ η i j) ξ) -
        ∑ i : Fin nL, w i • fderiv ℝ (fun η ↦ loadVec ℓ ϕ η i) ξ := by
  have hA := differentiableAt_stiffnessMatrix_entry ha_symm hK_diff
  have hl := differentiableAt_loadVec_coord hK_diff
  rw [show discreteEnergy a ℓ ϕ w = fun η ↦ (∑ i : Fin nL, ∑ j : Fin nL,
      ((1 / 2 : ℝ) * w i * w j) * stiffnessMatrix a ϕ η i j) -
        ∑ i : Fin nL, w i * loadVec ℓ ϕ η i by
    ext η; rw [discreteEnergy_def, ContinuousLinearMap.dirichletEnergy_def, realisation_def]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, stiffnessMatrix_apply,
      loadVec_apply, Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [ha_symm (ϕ η i) (ϕ η j)]; ring]
  exact ((HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦
    (hA i j).hasFDerivAt.const_mul _).sub
    (HasFDerivAt.fun_sum fun i _ ↦ (hl i).hasFDerivAt.const_mul _)).fderiv
/-- Assumptions 1, 2 (compact `X`), 3, and 4a imply `ν`-Hölder continuity of `∇K^red` on `X`
(`fig:roadmap` and `4.convergence.tex` line 388) without assuming differentiability of `ϕ` in `U`.
-/
theorem holder_fderiv_reducedEnergy_of_assumption4a {XAmb : Type*} [NormedAddCommGroup XAmb]
    [NormedSpace ℝ XAmb] {α ω_min : ℝ} (hα : 0 < α) (ha_coer : ∀ u : U, α * ‖u‖ ^ 2 ≤ a u u)
    (ha_symm : ∀ x y : U, a x y = a y x) (ℓ : StrongDual ℝ U) {ϕ : XAmb → Fin nL → U} {X : Set XAmb}
    (hX_comp : IsCompact X) {Lϕ ν : ℝ} (hν : 0 < ν) (hω_pos : 0 < ω_min)
    (hω : ∀ ζ ∈ X, ω_min ≤ gramMinEig ϕ ζ) (hϕ_bdd : BddAbove ((fun ζ ↦ basisNorm (ϕ ζ)) '' X))
    (hϕ_hol : ∀ ξ ∈ X, ∀ η ∈ X, basisNorm (fun k ↦ ϕ ξ k - ϕ η k) ≤ Lϕ * ‖ξ - η‖ ^ ν)
    (hK_diff : ∀ w : EuclideanSpace ℝ (Fin nL), ∀ ξ ∈ X,
      DifferentiableAt ℝ (discreteEnergy a ℓ ϕ w) ξ)
    (hK_hol : ∀ w : EuclideanSpace ℝ (Fin nL), ∃ Lw : ℝ, ∀ ξ ∈ X, ∀ η ∈ X,
      ‖fderiv ℝ (discreteEnergy a ℓ ϕ w) ξ - fderiv ℝ (discreteEnergy a ℓ ϕ w) η‖ ≤
        Lw * ‖ξ - η‖ ^ ν) : ∃ Lred : ℝ, 0 ≤ Lred ∧ ∀ ξ ∈ X, ∀ η ∈ X,
      ‖fderiv ℝ (reducedEnergy a ℓ ϕ) ξ - fderiv ℝ (reducedEnergy a ℓ ϕ) η‖ ≤
        Lred * ‖ξ - η‖ ^ ν := by
  have hLw_ex (w : EuclideanSpace ℝ (Fin nL)) : ∃ L : ℝ, 0 ≤ L ∧ ∀ ξ ∈ X, ∀ η ∈ X,
      ‖fderiv ℝ (discreteEnergy a ℓ ϕ w) ξ - fderiv ℝ (discreteEnergy a ℓ ϕ w) η‖ ≤
        L * ‖ξ - η‖ ^ ν := by
    obtain ⟨L₀, hL₀⟩ := hK_hol w; exact ⟨max L₀ 0, le_max_right _ _, fun ξ hξ η hη ↦
      (hL₀ ξ hξ η hη).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (norm_nonneg _) _))⟩
  choose L hL_nn hL using hLw_ex
  let e : Fin nL → EuclideanSpace ℝ (Fin nL) := fun i ↦ EuclideanSpace.single i 1
  let Lℓ (j : Fin nL) := (1 / 2 : ℝ) * (L (-e j) + L (e j))
  have hLℓ_nn (j : Fin nL) : 0 ≤ Lℓ j :=
    mul_nonneg (by norm_num) (add_nonneg (hL_nn _) (hL_nn _))
  have hLℓ (j : Fin nL) : ∀ ξ ∈ X, ∀ η ∈ X, ‖fderiv ℝ (fun ζ ↦ loadVec ℓ ϕ ζ j) ξ -
      fderiv ℝ (fun ζ ↦ loadVec ℓ ϕ ζ j) η‖ ≤ Lℓ j * ‖ξ - η‖ ^ ν := fun ξ hξ η hη ↦ by
    rw [fderiv_loadVec_coord_eq_polarization ℓ ϕ (fun w ↦ hK_diff w ξ hξ),
      fderiv_loadVec_coord_eq_polarization ℓ ϕ (fun w ↦ hK_diff w η hη), ← smul_sub, norm_smul,
      Real.norm_of_nonneg (by norm_num), sub_sub_sub_comm]
    exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add (hL (-e j) ξ hξ η hη) (hL (e j) ξ hξ η hη))) (by norm_num)).trans_eq
      (by dsimp only [Lℓ]; ring)
  choose Mℓ hMℓ_nn hMℓ using fun j ↦
    exists_norm_bound_of_holderOn_compact hX_comp hν (hLℓ_nn j) (hLℓ j)
  let LA (i j : Fin nL) := (1 / 2 : ℝ) *
    (L (e i + e j) + L (-(e i + e j)) + L (e i) + L (-e i) + L (e j) + L (-e j))
  have hLA_nn (i j : Fin nL) : 0 ≤ LA i j := mul_nonneg (by norm_num) (by
    linarith [hL_nn (e i + e j), hL_nn (-(e i + e j)), hL_nn (e i), hL_nn (-e i),
      hL_nn (e j), hL_nn (-e j)])
  have hLA (i j : Fin nL) : ∀ ξ ∈ X, ∀ η ∈ X, ‖fderiv ℝ (fun ζ ↦ stiffnessMatrix a ϕ ζ i j) ξ -
      fderiv ℝ (fun ζ ↦ stiffnessMatrix a ϕ ζ i j) η‖ ≤ LA i j * ‖ξ - η‖ ^ ν :=
    fun ξ hξ η hη ↦ by
      rw [fderiv_stiffnessMatrix_entry_eq_polarization ha_symm ℓ ϕ (fun w ↦ hK_diff w ξ hξ),
        fderiv_stiffnessMatrix_entry_eq_polarization ha_symm ℓ ϕ (fun w ↦ hK_diff w η hη)]
      exact norm_polar6_sub_le (hL (e i + e j) ξ hξ η hη) (hL (-(e i + e j)) ξ hξ η hη)
        (hL (e i) ξ hξ η hη) (hL (-e i) ξ hξ η hη) (hL (e j) ξ hξ η hη) (hL (-e j) ξ hξ η hη)
  choose MA hMA_nn hMA using fun i j ↦
    exists_norm_bound_of_holderOn_compact hX_comp hν (hLA_nn i j) (hLA i j)
  have hBϕ_nn : 0 ≤ basisSupNorm ϕ X := basisSupNorm_nonneg
  have hκ_nn := maxConditionBound_nonneg (a := a) hα hω_pos ϕ X
  let Bw := ‖ℓ‖ * basisSupNorm ϕ X / (α * ω_min)
  let Lw_p := (1 + 2 * maxConditionBound a α ϕ X ω_min) * (‖ℓ‖ / (α * ω_min)) * max Lϕ 0
  have hBw_nn : 0 ≤ Bw := div_nonneg (mul_nonneg (norm_nonneg _) hBϕ_nn) (mul_pos hα hω_pos).le
  have hLw_nn : 0 ≤ Lw_p := by positivity
  let Lred := (∑ i : Fin nL, ∑ j : Fin nL, (Bw * Lw_p * MA i j + (1 / 2 : ℝ) * Bw ^ 2 * LA i j)) +
    ∑ i : Fin nL, (Lw_p * Mℓ i + Bw * Lℓ i)
  refine ⟨Lred, add_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    add_nonneg (mul_nonneg (mul_nonneg hBw_nn hLw_nn) (hMA_nn i j))
      (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (hLA_nn i j)))
    (Finset.sum_nonneg fun i _ ↦ add_nonneg (mul_nonneg hLw_nn (hMℓ_nn i))
      (mul_nonneg hBw_nn (hLℓ_nn i))), fun ξ hξ η hη ↦ ?_⟩
  rw [fderiv_reducedEnergy_eq ha_symm hα ha_coer (hω_pos.trans_le (hω ξ hξ))
      (fun w ↦ hK_diff w ξ hξ),
    fderiv_reducedEnergy_eq ha_symm hα ha_coer (hω_pos.trans_le (hω η hη))
      (fun w ↦ hK_diff w η hη),
    fderiv_discreteEnergy_eq_poly ha_symm ℓ ϕ (fun w ↦ hK_diff w ξ hξ),
    fderiv_discreteEnergy_eq_poly ha_symm ℓ ϕ (fun w ↦ hK_diff w η hη)]
  set v := bestLinearParams a ℓ ϕ ξ; set w := bestLinearParams a ℓ ϕ η
  have hr_nn : 0 ≤ ‖ξ - η‖ ^ ν := Real.rpow_nonneg (norm_nonneg _) _
  have hcoord {ζ} (hζ : ζ ∈ X) (i : Fin nL) : |bestLinearParams a ℓ ϕ ζ i| ≤ Bw :=
    (Real.norm_eq_abs (bestLinearParams a ℓ ϕ ζ i) ▸ PiLp.norm_apply_le _ i).trans
      (norm_bestLinearParams_le hα ha_coer ha_symm ℓ hω_pos hω hϕ_bdd hζ)
  have hcoord_vw (i : Fin nL) : |v i - w i| ≤ Lw_p * ‖ξ - η‖ ^ ν := by
    have hsub := (Real.norm_eq_abs ((v - w) i) ▸ PiLp.norm_apply_le (v - w) i).trans
      (norm_bestLinearParams_sub_le hα ha_coer ha_symm ℓ hω_pos hω hϕ_bdd hξ hη)
    have hcoef : 0 ≤ (1 + 2 * maxConditionBound a α ϕ X ω_min) * (‖ℓ‖ / (α * ω_min)) :=
      mul_nonneg (by positivity) (div_nonneg (norm_nonneg _) (mul_pos hα hω_pos).le)
    exact hsub.trans ((mul_le_mul_of_nonneg_left ((hϕ_hol ξ hξ η hη).trans
      (mul_le_mul_of_nonneg_right (le_max_left Lϕ 0) hr_nn)) hcoef).trans_eq
      (by dsimp only [Lw_p]; ring))
  have htermA (i j : Fin nL) : ‖((1 / 2 : ℝ) * v i * v j) • fderiv ℝ
      (fun ζ ↦ stiffnessMatrix a ϕ ζ i j) ξ - ((1 / 2 : ℝ) * w i * w j) • fderiv ℝ
      (fun ζ ↦ stiffnessMatrix a ϕ ζ i j) η‖ ≤
      (Bw * Lw_p * MA i j + (1 / 2 : ℝ) * Bw ^ 2 * LA i j) * ‖ξ - η‖ ^ ν := by
    refine norm_smul_sub_smul_of_bounds ?_ ?_ (by positivity) (by positivity) hr_nn
      (hMA i j ξ hξ) (hLA i j ξ hξ η hη)
    · rw [show (1 / 2 : ℝ) * v i * v j - (1 / 2 : ℝ) * w i * w j =
          (1 / 2 : ℝ) * ((v i - w i) * v j + w i * (v j - w j)) by ring,
        abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have h1 := mul_le_mul (hcoord_vw i) (hcoord hξ j) (abs_nonneg _) (mul_nonneg hLw_nn hr_nn)
      have h2 := mul_le_mul (hcoord hη i) (hcoord_vw j) (abs_nonneg _) hBw_nn
      rw [← abs_mul] at h1 h2; linarith only [h1, h2, abs_add_le ((v i - w i) * v j)
        (w i * (v j - w j))]
    · rw [mul_assoc, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_mul]
      linarith only [mul_le_mul (hcoord hη i) (hcoord hη j) (abs_nonneg _) hBw_nn,
        show Bw * Bw = Bw ^ 2 by ring]
  rw [sub_sub_sub_comm]
  have hA_sum : ‖(∑ i : Fin nL, ∑ j : Fin nL, ((1 / 2 : ℝ) * v i * v j) • fderiv ℝ
          (fun ζ ↦ stiffnessMatrix a ϕ ζ i j) ξ) -
        ∑ i : Fin nL, ∑ j : Fin nL, ((1 / 2 : ℝ) * w i * w j) • fderiv ℝ
          (fun ζ ↦ stiffnessMatrix a ϕ ζ i j) η‖ ≤
      (∑ i : Fin nL, ∑ j : Fin nL, (Bw * Lw_p * MA i j + (1 / 2 : ℝ) * Bw ^ 2 * LA i j)) *
        ‖ξ - η‖ ^ ν := by
    simp_rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    exact (norm_sum_le (Finset.univ : Finset (Fin nL)) _).trans <| Finset.sum_le_sum fun i _ ↦
      (norm_sum_le (Finset.univ : Finset (Fin nL)) _).trans <| Finset.sum_le_sum fun j _ ↦
        htermA i j
  have hl_sum : ‖(∑ i : Fin nL, v i • fderiv ℝ (fun ζ ↦ loadVec ℓ ϕ ζ i) ξ) -
      ∑ i : Fin nL, w i • fderiv ℝ (fun ζ ↦ loadVec ℓ ϕ ζ i) η‖ ≤
      (∑ i : Fin nL, (Lw_p * Mℓ i + Bw * Lℓ i)) * ‖ξ - η‖ ^ ν := by
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    exact (norm_sum_le (Finset.univ : Finset (Fin nL)) _).trans <| Finset.sum_le_sum fun i _ ↦
      norm_smul_sub_smul_of_bounds (hcoord_vw i) (hcoord hη i) hBw_nn hLw_nn hr_nn
        (hMℓ i ξ hξ) (hLℓ i ξ hξ η hη)
  exact (norm_sub_le _ _).trans ((add_le_add hA_sum hl_sum).trans_eq (by dsimp only [Lred]; ring))
end Lemma7BoundsBestLinear

/-! ### Lemma 8: Second-order convexity and curvature dominance -/
section Lemma8Convexity
private lemma contDiffAt_finset_prod {XAmb : Type*} [NormedAddCommGroup XAmb] [NormedSpace ℝ XAmb]
    {ι : Type*} (s : Finset ι) (f : ι → XAmb → ℝ) {ξ : XAmb} {m : WithTop ℕ∞}
    (hf : ∀ i ∈ s, ContDiffAt ℝ m (f i) ξ) : ContDiffAt ℝ m (fun η ↦ ∏ i ∈ s, f i η) ξ := by
  classical induction s using Finset.induction_on with
  | empty => simp [contDiffAt_const]
  | @insert k s hk ih => simpa only [Finset.prod_insert hk] using
      (hf k (Finset.mem_insert_self k s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private lemma contDiffAt_matrix_det {XAmb : Type*} [NormedAddCommGroup XAmb] [NormedSpace ℝ XAmb]
    {nL : ℕ} {M : XAmb → Matrix (Fin nL) (Fin nL) ℝ} {ξ : XAmb} {m : WithTop ℕ∞}
    (hM : ∀ i j : Fin nL, ContDiffAt ℝ m (fun η ↦ M η i j) ξ) :
    ContDiffAt ℝ m (fun η ↦ (M η).det) ξ := by
  rw [show (fun η ↦ (M η).det) = fun η ↦ ∑ σ : Equiv.Perm (Fin nL),
      (Equiv.Perm.sign σ : ℝ) * ∏ k : Fin nL, M η (σ k) k by ext η; simp [Matrix.det_apply']]
  exact ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul
    (contDiffAt_finset_prod Finset.univ (fun k η ↦ M η (σ k) k) fun k _ ↦ hM (σ k) k)
private lemma contDiff_dirichletEnergy {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U) :
    ContDiff ℝ (2 : WithTop ℕ∞) (a.dirichletEnergy ℓ) := by
  rw [show a.dirichletEnergy ℓ = fun u ↦ (1 / 2 : ℝ) * a u u - ℓ u from
    funext fun u ↦ ContinuousLinearMap.dirichletEnergy_def a ℓ u]
  exact (contDiff_const.mul (ContinuousLinearMap.contDiff_apply_self a)).sub ℓ.contDiff
private lemma fderiv_fderiv_dirichletEnergy_apply {U : Type*} [NormedAddCommGroup U]
    [NormedSpace ℝ U] {a : U →L[ℝ] U →L[ℝ] ℝ} (ha_symm : ∀ x y : U, a x y = a y x)
    (ℓ : StrongDual ℝ U) (u v w : U) :
    fderiv ℝ (fderiv ℝ (a.dirichletEnergy ℓ)) u v w = a v w := by
  have h1 : fderiv ℝ (a.dirichletEnergy ℓ) = fun z ↦ a z - ℓ :=
    funext fun z ↦ (hasFDerivAt_dirichletEnergy ha_symm ℓ z).fderiv
  have h2 : HasFDerivAt (fun z ↦ a z - ℓ) a u := by
    simpa only [sub_zero] using (a.hasFDerivAt (x := u)).fun_sub (hasFDerivAt_const ℓ u)
  rw [h1, h2.fderiv]
private lemma reducedEnergy_eq_comp {U XAmb : Type*} {nL : ℕ} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (ϕ : XAmb → Fin nL → U) :
    reducedEnergy a ℓ ϕ = (a.dirichletEnergy ℓ) ∘ (reducedRealisation a ℓ ϕ) := by
  ext η; rw [reducedEnergy_def, discreteEnergy_def, ← reducedRealisation_def]; rfl
private lemma energyNorm_reducedRealisation_sub_exactSolution_eq_sInf {U XAmb : Type*} {nL : ℕ}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U] {a : U →L[ℝ] U →L[ℝ] ℝ}
    {α : ℝ} (ha_symm : ∀ x y : U, a x y = a y x) (hα : 0 < α)
    (ha_coer : ∀ u : U, α * ‖u‖ ^ 2 ≤ a u u) (ℓ : StrongDual ℝ U) {ϕ : XAmb → Fin nL → U}
    {X : Set XAmb} {ξStar : XAmb} (hξStar : ξStar ∈ bestNonlinearSet a ℓ ϕ X) :
    energyNorm a (reducedRealisation a ℓ ϕ ξStar - exactSolution hα ha_coer ℓ) =
      sInf ((fun u ↦ energyNorm a (u - exactSolution hα ha_coer ℓ)) '' approxSpace ϕ X) := by
  obtain ⟨hξX, hKeq⟩ := (mem_bestNonlinearSet_iff (a := a)).mp hξStar
  have hr_mem : reducedRealisation a ℓ ϕ ξStar ∈ approxSpace ϕ X := mem_approxSpace_iff.mpr
    ⟨bestLinearParams a ℓ ϕ ξStar, ξStar, hξX, (reducedRealisation_def a ℓ ϕ ξStar).symm⟩
  refine le_antisymm (le_csInf ⟨_, _, hr_mem, rfl⟩ ?_)
    (csInf_le ⟨0, by rintro _ ⟨u, _, rfl⟩; exact energyNorm_nonneg _ _⟩ ⟨_, hr_mem, rfl⟩)
  rintro _ ⟨u, hu, rfl⟩; obtain ⟨w, η, hηX, rfl⟩ := mem_approxSpace_iff.mp hu
  have hK_le := hKeq ▸ discreteEnergyInf_le_discreteEnergy hα ha_coer ℓ ϕ w hηX
  rw [reducedRealisation_eq_exact_add_half_energyNorm_sq ha_symm hα ha_coer,
    discreteEnergy_eq_exact_add_half_energyNorm_sq ha_symm hα ha_coer] at hK_le
  have hsq : energyNorm a (reducedRealisation a ℓ ϕ ξStar - exactSolution hα ha_coer ℓ) ^ 2 ≤
      energyNorm a (realisation ϕ w η - exactSolution hα ha_coer ℓ) ^ 2 := by linarith only [hK_le]
  have habs := sq_le_sq.mp hsq; dsimp only
  rwa [abs_of_nonneg (energyNorm_nonneg a _), abs_of_nonneg (energyNorm_nonneg a _)] at habs
private lemma convexOn_segment_of_contDiffAt_deriv2_nonneg {XAmb : Type*}
    [NormedAddCommGroup XAmb] [NormedSpace ℝ XAmb] {f : XAmb → ℝ} {ξ ξStar : XAmb}
    (hf : ∀ η ∈ segment ℝ ξ ξStar, ContDiffAt ℝ 2 f η)
    (hf2 : ∀ η ∈ segment ℝ ξ ξStar, 0 ≤ fderiv ℝ (fderiv ℝ f) η (ξStar - ξ) (ξStar - ξ)) :
    ConvexOn ℝ (segment ℝ ξ ξStar) f := by
  let v := ξStar - ξ; let g : ℝ → ℝ := fun t ↦ f (ξ + t • v)
  have hx {a b : ℝ} (hab : a + b = 1) : a • ξ + b • ξStar = ξ + b • v := by
    rw [show a = 1 - b by linarith]; simp only [v, sub_smul, one_smul, smul_sub]; abel
  have hseg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ξ + t • v ∈ segment ℝ ξ ξStar :=
    ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, hx (sub_add_cancel 1 t)⟩
  have hg_c2 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ContDiffAt ℝ 2 g t :=
    (hf (ξ + t • v) (hseg t ht)).comp t
      (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt
  have hg_conv : ConvexOn ℝ (Icc (0 : ℝ) 1) g := by
    refine convexOn_of_deriv2_nonneg' (convex_Icc 0 1)
      (fun t ht ↦ ((hg_c2 t ht).differentiableAt (by norm_num)).differentiableWithinAt)
      (fun t ht ↦ (hg_c2 t ht).differentiableAt_deriv_two.differentiableWithinAt) fun t ht ↦ ?_
    have hcomp := TauCeti.iteratedDeriv_two_comp (𝕜 := ℝ) (γ := fun s : ℝ ↦ ξ + s • v) (t := t)
      (hf (ξ + t • v) (hseg t ht)) (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))
    rw [TauCeti.deriv_const_add_smul, TauCeti.iteratedDeriv_two_const_add_smul] at hcomp
    simp only [Pi.zero_apply, map_zero, add_zero, iteratedDeriv_succ, iteratedDeriv_zero] at hcomp
    rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply,
      show g = f ∘ fun s : ℝ ↦ ξ + s • v from rfl, hcomp]
    exact hf2 (ξ + t • v) (hseg t ht)
  refine ⟨convex_segment ξ ξStar, ?_⟩
  rintro x₁ ⟨a₁, b₁, ha₁, hb₁, hab₁, rfl⟩ x₂ ⟨a₂, b₂, ha₂, hb₂, hab₂, rfl⟩ c₁ c₂ hc₁ hc₂ hcsum
  have hcomb : c₁ • (a₁ • ξ + b₁ • ξStar) + c₂ • (a₂ • ξ + b₂ • ξStar) =
      ξ + (c₁ * b₁ + c₂ * b₂) • v := by
    rw [hx hab₁, hx hab₂, smul_add, smul_add, smul_smul, smul_smul]
    calc c₁ • ξ + (c₁ * b₁) • v + (c₂ • ξ + (c₂ * b₂) • v)
        = (c₁ + c₂) • ξ + (c₁ * b₁ + c₂ * b₂) • v := by rw [add_smul, add_smul]; abel
      _ = ξ + (c₁ * b₁ + c₂ * b₂) • v := by rw [hcsum, one_smul]
  rw [hcomb, hx hab₁, hx hab₂]
  simpa only [g, smul_eq_mul] using hg_conv.2 ⟨hb₁, by linarith⟩ ⟨hb₂, by linarith⟩ hc₁ hc₂ hcsum
section ConvexityMain
variable {U XAmb : Type*} {nL : ℕ} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup XAmb] [NormedSpace ℝ XAmb] {a : U →L[ℝ] U →L[ℝ] ℝ} {α : ℝ}
  (ha_symm : ∀ x y : U, a x y = a y x) (hα : 0 < α) (ha_coer : ∀ u : U, α * ‖u‖ ^ 2 ≤ a u u)
  (ℓ : StrongDual ℝ U) {ϕ : XAmb → Fin nL → U}
include ha_symm hα ha_coer ℓ
/-- `C^2` regularity of `bestLinearParams a ℓ ϕ` at `ξ` when `ϕ` is `C^2` at `ξ` and
`0 < gramMinEig ϕ ξ`. -/
theorem contDiffAt_bestLinearParams {ξ : XAmb} (hω : 0 < gramMinEig ϕ ξ)
    (hϕ : ∀ k : Fin nL, ContDiffAt ℝ 2 (fun η ↦ ϕ η k) ξ) :
    ContDiffAt ℝ 2 (bestLinearParams a ℓ ϕ) ξ := by
  have hA (i j : Fin nL) : ContDiffAt ℝ 2 (fun η ↦ stiffnessMatrix a ϕ η i j) ξ := by
    rw [show (fun η ↦ stiffnessMatrix a ϕ η i j) = fun η ↦ a (ϕ η j) (ϕ η i) by
      ext η; simp [stiffnessMatrix_apply]]
    exact a.isBoundedBilinearMap.contDiff.contDiffAt.comp ξ ((hϕ j).prodMk (hϕ i))
  have hdet_ne : (stiffnessMatrix a ϕ ξ).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_stiffnessMatrix_of_gramMinEig_pos ha_symm hα ha_coer hω)).ne_zero
  have hadj (i j : Fin nL) : ContDiffAt ℝ 2 (fun η ↦ (stiffnessMatrix a ϕ η).adjugate i j) ξ := by
    rw [show (fun η ↦ (stiffnessMatrix a ϕ η).adjugate i j) = fun η ↦
        ((stiffnessMatrix a ϕ η).updateRow j (Pi.single i 1)).det from
      funext fun _ ↦ Matrix.adjugate_apply _ i j]
    refine contDiffAt_matrix_det fun r s ↦ ?_
    by_cases hr : r = j
    · subst hr; simp [Matrix.updateRow_self, contDiffAt_const]
    · simp only [Matrix.updateRow_ne hr]; exact hA r s
  have hcoord (i : Fin nL) : ContDiffAt ℝ 2 (fun η ↦ bestLinearParams a ℓ ϕ η i) ξ := by
    rw [show (fun η ↦ bestLinearParams a ℓ ϕ η i) = fun η ↦ ∑ j : Fin nL,
        (stiffnessMatrix a ϕ η).det⁻¹ * (stiffnessMatrix a ϕ η).adjugate i j * ℓ (ϕ η j) by
      ext η; rw [bestLinearParams_def, Matrix.toEuclideanCLM_apply_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, loadVec_apply]]
    exact ContDiffAt.sum fun j _ ↦
      (((contDiffAt_matrix_det hA).inv hdet_ne).mul (hadj i j)).mul
        (ℓ.contDiff.contDiffAt.comp ξ (hϕ j))
  rw [show bestLinearParams a ℓ ϕ =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin nL ↦ ℝ)).symm ∘
        fun η i ↦ bestLinearParams a ℓ ϕ η i by ext η i; rfl]
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin nL ↦ ℝ)).symm.contDiff.contDiffAt.comp ξ
    (contDiffAt_pi.mpr hcoord)
/-- `C^2` regularity of `reducedRealisation a ℓ ϕ` at `ξ` when `ϕ` is `C^2` at `ξ` and
`0 < gramMinEig ϕ ξ`. -/
theorem contDiffAt_reducedRealisation {ξ : XAmb} (hω : 0 < gramMinEig ϕ ξ)
    (hϕ : ∀ k : Fin nL, ContDiffAt ℝ 2 (fun η ↦ ϕ η k) ξ) :
    ContDiffAt ℝ 2 (reducedRealisation a ℓ ϕ) ξ := by
  have hw := contDiffAt_bestLinearParams ha_symm hα ha_coer ℓ hω hϕ
  rw [show reducedRealisation a ℓ ϕ = fun η ↦ ∑ k : Fin nL, bestLinearParams a ℓ ϕ η k • ϕ η k by
    ext η; rw [reducedRealisation_def, realisation_def]]
  exact ContDiffAt.sum fun k _ ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt.comp ξ hw).smul (hϕ k)
section CompleteDomain
variable [CompleteSpace U] {X : Set XAmb}
/-- Lemma 8 (`\label{lem:convexity}`, `4.convergence.tex` line 398, Hessian form). -/
theorem fderiv_fderiv_reducedEnergy_ge {ξStar ξ : XAmb}
    (hξStar : ξStar ∈ bestNonlinearSet a ℓ ϕ X)
    (hr : ContDiffAt ℝ 2 (reducedRealisation a ℓ ϕ) ξ) (v : XAmb) :
    energyNorm a (fderiv ℝ (reducedRealisation a ℓ ϕ) ξ v) ^ 2 -
        (energyNorm a (reducedRealisation a ℓ ϕ ξ - reducedRealisation a ℓ ϕ ξStar) +
          sInf ((fun u ↦ energyNorm a (u - exactSolution hα ha_coer ℓ)) '' approxSpace ϕ X)) *
          energyNorm a (fderiv ℝ (fderiv ℝ (reducedRealisation a ℓ ϕ)) ξ v v) ≤
      fderiv ℝ (fderiv ℝ (reducedEnergy a ℓ ϕ)) ξ v v := by
  have hhess : fderiv ℝ (fderiv ℝ (reducedEnergy a ℓ ϕ)) ξ v v =
      a (fderiv ℝ (reducedRealisation a ℓ ϕ) ξ v) (fderiv ℝ (reducedRealisation a ℓ ϕ) ξ v) +
        a (reducedRealisation a ℓ ϕ ξ - exactSolution hα ha_coer ℓ)
          (fderiv ℝ (fderiv ℝ (reducedRealisation a ℓ ϕ)) ξ v v) := by
    rw [reducedEnergy_eq_comp a ℓ ϕ,
      TauCeti.fderiv_fderiv_comp_apply (contDiff_dirichletEnergy a ℓ).contDiffAt hr v v,
      fderiv_fderiv_dirichletEnergy_apply ha_symm ℓ,
      (hasFDerivAt_dirichletEnergy ha_symm ℓ (reducedRealisation a ℓ ϕ ξ)).fderiv,
      sub_apply, map_sub, sub_apply, ← apply_exactSolution hα ha_coer ℓ,
      ha_symm (exactSolution hα ha_coer ℓ)]
  have ha_psd : ∀ u : U, 0 ≤ a u u := (isCoercive_of_coercive hα ha_coer).apply_self_nonneg
  have hcs := abs_bilin_le_energyNorm_mul ha_symm ha_psd
    (reducedRealisation a ℓ ϕ ξ - exactSolution hα ha_coer ℓ)
    (fderiv ℝ (fderiv ℝ (reducedRealisation a ℓ ϕ)) ξ v v)
  have htri : energyNorm a (reducedRealisation a ℓ ϕ ξ - exactSolution hα ha_coer ℓ) ≤
      energyNorm a (reducedRealisation a ℓ ϕ ξ - reducedRealisation a ℓ ϕ ξStar) +
        energyNorm a (reducedRealisation a ℓ ϕ ξStar - exactSolution hα ha_coer ℓ) := by
    simpa only [sub_add_sub_cancel] using energyNorm_add_le ha_symm ha_psd
      (reducedRealisation a ℓ ϕ ξ - reducedRealisation a ℓ ϕ ξStar)
      (reducedRealisation a ℓ ϕ ξStar - exactSolution hα ha_coer ℓ)
  rw [energyNorm_reducedRealisation_sub_exactSolution_eq_sInf ha_symm hα ha_coer ℓ hξStar] at htri
  have hmul := mul_le_mul_of_nonneg_right htri (energyNorm_nonneg a
    (fderiv ℝ (fderiv ℝ (reducedRealisation a ℓ ϕ)) ξ v v))
  rw [hhess, ← energyNorm_sq (ha_psd _)]; linarith only [hmul, (neg_le_abs _).trans hcs]
/-- Lemma 8 (`\label{lem:convexity}`, `4.convergence.tex` line 398, directional 2nd-deriv form). -/
theorem secondDeriv_reducedEnergy_ge {ξStar ξ : XAmb}
    (hξStar : ξStar ∈ bestNonlinearSet a ℓ ϕ X)
    (hr : ContDiffAt ℝ 2 (reducedRealisation a ℓ ϕ) ξ) (v : XAmb) :
    deriv (deriv (fun t : ℝ ↦ reducedEnergy a ℓ ϕ (ξ + t • v))) 0 ≥
      energyNorm a (fderiv ℝ (reducedRealisation a ℓ ϕ) ξ v) ^ 2 -
        (energyNorm a (reducedRealisation a ℓ ϕ ξ - reducedRealisation a ℓ ϕ ξStar) +
          sInf ((fun u ↦ energyNorm a (u - exactSolution hα ha_coer ℓ)) '' approxSpace ϕ X)) *
          energyNorm a (fderiv ℝ (fderiv ℝ (reducedRealisation a ℓ ϕ)) ξ v v) := by
  have hline := TauCeti.iteratedDeriv_two_comp (𝕜 := ℝ) (f := reducedEnergy a ℓ ϕ)
    (γ := fun t : ℝ ↦ ξ + t • v) (t := 0)
    (by rw [zero_smul, add_zero, reducedEnergy_eq_comp a ℓ ϕ]
        exact (contDiff_dirichletEnergy a ℓ).contDiffAt.comp ξ hr)
    (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))
  rw [TauCeti.deriv_const_add_smul, TauCeti.iteratedDeriv_two_const_add_smul] at hline
  simp only [zero_smul, add_zero, Pi.zero_apply, ContinuousLinearMap.map_zero,
    iteratedDeriv_succ, iteratedDeriv_zero] at hline
  change _ ≤ deriv (deriv (fun t : ℝ ↦ reducedEnergy a ℓ ϕ (ξ + t • v))) 0
  rw [show (fun t : ℝ ↦ reducedEnergy a ℓ ϕ (ξ + t • v)) =
      reducedEnergy a ℓ ϕ ∘ fun t : ℝ ↦ ξ + t • v from rfl, hline]
  exact fderiv_fderiv_reducedEnergy_ge ha_symm hα ha_coer ℓ hξStar hr v
/-- Quantitative curvature dominance on `Λ_ψ★(ρ)` implies directional convexity of `K^red` on
`Λ_ψ★(ρ)` (`4.convergence.tex` lines 411–417). -/
theorem isDirectionallyConvexOn_bregmanBasin_of_curvature {ω_min μ Lϕ ρ : ℝ} {ψ : XAmb → ℝ}
    (hω_pos : 0 < ω_min) (hω : ∀ ζ ∈ X, ω_min ≤ gramMinEig ϕ ζ)
    (hϕ_bdd : BddAbove ((fun ζ ↦ basisNorm (ϕ ζ)) '' X)) (hLϕ : 0 ≤ Lϕ)
    (hϕ_lip : ∀ ζ₁ ∈ X, ∀ ζ₂ ∈ X, basisNorm (fun k ↦ ϕ ζ₁ k - ϕ ζ₂ k) ≤ Lϕ * ‖ζ₁ - ζ₂‖)
    (hμ : 0 < μ) (hψ_sc : StrongConvexOn X μ ψ) (hψ_diff : ∀ ζ ∈ X, DifferentiableAt ℝ ψ ζ)
    (hcurv : ∀ ξ ∈ bregmanBasin a ℓ ϕ X ψ ρ, ∃ ξStar ∈ bregmanProjBest a ℓ ϕ X ψ ξ,
      (∀ η ∈ segment ℝ ξ ξStar, ContDiffAt ℝ 2 (reducedRealisation a ℓ ϕ) η) ∧
      ∀ η ∈ segment ℝ ξ ξStar, (2 * (1 + maxConditionBound a α ϕ X ω_min) * Real.sqrt ‖a‖ *
          (‖ℓ‖ / (α * ω_min)) * basisSupNorm ϕ X * Lϕ * Real.sqrt (2 * ρ / μ) +
        sInf ((fun u ↦ energyNorm a (u - exactSolution hα ha_coer ℓ)) '' approxSpace ϕ X)) *
          energyNorm a (fderiv ℝ (fderiv ℝ (reducedRealisation a ℓ ϕ)) η (ξStar - ξ) (ξStar - ξ)) ≤
        energyNorm a (fderiv ℝ (reducedRealisation a ℓ ϕ) η (ξStar - ξ)) ^ 2) :
    IsDirectionallyConvexOn a ℓ ϕ X ψ (bregmanBasin a ℓ ϕ X ψ ρ) := by
  rw [isDirectionallyConvexOn_iff]; intro ξ hξ
  obtain ⟨hξX, hδρ⟩ := mem_bregmanBasin_iff.mp hξ
  obtain ⟨ξStar, hξStar, hr_c2, hdom⟩ := hcurv ξ hξ
  refine ⟨ξStar, hξStar, ?_⟩
  obtain ⟨hξStar_best, hD_eq⟩ := mem_bregmanProjBest_iff.mp hξStar
  have hξStarX : ξStar ∈ X := ((mem_bestNonlinearSet_iff (a := a)).mp hξStar_best).1
  have hX_conv : Convex ℝ X := (hψ_sc.convexOn fun _ ↦ by positivity).1
  have hquad := Optimization.bregmanDivergence_ge_half_mul_norm_sq hψ_sc hξStarX hξX
    (hψ_diff ξ hξX)
  rw [hD_eq] at hquad
  have hnorm_sq : ‖ξ - ξStar‖ ^ 2 ≤ 2 * ρ / μ := by rw [norm_sub_rev, le_div_iff₀ hμ]; linarith
  have hnorm_le : ‖ξ - ξStar‖ ≤ Real.sqrt (2 * ρ / μ) :=
    (Real.sqrt_sq (norm_nonneg (ξ - ξStar))) ▸ Real.sqrt_le_sqrt hnorm_sq
  have hκ_nn := maxConditionBound_nonneg (a := a) hα hω_pos ϕ X
  have hC_nn : 0 ≤ 2 * (1 + maxConditionBound a α ϕ X ω_min) * (‖ℓ‖ / (α * ω_min)) *
      basisSupNorm ϕ X := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith [hκ_nn]))
    (div_nonneg (norm_nonneg ℓ) (mul_pos hα hω_pos).le)) basisSupNorm_nonneg
  refine convexOn_segment_of_contDiffAt_deriv2_nonneg (fun η hη ↦ by
    rw [reducedEnergy_eq_comp a ℓ ϕ]; exact (contDiff_dirichletEnergy a ℓ).contDiffAt.comp η
      (hr_c2 η hη)) fun η hη ↦ ?_
  have hηX : η ∈ X := hX_conv.segment_subset hξX hξStarX hη
  have hη_dist : ‖η - ξStar‖ ≤ Real.sqrt (2 * ρ / μ) := by
    rcases hη with ⟨s, t, hs, ht, hst, rfl⟩
    have hsub : s • ξ + t • ξStar - ξStar = s • (ξ - ξStar) := by
      calc s • ξ + t • ξStar - ξStar = s • ξ + t • ξStar - (s + t) • ξStar := by rw [hst, one_smul]
        _ = s • (ξ - ξStar) := by simp only [add_smul, smul_sub]; abel
    rw [hsub, norm_smul, Real.norm_of_nonneg hs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans hnorm_le
  have hE_le : energyNorm a (reducedRealisation a ℓ ϕ η - reducedRealisation a ℓ ϕ ξStar) ≤
      2 * (1 + maxConditionBound a α ϕ X ω_min) * Real.sqrt ‖a‖ * (‖ℓ‖ / (α * ω_min)) *
        basisSupNorm ϕ X * Lϕ * Real.sqrt (2 * ρ / μ) :=
    ((energyNorm_le_sqrt_opNorm_mul_norm a _).trans (mul_le_mul_of_nonneg_left
      ((norm_reducedRealisation_sub_le hα ha_coer ha_symm ℓ hω_pos hω hϕ_bdd hηX hξStarX).trans
        (mul_le_mul_of_nonneg_left ((hϕ_lip η hηX ξStar hξStarX).trans
          (mul_le_mul_of_nonneg_left hη_dist hLϕ)) hC_nn))
      (Real.sqrt_nonneg _))).trans_eq (by ring)
  have hge := fderiv_fderiv_reducedEnergy_ge ha_symm hα ha_coer ℓ hξStar_best (hr_c2 η hη)
    (ξStar - ξ)
  have hmul := mul_le_mul_of_nonneg_right (add_le_add_right hE_le
      (sInf ((fun u ↦ energyNorm a (u - exactSolution hα ha_coer ℓ)) '' approxSpace ϕ X)))
    (energyNorm_nonneg a (fderiv ℝ (fderiv ℝ (reducedRealisation a ℓ ϕ)) η (ξStar - ξ) (ξStar - ξ)))
  linarith only [hge, hmul, hdom η hη]
end CompleteDomain
end ConvexityMain
end Lemma8Convexity
end Papers.arxiv_2508_17687
