module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabiana Camattari, Sabrina Guastavino,
   Francesco Marchetti, and Emma Perracchione, "Feature Understanding and Sparsity Enhancement
   via 2-Layered kernel machines (2L-FUSE)", arXiv:2509.07806 (v1),
   https://arxiv.org/abs/2509.07806v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.ScatteredData.MaternKernel
public import PaperLib.NumericalAnalysis.ScatteredData.PowerFunctionBound
public import Papers.arxiv_2509_07806.KernelOps

import Papers.arxiv_2509_07806.InteriorConeBound

/-!
# Two-Layered Native-Space Isometric Isomorphisms and Convergence Bounds

Section 2 (lines 233–290) and Section 3 / Subsec. 3.1 (lines 323–374) of
`MainArXive.tex` (`arXiv:2509.07806v1`) on
`EuclideanSpace ℝ (Fin d)`: RKHS bridge, nodal-subspace uniqueness, exact interpolant norm,
general bounded/compact interior-cone fill-distance convergence bounds, native-space isometric
isomorphisms `pullbackNativeEquiv` and `twoLayeredNativeEquiv`, and repaired 2L convergence bounds
(instantiations, non-convex L-shaped witness, and Prop. 3.1 counterexample live in
`Instantiations`).
Proposition 3.1 (line 332) writes $\sqrt{\boldsymbol{f}^{\intercal}
\mathsf{K}_{\mathsf{\Sigma}}^{-1} \boldsymbol{f}}$ instead of $\|f\|$ (or $\|f -
s_{\mathsf{\Sigma}}\|$) because line 373 equates $\|f\|$ with $\|s_{\mathsf{\Sigma}}\|$ (iff
$f \in V_{\mathsf{\Sigma}}(X)$, `norm_eq_sqrt_dotProduct_iff_mem_nodalSubspace`); replacing that
factor by $\|f\|$ or $\|f - s_{\mathsf{\Sigma}}\|$ repairs the bound.
-/

public section
noncomputable section
namespace Papers.arxiv_2509_07806
open Matrix Set RadialBasis
open scoped BigOperators InnerProductSpace Matrix Topology
/-- `Matrix.IsStrictlyPosDefKernel K` holds iff `Matrix.PosDef K` holds. -/
theorem isStrictlyPosDefKernel_iff_posDef {Ω : Type*} {K : Ω → Ω → ℝ} :
    IsStrictlyPosDefKernel K ↔ Matrix.PosDef K :=
  ⟨fun hK ↦ hK.posDef_of_injective Function.injective_id,
    fun hK ↦ isStrictlyPosDefKernel_iff_forall_posDef.mpr fun _ _ hx ↦ hK.submatrix hx⟩
/-- `unitCube d` has nonempty interior in `EuclideanSpace ℝ (Fin d)`. -/
theorem nonempty_interior_unitCube (d : ℕ) : (interior (unitCube d)).Nonempty := by
  rw [unitCube_def]; exact Metric.nonempty_interior_Icc_pi d

/-! ### 1. Section 2 Preliminaries: Native-Space Interpolants, Norms, and Error Bounds -/
section Section2Bridge
variable {Ω ι : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H Ω ℝ]
/-- Equivalence between `kernelCollocMatrix κ x` and `RKHS.collocationMatrix H x`. -/
theorem kernelCollocMatrix_eq_rkhs {κ : Ω → Ω → ℝ}
    (hκ_eq : ∀ a b : Ω, RKHS.kernel H a b 1 = κ a b) (x : ι → Ω) :
    kernelCollocMatrix κ x = RKHS.collocationMatrix H x := by
  ext i j; rw [kernelCollocMatrix_apply, RKHS.collocationMatrix_apply, hκ_eq]
/-- Equivalence between `nodalCoeffs κ x fVec` and `RKHS.interpCoeffs H x fVec`. -/
theorem nodalCoeffs_eq_rkhs [Fintype ι] [DecidableEq ι] {κ : Ω → Ω → ℝ}
    (hκ_eq : ∀ a b : Ω, RKHS.kernel H a b 1 = κ a b) (x : ι → Ω) (fVec : ι → ℝ) :
    nodalCoeffs κ x fVec = RKHS.interpCoeffs H x fVec := by
  rw [nodalCoeffs_def, RKHS.interpCoeffs_def, kernelCollocMatrix_eq_rkhs hκ_eq x]
/-- Equivalence between `nodalInterpolant κ x fVec z` and `RKHS.kernelInterpolant H x fVec z`. -/
theorem nodalInterpolant_eq_rkhs [Fintype ι] [DecidableEq ι] {κ : Ω → Ω → ℝ}
    (hκ_eq : ∀ a b : Ω, RKHS.kernel H a b 1 = κ a b) (x : ι → Ω) (fVec : ι → ℝ) (z : Ω) :
    nodalInterpolant κ x fVec z = RKHS.kernelInterpolant H x fVec z := by
  rw [nodalInterpolant_eq_dotProduct_mulVec, RKHS.kernelInterpolant_apply_eq_dotProduct,
    kernelCollocMatrix_eq_rkhs hκ_eq x]; congr 1; ext i; exact (hκ_eq z (x i)).symm
end Section2Bridge

section Section2Euclidean
variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Ω ℝ]
  {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
private lemma kernelCollocMatrix_subtype_eq_rkhs {ι : Type*}
    (hκ_eq : ∀ a b : Ω, RKHS.kernel H a b 1 = κ a.1 b.1) (x : ι → Ω) :
    kernelCollocMatrix κ (fun i ↦ (x i).1) = RKHS.collocationMatrix H x := by
  ext i j; rw [kernelCollocMatrix_apply, RKHS.collocationMatrix_apply, hκ_eq]
/-- On `Ω`, `nodalInterpolant` on `(x ·).1` coincides with `RKHS.kernelInterpolant H x`. -/
theorem nodalInterpolant_subtype_eq_rkhs {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hκ_eq : ∀ a b : Ω, RKHS.kernel H a b 1 = κ a.1 b.1) (x : ι → Ω) (fVec : ι → ℝ) (z : Ω) :
    nodalInterpolant κ (fun i ↦ (x i).1) fVec z.1 = RKHS.kernelInterpolant H x fVec z := by
  rw [nodalInterpolant_eq_dotProduct_mulVec, RKHS.kernelInterpolant_apply_eq_dotProduct,
    kernelCollocMatrix_subtype_eq_rkhs hκ_eq x]; congr 1; ext i; exact (hκ_eq z (x i)).symm
/-- Orthogonal projection $s = \Pi_{V(X)}(f)$ when `(RKHS.collocationMatrix H x).PosDef`. -/
theorem nodalInterpolant_eq_starProjection {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hκ_eq : ∀ a b : Ω, RKHS.kernel H a b 1 = κ a.1 b.1) {x : ι → Ω}
    (hK : (RKHS.collocationMatrix H x).PosDef) (f : H) (z : Ω) :
    nodalInterpolant κ (fun i ↦ (x i).1) (fun i ↦ f (x i)) z.1 =
      ((RKHS.nodalSubspace H x).starProjection f) z := by
  rw [nodalInterpolant_subtype_eq_rkhs hκ_eq, RKHS.kernelInterpolant_eq_starProjection hK f]
/-- Interpolation condition $s(x_j) = f(x_j)$ when `(RKHS.collocationMatrix H x).PosDef`. -/
theorem nodalInterpolant_interp_cond {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hκ_eq : ∀ a b : Ω, RKHS.kernel H a b 1 = κ a.1 b.1) {x : ι → Ω}
    (hK : (RKHS.collocationMatrix H x).PosDef) (f : H) (j : ι) :
    nodalInterpolant κ (fun i ↦ (x i).1) (fun i ↦ f (x i)) (x j).1 = f (x j) := by
  rw [nodalInterpolant_subtype_eq_rkhs hκ_eq, RKHS.kernelInterpolant_apply_node hK]
/-- Every `f ∈ RKHS.nodalSubspace H x` equals its nodal interpolant. -/
theorem eq_kernelInterpolant_of_mem_nodalSubspace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι → Ω} (hK : (RKHS.collocationMatrix H x).PosDef) {f : H}
    (hf : f ∈ RKHS.nodalSubspace H x) : f = RKHS.kernelInterpolant H x (fun i ↦ f (x i)) := by
  rw [RKHS.kernelInterpolant_eq_starProjection hK f]
  exact (Submodule.eq_starProjection_of_mem_of_inner_eq_zero hf
    (fun _ _ ↦ by rw [sub_self, inner_zero_left])).symm
/-- Uniqueness of `RKHS.kernelInterpolant H x fVec` inside `RKHS.nodalSubspace H x`. -/
theorem eq_kernelInterpolant_of_mem_nodalSubspace_of_eval_eq {ι : Type*} [Fintype ι]
    [DecidableEq ι] {x : ι → Ω} (hK : (RKHS.collocationMatrix H x).PosDef) {s : H}
    (hs : s ∈ RKHS.nodalSubspace H x) {fVec : ι → ℝ} (h_eval : ∀ j, s (x j) = fVec j) :
    s = RKHS.kernelInterpolant H x fVec := by
  have heq : (fun i ↦ s (x i)) = fVec := funext h_eval
  rw [← heq]; exact eq_kernelInterpolant_of_mem_nodalSubspace hK hs
/-- Pointwise uniqueness of `nodalInterpolant` inside `RKHS.nodalSubspace H x`. -/
theorem eq_nodalInterpolant_of_mem_nodalSubspace_of_eval_eq {ι : Type*} [Fintype ι]
    [DecidableEq ι] (hκ_eq : ∀ a b : Ω, RKHS.kernel H a b 1 = κ a.1 b.1) {x : ι → Ω}
    (hK : (RKHS.collocationMatrix H x).PosDef) {s : H} (hs : s ∈ RKHS.nodalSubspace H x)
    {fVec : ι → ℝ} (h_eval : ∀ j, s (x j) = fVec j) (z : Ω) :
    s z = nodalInterpolant κ (fun i ↦ (x i).1) fVec z.1 := by
  rw [nodalInterpolant_subtype_eq_rkhs hκ_eq,
    eq_kernelInterpolant_of_mem_nodalSubspace_of_eval_eq hK hs h_eval]
/-- Exact norm $\|s_{X, f}\| = \sqrt{\boldsymbol{f}^{\intercal} \mathsf{K}^{-1} \boldsymbol{f}}$. -/
theorem norm_kernelInterpolant_eq_sqrt_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hκ_eq : ∀ a b : Ω, RKHS.kernel H a b 1 = κ a.1 b.1) {x : ι → Ω}
    (hK : (RKHS.collocationMatrix H x).PosDef) (fVec : ι → ℝ) :
    ‖RKHS.kernelInterpolant H x fVec‖ =
      Real.sqrt (dotProduct fVec ((kernelCollocMatrix κ (fun i ↦ (x i).1))⁻¹ *ᵥ fVec)) := by
  rw [kernelCollocMatrix_subtype_eq_rkhs hκ_eq x, RKHS.norm_kernelInterpolant hK fVec]
/-- Equality $\|f\| = \sqrt{\boldsymbol{f}|_X^{\intercal} \mathsf{K}^{-1} \boldsymbol{f}|_X}$
holds iff `f ∈ RKHS.nodalSubspace H x`. -/
theorem norm_eq_sqrt_dotProduct_iff_mem_nodalSubspace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hκ_eq : ∀ a b : Ω, RKHS.kernel H a b 1 = κ a.1 b.1) {x : ι → Ω}
    (hK : (RKHS.collocationMatrix H x).PosDef) (f : H) :
    ‖f‖ = Real.sqrt (dotProduct (fun i ↦ f (x i))
        ((kernelCollocMatrix κ (fun i ↦ (x i).1))⁻¹ *ᵥ fun i ↦ f (x i))) ↔
      f ∈ RKHS.nodalSubspace H x := by
  rw [kernelCollocMatrix_subtype_eq_rkhs hκ_eq x, ← RKHS.norm_kernelInterpolant hK]
  refine ⟨fun hnorm ↦ ?_, fun hf ↦ by rw [← eq_kernelInterpolant_of_mem_nodalSubspace hK hf]⟩
  have hsub := RKHS.norm_sub_kernelInterpolant_sq hK f
  rw [← RKHS.norm_kernelInterpolant_sq hK (fun i ↦ f (x i)), ← congrArg (· ^ 2) hnorm, sub_self,
    sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hsub
  exact hsub ▸ RKHS.kernelInterpolant_mem_nodalSubspace H x (fun i ↦ f (x i))
/-- Pointwise residual power-function bound $|f(z) - s(z)| \le P_X(z) \|f - s\|_{\mathcal{H}}$. -/
theorem abs_sub_nodalInterpolant_le_powerFunction_mul_norm_sub {ι : Type*} [Fintype ι]
    [DecidableEq ι] (hκ_eq : ∀ a b : Ω, RKHS.kernel H a b 1 = κ a.1 b.1) {x : ι → Ω}
    (hK : (RKHS.collocationMatrix H x).PosDef) (f : H) (z : Ω) :
    |f z - nodalInterpolant κ (fun i ↦ (x i).1) (fun i ↦ f (x i)) z.1| ≤
      RKHS.powerFunction H x z * ‖f - RKHS.kernelInterpolant H x (fun i ↦ f (x i))‖ := by
  rw [nodalInterpolant_subtype_eq_rkhs hκ_eq]
  exact RKHS.abs_sub_apply_le_powerFunction_mul_norm_sub
    (RKHS.kernelInterpolant_apply_node hK (fun i ↦ f (x i))) z
/-- Pointwise native-norm power-function bound $|f(z) - s(z)| \le P_X(z) \|f\|_{\mathcal{H}}$. -/
theorem abs_sub_nodalInterpolant_le_powerFunction_mul_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hκ_eq : ∀ a b : Ω, RKHS.kernel H a b 1 = κ a.1 b.1) {x : ι → Ω}
    (hK : (RKHS.collocationMatrix H x).PosDef) (f : H) (z : Ω) :
    |f z - nodalInterpolant κ (fun i ↦ (x i).1) (fun i ↦ f (x i)) z.1| ≤
      RKHS.powerFunction H x z * ‖f‖ := by
  rw [nodalInterpolant_subtype_eq_rkhs hκ_eq]
  exact RKHS.abs_sub_apply_le_powerFunction_mul_norm
    (RKHS.kernelInterpolant_mem_nodalSubspace H x _)
    (RKHS.kernelInterpolant_apply_node hK (fun i ↦ f (x i))) z
/-- Global $C^m$ fill-distance convergence bound on bounded interior-cone domains `Ω` when `κ` is
$C^m$ on `closure Ω ×ˢ closure Ω`. -/
theorem exists_abs_sub_nodalInterpolant_le_fillDistance_rpow_of_isBounded [NeZero d] {m : ℕ}
    (hm : 1 ≤ m) {R θ : ℝ} (hbdd : Bornology.IsBounded Ω)
    (hcone : Metric.HasInteriorConeCondition R θ Ω)
    (hκ_eq : ∀ a b : Ω, RKHS.kernel H a b 1 = κ a.1 b.1)
    (hκ_smooth : ContDiffOn ℝ m (Function.uncurry κ) (closure Ω ×ˢ closure Ω)) :
    ∃ h₀ > 0, ∃ C > 0, ∀ {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] (x : ι → Ω),
      (RKHS.collocationMatrix H x).PosDef →
      Metric.fillDistance (Set.range fun j ↦ (x j).1) Ω ≤ h₀ → ∀ (f : H) (y : Ω),
        |f y - nodalInterpolant κ (fun j ↦ (x j).1) (fun j ↦ f (x j)) y.1| ≤
          C * (Metric.fillDistance (Set.range fun j ↦ (x j).1) Ω) ^ ((m : ℝ) / 2) * ‖f‖ := by
  obtain ⟨h₀, hh₀, C₂, _, C₁, hC₁, hpow⟩ :=
    exists_powerFunction_le_fillDistance_rpow_of_isBounded_interiorCone hm hbdd hcone hκ_eq
      hκ_smooth
  refine ⟨h₀, hh₀, C₁ * max (Real.sqrt (secondArgDerivMax m Ω Ω κ)) 1,
    mul_pos hC₁ (lt_of_lt_of_le zero_lt_one (le_max_right _ _)), fun {ι} _ _ _ x hK hh f y ↦ ?_⟩
  have hsqrt : Real.sqrt (secondArgDerivMax m Ω (Ω ∩ Metric.ball y.1
      (C₂ * Metric.fillDistance (Set.range fun j ↦ (x j).1) Ω)) κ) ≤
      max (Real.sqrt (secondArgDerivMax m Ω Ω κ)) 1 :=
    (Real.sqrt_le_sqrt (secondArgDerivMax_mono Set.inter_subset_left fun β ↦
      bddAbove_multiDerivWithin_secondArg_of_isBounded_interiorCone hbdd hcone Subset.rfl β
        hκ_smooth)).trans (le_max_left _ _)
  have hbound : RKHS.powerFunction H x y ≤ C₁ * max (Real.sqrt (secondArgDerivMax m Ω Ω κ)) 1 *
      (Metric.fillDistance (Set.range fun j ↦ (x j).1) Ω) ^ ((m : ℝ) / 2) :=
    (hpow x hh y).trans ((mul_le_mul_of_nonneg_left hsqrt
      (mul_nonneg hC₁.le (Real.rpow_nonneg (Metric.fillDistance_nonneg _ _) _))).trans_eq
      (by ring))
  exact (abs_sub_nodalInterpolant_le_powerFunction_mul_norm hκ_eq hK f y).trans
    (mul_le_mul_of_nonneg_right hbound (norm_nonneg _))

/-- Global $C^m$ fill-distance convergence bound on compact interior-cone domains `Ω`. -/
theorem exists_abs_sub_nodalInterpolant_le_fillDistance_rpow [NeZero d] {m : ℕ} (hm : 1 ≤ m)
    {R θ : ℝ} (hcomp : IsCompact Ω) (hcone : Metric.HasInteriorConeCondition R θ Ω)
    (hκ_eq : ∀ a b : Ω, RKHS.kernel H a b 1 = κ a.1 b.1)
    (hκ_smooth : ContDiffOn ℝ m (Function.uncurry κ) (Ω ×ˢ Ω)) :
    ∃ h₀ > 0, ∃ C > 0, ∀ {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] (x : ι → Ω),
      (RKHS.collocationMatrix H x).PosDef →
      Metric.fillDistance (Set.range fun j ↦ (x j).1) Ω ≤ h₀ → ∀ (f : H) (y : Ω),
        |f y - nodalInterpolant κ (fun j ↦ (x j).1) (fun j ↦ f (x j)) y.1| ≤
          C * (Metric.fillDistance (Set.range fun j ↦ (x j).1) Ω) ^ ((m : ℝ) / 2) * ‖f‖ :=
  exists_abs_sub_nodalInterpolant_le_fillDistance_rpow_of_isBounded hm hcomp.isBounded hcone hκ_eq
    (by rwa [hcomp.isClosed.closure_eq])

/-- Global $C^m$ fill-distance convergence bound on compact convex `Ω` with nonempty interior. -/
theorem exists_abs_sub_nodalInterpolant_le_fillDistance_rpow_of_convex [NeZero d] {m : ℕ}
    (hm : 1 ≤ m) (hcomp : IsCompact Ω) (hconv : Convex ℝ Ω) (hint : (interior Ω).Nonempty)
    (hκ_eq : ∀ a b : Ω, RKHS.kernel H a b 1 = κ a.1 b.1)
    (hκ_smooth : ContDiffOn ℝ m (Function.uncurry κ) (Ω ×ˢ Ω)) :
    ∃ h₀ > 0, ∃ C > 0, ∀ {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] (x : ι → Ω),
      (RKHS.collocationMatrix H x).PosDef →
      Metric.fillDistance (Set.range fun j ↦ (x j).1) Ω ≤ h₀ → ∀ (f : H) (y : Ω),
        |f y - nodalInterpolant κ (fun j ↦ (x j).1) (fun j ↦ f (x j)) y.1| ≤
          C * (Metric.fillDistance (Set.range fun j ↦ (x j).1) Ω) ^ ((m : ℝ) / 2) * ‖f‖ := by
  obtain ⟨_, _, _, _, hcone⟩ := hconv.exists_hasInteriorConeCondition hcomp.isBounded hint
  exact exists_abs_sub_nodalInterpolant_le_fillDistance_rpow hm hcomp hcone hκ_eq hκ_smooth

/-- Global $C^{2\gamma}$ fill-distance error bound on bounded interior-cone domains `Ω` when `κ` is
$C^{2\gamma}$ on `closure Ω ×ˢ closure Ω`. -/
theorem exists_abs_sub_nodalInterpolant_le_fillDistance_pow_of_isBounded [NeZero d] {γ : ℕ}
    (hγ : 1 ≤ γ) {R θ : ℝ} (hbdd : Bornology.IsBounded Ω)
    (hcone : Metric.HasInteriorConeCondition R θ Ω)
    (hκ_eq : ∀ a b : Ω, RKHS.kernel H a b 1 = κ a.1 b.1)
    (hκ_smooth : ContDiffOn ℝ (2 * γ : ℕ) (Function.uncurry κ) (closure Ω ×ˢ closure Ω)) :
    ∃ h₀ > 0, ∃ C > 0, ∀ {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] (x : ι → Ω),
      (RKHS.collocationMatrix H x).PosDef →
      Metric.fillDistance (Set.range fun j ↦ (x j).1) Ω ≤ h₀ → ∀ (f : H) (y : Ω),
        |f y - nodalInterpolant κ (fun j ↦ (x j).1) (fun j ↦ f (x j)) y.1| ≤
          C * (Metric.fillDistance (Set.range fun j ↦ (x j).1) Ω) ^ γ * ‖f‖ := by
  obtain ⟨h₀, hh₀, C, hC, hbound⟩ :=
    exists_abs_sub_nodalInterpolant_le_fillDistance_rpow_of_isBounded (by omega : 1 ≤ 2 * γ)
      hbdd hcone hκ_eq hκ_smooth
  exact ⟨h₀, hh₀, C, hC, fun x hK hh f y ↦ (hbound x hK hh f y).trans_eq
    (by rw [show ((2 * γ : ℕ) : ℝ) / 2 = (γ : ℝ) by push_cast; ring, Real.rpow_natCast])⟩

/-- Global $C^{2\gamma}$ fill-distance error bound on compact interior-cone domains `Ω`. -/
theorem exists_abs_sub_nodalInterpolant_le_fillDistance_pow [NeZero d] {γ : ℕ} (hγ : 1 ≤ γ)
    {R θ : ℝ} (hcomp : IsCompact Ω) (hcone : Metric.HasInteriorConeCondition R θ Ω)
    (hκ_eq : ∀ a b : Ω, RKHS.kernel H a b 1 = κ a.1 b.1)
    (hκ_smooth : ContDiffOn ℝ (2 * γ : ℕ) (Function.uncurry κ) (Ω ×ˢ Ω)) :
    ∃ h₀ > 0, ∃ C > 0, ∀ {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] (x : ι → Ω),
      (RKHS.collocationMatrix H x).PosDef →
      Metric.fillDistance (Set.range fun j ↦ (x j).1) Ω ≤ h₀ → ∀ (f : H) (y : Ω),
        |f y - nodalInterpolant κ (fun j ↦ (x j).1) (fun j ↦ f (x j)) y.1| ≤
          C * (Metric.fillDistance (Set.range fun j ↦ (x j).1) Ω) ^ γ * ‖f‖ :=
  exists_abs_sub_nodalInterpolant_le_fillDistance_pow_of_isBounded hγ hcomp.isBounded hcone hκ_eq
    (by rwa [hcomp.isClosed.closure_eq])

/-- Global $C^{2\gamma}$ fill-distance error bound on compact convex `Ω` with nonempty interior. -/
theorem exists_abs_sub_nodalInterpolant_le_fillDistance_pow_of_convex [NeZero d] {γ : ℕ}
    (hγ : 1 ≤ γ) (hcomp : IsCompact Ω) (hconv : Convex ℝ Ω) (hint : (interior Ω).Nonempty)
    (hκ_eq : ∀ a b : Ω, RKHS.kernel H a b 1 = κ a.1 b.1)
    (hκ_smooth : ContDiffOn ℝ (2 * γ : ℕ) (Function.uncurry κ) (Ω ×ˢ Ω)) :
    ∃ h₀ > 0, ∃ C > 0, ∀ {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] (x : ι → Ω),
      (RKHS.collocationMatrix H x).PosDef →
      Metric.fillDistance (Set.range fun j ↦ (x j).1) Ω ≤ h₀ → ∀ (f : H) (y : Ω),
        |f y - nodalInterpolant κ (fun j ↦ (x j).1) (fun j ↦ f (x j)) y.1| ≤
          C * (Metric.fillDistance (Set.range fun j ↦ (x j).1) Ω) ^ γ * ‖f‖ := by
  obtain ⟨_, _, _, _, hcone⟩ := hconv.exists_hasInteriorConeCondition hcomp.isBounded hint
  exact exists_abs_sub_nodalInterpolant_le_fillDistance_pow hγ hcomp hcone hκ_eq hκ_smooth
end Section2Euclidean

/-! ### 2. Canonical Native Spaces and Isometric Isomorphism Under Invertible Linear Maps -/

section DomainEquiv
variable {d : ℕ}
/-- Linearly mapped domain $\Psi = S(\Omega)$ inside `EuclideanSpace ℝ (Fin d)`. -/
abbrev mappedDomain (S : Matrix (Fin d) (Fin d) ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d)) := (Matrix.toEuclideanLin S) '' Ω
theorem mappedDomain_def (S : Matrix (Fin d) (Fin d) ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    mappedDomain S Ω = (Matrix.toEuclideanLin S) '' Ω := rfl
/-- Linearly mapped node family `j ↦ Matrix.toEuclideanLin S (x j).1` for `x : ι → Ω`. -/
abbrev mappedNodes {Ω : Set (EuclideanSpace ℝ (Fin d))} {ι : Type*}
    (S : Matrix (Fin d) (Fin d) ℝ) (x : ι → Ω) : ι → EuclideanSpace ℝ (Fin d) :=
  fun j ↦ Matrix.toEuclideanLin S (x j).1
theorem mappedNodes_def {Ω : Set (EuclideanSpace ℝ (Fin d))} {ι : Type*}
    (S : Matrix (Fin d) (Fin d) ℝ) (x : ι → Ω) :
    mappedNodes S x = fun j ↦ Matrix.toEuclideanLin S (x j).1 := rfl
/-- Local second-argument derivative bound $C_\kappa(S y)$ on `mappedDomain S Ω ∩ ball (S y) r`. -/
abbrev mappedDerivMax (m : ℕ) (S : Matrix (Fin d) (Fin d) ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) (r : ℝ) : ℝ :=
  secondArgDerivMax m (mappedDomain S Ω)
    (mappedDomain S Ω ∩ Metric.ball (Matrix.toEuclideanLin S y) r) κ
theorem mappedDerivMax_def (m : ℕ) (S : Matrix (Fin d) (Fin d) ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    mappedDerivMax m S Ω κ y r = secondArgDerivMax m (mappedDomain S Ω)
      (mappedDomain S Ω ∩ Metric.ball (Matrix.toEuclideanLin S y) r) κ := rfl
/-- Local 2L convergence factor $C\, h_{S X}^\gamma\, \sqrt{C_\kappa(S y)}$. -/
abbrev twoLayeredPowerBound (C C₂ : ℝ) (γ : ℕ) (S : Matrix (Fin d) (Fin d) ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    {ι : Type*} (x : ι → Ω) (y : Ω) : ℝ :=
  C * (Metric.fillDistance (Set.range (mappedNodes S x)) (mappedDomain S Ω)) ^ γ *
    Real.sqrt (mappedDerivMax (2 * γ) S Ω κ y.1
      (C₂ * Metric.fillDistance (Set.range (mappedNodes S x)) (mappedDomain S Ω)))
theorem twoLayeredPowerBound_def (C C₂ : ℝ) (γ : ℕ) (S : Matrix (Fin d) (Fin d) ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    {ι : Type*} (x : ι → Ω) (y : Ω) :
    twoLayeredPowerBound C C₂ γ S Ω κ x y =
      C * (Metric.fillDistance (Set.range (mappedNodes S x)) (mappedDomain S Ω)) ^ γ *
        Real.sqrt (mappedDerivMax (2 * γ) S Ω κ y.1
          (C₂ * Metric.fillDistance (Set.range (mappedNodes S x)) (mappedDomain S Ω))) := rfl
/-- Restriction of strictly PD `twoLayeredKernel ϕ S` to `Ω × Ω` as a `Matrix.PosSemidef`. -/
abbrev twoLayeredPosSemidef (Ω : Set (EuclideanSpace ℝ (Fin d))) {ϕ : ℝ → ℝ}
    {S : Matrix (Fin d) (Fin d) ℝ}
    (hκ : Matrix.IsStrictlyPosDefKernel (twoLayeredKernel ϕ S)) :
    Matrix.PosSemidef (fun a b : Ω ↦ twoLayeredKernel ϕ S a.1 b.1) :=
  (hκ.comp_injective Subtype.val_injective).posSemidef
theorem twoLayeredPosSemidef_def (Ω : Set (EuclideanSpace ℝ (Fin d))) {ϕ : ℝ → ℝ}
    {S : Matrix (Fin d) (Fin d) ℝ}
    (hκ : Matrix.IsStrictlyPosDefKernel (twoLayeredKernel ϕ S)) :
    twoLayeredPosSemidef Ω hκ = (hκ.comp_injective Subtype.val_injective).posSemidef := rfl
/-- Explicit bijection `Ω ≃ mappedDomain S Ω` induced by invertible `S` (`IsUnit S.det`). -/
@[expose] def pullbackDomainEquiv {S : Matrix (Fin d) (Fin d) ℝ} (hS : IsUnit S.det)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) : Ω ≃ ↥(mappedDomain S Ω) where
  toFun x := ⟨Matrix.toEuclideanLin S x.1, x.1, x.2, rfl⟩
  invFun y := ⟨(S.toEuclideanCLE (isUnit_iff_ne_zero.mp hS)).symm y.1, by
    obtain ⟨x, hx, hxy⟩ := y.2
    rw [← hxy, ← Matrix.toEuclideanCLE_apply S (isUnit_iff_ne_zero.mp hS) x,
      ContinuousLinearEquiv.symm_apply_apply]; exact hx⟩
  left_inv x := Subtype.ext <| by dsimp only; rw [← Matrix.toEuclideanCLE_apply S
    (isUnit_iff_ne_zero.mp hS) x.1, ContinuousLinearEquiv.symm_apply_apply]
  right_inv y := Subtype.ext <| by dsimp only; rw [← Matrix.toEuclideanCLE_apply S
    (isUnit_iff_ne_zero.mp hS), ContinuousLinearEquiv.apply_symm_apply]
theorem pullbackDomainEquiv_def {S : Matrix (Fin d) (Fin d) ℝ} (hS : IsUnit S.det)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (x : Ω) :
    pullbackDomainEquiv hS Ω x = ⟨Matrix.toEuclideanLin S x.1, x.1, x.2, rfl⟩ := rfl
@[simp, grind =] theorem pullbackDomainEquiv_apply_coe {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsUnit S.det) (Ω : Set (EuclideanSpace ℝ (Fin d))) (x : Ω) :
    (pullbackDomainEquiv hS Ω x).1 = Matrix.toEuclideanLin S x.1 := rfl
@[simp, grind =] theorem pullbackDomainEquiv_symm_apply_coe {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsUnit S.det) (Ω : Set (EuclideanSpace ℝ (Fin d))) (y : ↥(mappedDomain S Ω)) :
    ((pullbackDomainEquiv hS Ω).symm y).1 =
      (S.toEuclideanCLE (isUnit_iff_ne_zero.mp hS)).symm y.1 := rfl
/-- Compactness of `mappedDomain S Ω` for compact `Ω`. -/
theorem isCompact_mappedDomain (S : Matrix (Fin d) (Fin d) ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hcomp : IsCompact Ω) : IsCompact (mappedDomain S Ω) :=
  hcomp.image ((Matrix.toEuclideanCLM (𝕜 := ℝ) S).continuous.congr fun x ↦
    Matrix.toEuclideanCLM_apply S x)
/-- Convexity of `mappedDomain S Ω` for convex `Ω`. -/
theorem convex_mappedDomain (S : Matrix (Fin d) (Fin d) ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hconv : Convex ℝ Ω) : Convex ℝ (mappedDomain S Ω) :=
  hconv.linear_image (Matrix.toEuclideanLin S)
/-- Nonemptiness of `interior (mappedDomain S Ω)` for invertible `S` and open-interior `Ω`. -/
theorem nonempty_interior_mappedDomain {S : Matrix (Fin d) (Fin d) ℝ} (hS : IsUnit S.det)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hint : (interior Ω).Nonempty) :
    (interior (mappedDomain S Ω)).Nonempty := by
  let L := S.toEuclideanCLE (isUnit_iff_ne_zero.mp hS)
  have himg : mappedDomain S Ω = L.toHomeomorph '' Ω := by
    rw [mappedDomain_def]; ext y; simp [L, Matrix.toEuclideanCLE_apply]
  obtain ⟨x, hx⟩ := hint
  exact ⟨L x, himg ▸ L.toHomeomorph.image_interior Ω ▸ ⟨x, hx, rfl⟩⟩
end DomainEquiv

section PullbackNativeSpace
variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
  {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {S : Matrix (Fin d) (Fin d) ℝ}
/-- Canonical linear isometric isomorphism
$\mathcal{N}_\kappa(\Psi) \simeqₗᵢ[\mathbb{R}] \mathcal{N}_{\kappa_S}(\Omega)$. -/
@[expose] noncomputable def pullbackNativeEquiv (hS : IsUnit S.det)
    (hkΨ : Matrix.PosSemidef (fun u v : ↥(mappedDomain S Ω) ↦ κ u.1 v.1)) :
    hkΨ.KolmogorovSpace ≃ₗᵢ[ℝ] (hkΨ.compEquiv (pullbackDomainEquiv hS Ω)).KolmogorovSpace :=
  hkΨ.kolmogorovPullbackEquiv (pullbackDomainEquiv hS Ω)
/-- Definitional formula for `pullbackNativeEquiv`. -/
theorem pullbackNativeEquiv_def (hS : IsUnit S.det)
    (hkΨ : Matrix.PosSemidef (fun u v : ↥(mappedDomain S Ω) ↦ κ u.1 v.1)) :
    pullbackNativeEquiv hS hkΨ = hkΨ.kolmogorovPullbackEquiv (pullbackDomainEquiv hS Ω) := rfl

section PullbackAPI
variable (hS : IsUnit S.det)
  (hkΨ : Matrix.PosSemidef (fun u v : ↥(mappedDomain S Ω) ↦ κ u.1 v.1))
/-- Pointwise evaluation preservation `((pullbackNativeEquiv hS hkΨ g) a) = g ⟨S a, ...⟩`. -/
theorem pullbackNativeEquiv_apply (g : hkΨ.KolmogorovSpace) (a : Ω) :
    let : RKHS ℝ hkΨ.KolmogorovSpace ↥(mappedDomain S Ω) ℝ := hkΨ.rkhs
    let : RKHS ℝ (hkΨ.compEquiv (pullbackDomainEquiv hS Ω)).KolmogorovSpace Ω ℝ :=
      (hkΨ.compEquiv (pullbackDomainEquiv hS Ω)).rkhs
    (pullbackNativeEquiv hS hkΨ g) a = g (pullbackDomainEquiv hS Ω a) :=
  hkΨ.kolmogorovPullbackEquiv_apply (pullbackDomainEquiv hS Ω) g a
/-- Pointwise evaluation preservation for `(pullbackNativeEquiv hS hkΨ).symm`. -/
theorem pullbackNativeEquiv_symm_apply
    (f : (hkΨ.compEquiv (pullbackDomainEquiv hS Ω)).KolmogorovSpace) (y : ↥(mappedDomain S Ω)) :
    let : RKHS ℝ hkΨ.KolmogorovSpace ↥(mappedDomain S Ω) ℝ := hkΨ.rkhs
    let : RKHS ℝ (hkΨ.compEquiv (pullbackDomainEquiv hS Ω)).KolmogorovSpace Ω ℝ :=
      (hkΨ.compEquiv (pullbackDomainEquiv hS Ω)).rkhs
    ((pullbackNativeEquiv hS hkΨ).symm f) y = f ((pullbackDomainEquiv hS Ω).symm y) :=
  hkΨ.kolmogorovPullbackEquiv_symm_apply (pullbackDomainEquiv hS Ω) f y
/-- Kernel feature preservation under `pullbackNativeEquiv`. -/
@[simp, grind =] theorem pullbackNativeEquiv_feature (a : Ω) :
    pullbackNativeEquiv hS hkΨ (hkΨ.kolmogorovFeature (pullbackDomainEquiv hS Ω a)) =
      (hkΨ.compEquiv (pullbackDomainEquiv hS Ω)).kolmogorovFeature a :=
  hkΨ.kolmogorovPullbackEquiv_feature (pullbackDomainEquiv hS Ω) a
/-- Transport of `RKHS.kernelInterpolant` across `pullbackNativeEquiv`. -/
theorem pullbackNativeEquiv_kernelInterpolant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → Ω) (y : ι → ℝ) :
    let : RKHS ℝ hkΨ.KolmogorovSpace ↥(mappedDomain S Ω) ℝ := hkΨ.rkhs
    let : RKHS ℝ (hkΨ.compEquiv (pullbackDomainEquiv hS Ω)).KolmogorovSpace Ω ℝ :=
      (hkΨ.compEquiv (pullbackDomainEquiv hS Ω)).rkhs
    pullbackNativeEquiv hS hkΨ
        (RKHS.kernelInterpolant hkΨ.KolmogorovSpace (pullbackDomainEquiv hS Ω ∘ x) y) =
      RKHS.kernelInterpolant (hkΨ.compEquiv (pullbackDomainEquiv hS Ω)).KolmogorovSpace x y :=
  hkΨ.kolmogorovPullbackEquiv_kernelInterpolant (pullbackDomainEquiv hS Ω) x y
/-- Exact power-function equality $P_X^{\kappa_S}(z) = P_{S X}^\kappa(S z)$. -/
theorem powerFunction_pullbackNative {ι : Type*} [Fintype ι] (x : ι → Ω) (z : Ω) :
    let : RKHS ℝ hkΨ.KolmogorovSpace ↥(mappedDomain S Ω) ℝ := hkΨ.rkhs
    let : RKHS ℝ (hkΨ.compEquiv (pullbackDomainEquiv hS Ω)).KolmogorovSpace Ω ℝ :=
      (hkΨ.compEquiv (pullbackDomainEquiv hS Ω)).rkhs
    RKHS.powerFunction (hkΨ.compEquiv (pullbackDomainEquiv hS Ω)).KolmogorovSpace x z =
      RKHS.powerFunction hkΨ.KolmogorovSpace (pullbackDomainEquiv hS Ω ∘ x)
        (pullbackDomainEquiv hS Ω z) :=
  hkΨ.powerFunction_compEquiv (pullbackDomainEquiv hS Ω) x z
/-- Exact native-space norm $\|s_{\mathsf{\Sigma}}\| = \sqrt{\boldsymbol{f}^{\intercal}
\mathsf{K}_{\mathsf{\Sigma}}^{-1} \boldsymbol{f}}$ for the pulled-back interpolant. -/
theorem norm_kernelInterpolant_pullbackNative {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι → Ω} (hK : (kernelCollocMatrix (pullbackKernel κ S) (fun i ↦ (x i).1)).PosDef)
    (fVec : ι → ℝ) :
    let H_S := (hkΨ.compEquiv (pullbackDomainEquiv hS Ω)).KolmogorovSpace
    let : RKHS ℝ H_S Ω ℝ := (hkΨ.compEquiv (pullbackDomainEquiv hS Ω)).rkhs
    ‖RKHS.kernelInterpolant H_S x fVec‖ = Real.sqrt (dotProduct fVec
      ((kernelCollocMatrix (pullbackKernel κ S) (fun i ↦ (x i).1))⁻¹ *ᵥ fVec)) := by
  intro H_S _
  have hκ_eq : ∀ a b : Ω, RKHS.kernel H_S a b 1 = pullbackKernel κ S a.1 b.1 := fun a b ↦ by
    rw [(hkΨ.compEquiv (pullbackDomainEquiv hS Ω)).rkhs_kernel_one,
      pullbackDomainEquiv_apply_coe, pullbackDomainEquiv_apply_coe, pullbackKernel_def]
  exact norm_kernelInterpolant_eq_sqrt_dotProduct hκ_eq
    (by rw [← kernelCollocMatrix_subtype_eq_rkhs hκ_eq x]; exact hK) fVec
end PullbackAPI

/-- Smoothness transfer for `pullbackKernel κ S` onto `mappedDomain S Ω ×ˢ mappedDomain S Ω`. -/
theorem contDiffOn_uncurry_of_pullbackKernel (hS : IsUnit S.det) {m : WithTop ℕ∞}
    (hκS : ContDiffOn ℝ m (Function.uncurry (pullbackKernel κ S)) (Ω ×ˢ Ω)) :
    ContDiffOn ℝ m (Function.uncurry κ) (mappedDomain S Ω ×ˢ mappedDomain S Ω) := by
  let L := S.toEuclideanCLE (isUnit_iff_ne_zero.mp hS)
  let Lsymm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) := L.symm
  have hL : ∀ w, Matrix.toEuclideanLin S (Lsymm w) = w := fun w ↦ by
    rw [← Matrix.toEuclideanCLE_apply S (isUnit_iff_ne_zero.mp hS)]; exact L.apply_symm_apply w
  have hL' : ∀ a, Lsymm (Matrix.toEuclideanLin S a) = a := fun a ↦ by
    change L.symm (Matrix.toEuclideanLin S a) = a
    rw [← Matrix.toEuclideanCLE_apply S (isUnit_iff_ne_zero.mp hS), L.symm_apply_apply]
  have hmaps : Set.MapsTo (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (Lsymm p.1, Lsymm p.2)) (mappedDomain S Ω ×ˢ mappedDomain S Ω) (Ω ×ˢ Ω) := by
    rintro ⟨u, v⟩ ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩
    exact ⟨by dsimp only; rw [hL']; exact ha, by dsimp only; rw [hL']; exact hb⟩
  have heq : Function.uncurry κ =
      Function.uncurry (pullbackKernel κ S) ∘ fun p ↦ (Lsymm p.1, Lsymm p.2) := by
    ext ⟨u, v⟩; simp only [Function.comp_apply, Function.uncurry_apply_pair, pullbackKernel_def]
    rw [hL u, hL v]
  rw [heq]; exact hκS.comp ((Lsymm.contDiff.comp contDiff_fst).prodMk
    (Lsymm.contDiff.comp contDiff_snd)).contDiffOn hmaps

private lemma kernel_eq_pullback_symm (hS : IsUnit S.det) :
    (fun u v : ↥(mappedDomain S Ω) ↦ κ u.1 v.1) = fun u v ↦ pullbackKernel κ S
      ((pullbackDomainEquiv hS Ω).symm u).1 ((pullbackDomainEquiv hS Ω).symm v).1 := by
  have hL := Matrix.toEuclideanCLE_apply S (isUnit_iff_ne_zero.mp hS)
  ext u v; rw [pullbackKernel_def, pullbackDomainEquiv_symm_apply_coe,
    pullbackDomainEquiv_symm_apply_coe, ← hL, ← hL,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
/-- Positive semidefiniteness of `κ` on `mappedDomain S Ω` from `pullbackKernel κ S` on `Ω`. -/
theorem posSemidef_submatrix_of_pullbackKernel (hS : IsUnit S.det)
    (hkS : Matrix.PosSemidef (fun a b : Ω ↦ pullbackKernel κ S a.1 b.1)) :
    Matrix.PosSemidef (fun u v : ↥(mappedDomain S Ω) ↦ κ u.1 v.1) := by
  rw [kernel_eq_pullback_symm hS]; exact hkS.compEquiv (pullbackDomainEquiv hS Ω).symm
/-- Strict positive definiteness of `κ` on `mappedDomain S Ω` from `pullbackKernel κ S` on `Ω`. -/
theorem isStrictlyPosDefKernel_submatrix_of_pullbackKernel (hS : IsUnit S.det)
    (hκS : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ pullbackKernel κ S a.1 b.1)) :
    Matrix.IsStrictlyPosDefKernel (fun u v : ↥(mappedDomain S Ω) ↦ κ u.1 v.1) := by
  rw [kernel_eq_pullback_symm hS]
  exact hκS.comp_injective (pullbackDomainEquiv hS Ω).symm.injective
end PullbackNativeSpace

section TwoLayeredNativeSpace
variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {ϕ : ℝ → ℝ}
/-- Positive semidefiniteness of `twoLayeredKernel ϕ S` on `Ω` from `isotropicKernel ϕ 1`. -/
theorem posSemidef_twoLayeredKernel_of_isotropic (S : Matrix (Fin d) (Fin d) ℝ)
    (hk_iso : Matrix.PosSemidef
      (fun u v : ↥(mappedDomain S Ω) ↦ isotropicKernel ϕ 1 u.1 v.1)) :
    Matrix.PosSemidef (fun a b : Ω ↦ twoLayeredKernel ϕ S a.1 b.1) := by
  have heq : (fun a b : Ω ↦ twoLayeredKernel ϕ S a.1 b.1) = fun a b ↦
      isotropicKernel ϕ 1 (Matrix.toEuclideanLin S a.1) (Matrix.toEuclideanLin S b.1) :=
    funext fun a ↦ funext fun b ↦ twoLayeredKernel_eq_isotropicKernel_one ϕ S a.1 b.1
  rw [heq]; exact hk_iso.submatrix fun a : Ω ↦ ⟨Matrix.toEuclideanLin S a.1, a.1, a.2, rfl⟩
/-- `PosSemidef` of `twoLayeredKernel ϕ S` yields `PosSemidef` of `isotropicKernel ϕ 1`. -/
theorem posSemidef_isotropic_of_twoLayered {S : Matrix (Fin d) (Fin d) ℝ} (hS : IsUnit S.det)
    (hk_tl : Matrix.PosSemidef (fun a b : Ω ↦ twoLayeredKernel ϕ S a.1 b.1)) :
    Matrix.PosSemidef (fun u v : ↥(mappedDomain S Ω) ↦ isotropicKernel ϕ 1 u.1 v.1) := by
  have heq : (fun a b : Ω ↦ pullbackKernel (isotropicKernel ϕ 1) S a.1 b.1) =
      fun a b ↦ twoLayeredKernel ϕ S a.1 b.1 := by ext a b; rw [pullbackKernel_isotropicKernel_one]
  exact posSemidef_submatrix_of_pullbackKernel hS (heq.symm ▸ hk_tl)

private lemma inner_twoLayered_feature {S : Matrix (Fin d) (Fin d) ℝ} (hS : IsUnit S.det)
    (hk_tl : Matrix.PosSemidef (fun a b : Ω ↦ twoLayeredKernel ϕ S a.1 b.1))
    (y₁ y₂ : ↥(mappedDomain S Ω)) :
    ⟪hk_tl.kolmogorovFeature ((pullbackDomainEquiv hS Ω).symm y₁),
      hk_tl.kolmogorovFeature ((pullbackDomainEquiv hS Ω).symm y₂)⟫_ℝ =
      isotropicKernel ϕ 1 y₁.1 y₂.1 := by
  have hL := Matrix.toEuclideanCLE_apply S (isUnit_iff_ne_zero.mp hS)
  rw [hk_tl.inner_kolmogorovFeature, twoLayeredKernel_eq_isotropicKernel_one,
    pullbackDomainEquiv_symm_apply_coe, pullbackDomainEquiv_symm_apply_coe, ← hL, ← hL,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
private lemma dense_twoLayered_feature {S : Matrix (Fin d) (Fin d) ℝ} (hS : IsUnit S.det)
    (hk_tl : Matrix.PosSemidef (fun a b : Ω ↦ twoLayeredKernel ϕ S a.1 b.1)) :
    (Submodule.span ℝ (Set.range fun y : ↥(mappedDomain S Ω) ↦
        hk_tl.kolmogorovFeature ((pullbackDomainEquiv hS Ω).symm y))).topologicalClosure = ⊤ := by
  rw [show (Set.range fun y : ↥(mappedDomain S Ω) ↦
      hk_tl.kolmogorovFeature ((pullbackDomainEquiv hS Ω).symm y)) =
    Set.range (hk_tl.kolmogorovFeature ∘ (pullbackDomainEquiv hS Ω).symm) from rfl,
    (pullbackDomainEquiv hS Ω).symm.surjective.range_comp]
  exact hk_tl.kolmogorovFeature_dense
/-- Canonical linear isometric isomorphism
$\mathcal{N}_{\phi(\|\cdot\|)}(\Psi) \simeqₗᵢ[\mathbb{R}]
\mathcal{N}_{\kappa_{\mathsf{\Sigma}}}(\Omega)$. -/
noncomputable def twoLayeredNativeEquiv {S : Matrix (Fin d) (Fin d) ℝ} (hS : IsUnit S.det)
    (hk_iso : Matrix.PosSemidef (fun u v : ↥(mappedDomain S Ω) ↦ isotropicKernel ϕ 1 u.1 v.1))
    (hk_tl : Matrix.PosSemidef (fun a b : Ω ↦ twoLayeredKernel ϕ S a.1 b.1)) :
    hk_iso.KolmogorovSpace ≃ₗᵢ[ℝ] hk_tl.KolmogorovSpace :=
  hk_iso.kolmogorovEquiv (fun y ↦ hk_tl.kolmogorovFeature ((pullbackDomainEquiv hS Ω).symm y))
    (inner_twoLayered_feature hS hk_tl) (dense_twoLayered_feature hS hk_tl)

section TwoLayeredAPI
variable {S : Matrix (Fin d) (Fin d) ℝ} (hS : IsUnit S.det)
  (hk_iso : Matrix.PosSemidef (fun u v : ↥(mappedDomain S Ω) ↦ isotropicKernel ϕ 1 u.1 v.1))
  (hk_tl : Matrix.PosSemidef (fun a b : Ω ↦ twoLayeredKernel ϕ S a.1 b.1))
/-- Kernel feature preservation under `twoLayeredNativeEquiv`. -/
@[simp, grind =] theorem twoLayeredNativeEquiv_feature (a : Ω) :
    twoLayeredNativeEquiv hS hk_iso hk_tl (hk_iso.kolmogorovFeature (pullbackDomainEquiv hS Ω a)) =
      hk_tl.kolmogorovFeature a := by
  rw [twoLayeredNativeEquiv, hk_iso.kolmogorovEquiv_apply, Equiv.symm_apply_apply]
/-- Pointwise evaluation preservation `((twoLayeredNativeEquiv hS hk_iso hk_tl g) a) = g (S a)`. -/
theorem twoLayeredNativeEquiv_apply (g : hk_iso.KolmogorovSpace) (a : Ω) :
    let : RKHS ℝ hk_iso.KolmogorovSpace ↥(mappedDomain S Ω) ℝ := hk_iso.rkhs
    let : RKHS ℝ hk_tl.KolmogorovSpace Ω ℝ := hk_tl.rkhs
    (twoLayeredNativeEquiv hS hk_iso hk_tl g) a = g (pullbackDomainEquiv hS Ω a) := by
  intro _ _; rw [hk_tl.rkhs_apply, hk_iso.rkhs_apply,
    ← twoLayeredNativeEquiv_feature hS hk_iso hk_tl a, LinearIsometryEquiv.inner_map_map]
/-- Pointwise evaluation preservation for `(twoLayeredNativeEquiv hS hk_iso hk_tl).symm`. -/
theorem twoLayeredNativeEquiv_symm_apply (f : hk_tl.KolmogorovSpace)
    (y : ↥(mappedDomain S Ω)) :
    let : RKHS ℝ hk_iso.KolmogorovSpace ↥(mappedDomain S Ω) ℝ := hk_iso.rkhs
    let : RKHS ℝ hk_tl.KolmogorovSpace Ω ℝ := hk_tl.rkhs
    ((twoLayeredNativeEquiv hS hk_iso hk_tl).symm f) y =
      f ((pullbackDomainEquiv hS Ω).symm y) := by
  intro _ _; simpa using (twoLayeredNativeEquiv_apply hS hk_iso hk_tl
    ((twoLayeredNativeEquiv hS hk_iso hk_tl).symm f) ((pullbackDomainEquiv hS Ω).symm y)).symm
/-- Transport of `RKHS.kernelInterpolant` across `twoLayeredNativeEquiv`. -/
theorem twoLayeredNativeEquiv_kernelInterpolant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → Ω) (y : ι → ℝ) :
    let : RKHS ℝ hk_iso.KolmogorovSpace ↥(mappedDomain S Ω) ℝ := hk_iso.rkhs
    let : RKHS ℝ hk_tl.KolmogorovSpace Ω ℝ := hk_tl.rkhs
    twoLayeredNativeEquiv hS hk_iso hk_tl
        (RKHS.kernelInterpolant hk_iso.KolmogorovSpace (pullbackDomainEquiv hS Ω ∘ x) y) =
      RKHS.kernelInterpolant hk_tl.KolmogorovSpace x y := by
  intro _ _; rw [RKHS.kernelInterpolant_def, RKHS.kernelInterpolant_def, map_sum]
  have hcoeffs : RKHS.interpCoeffs hk_iso.KolmogorovSpace (pullbackDomainEquiv hS Ω ∘ x) y =
      RKHS.interpCoeffs hk_tl.KolmogorovSpace x y := by
    rw [RKHS.interpCoeffs_def, RKHS.interpCoeffs_def]; congr 2; ext i j
    rw [RKHS.collocationMatrix_apply, RKHS.collocationMatrix_apply, hk_iso.rkhs_kernel_one,
      hk_tl.rkhs_kernel_one]; exact (twoLayeredKernel_eq_isotropicKernel_one ϕ S _ _).symm
  rw [hcoeffs]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, Function.comp_apply, hk_iso.rkhs_kerFun_one,
    twoLayeredNativeEquiv_feature hS hk_iso hk_tl (x i), hk_tl.rkhs_kerFun_one]
/-- Exact power-function preservation
$P_X^{\kappa_{\mathsf{\Sigma}}}(z) = P_{\mathsf{\Sigma} X}(\mathsf{\Sigma} z)$. -/
theorem powerFunction_twoLayeredNative {ι : Type*} [Fintype ι] (x : ι → Ω) (z : Ω) :
    let : RKHS ℝ hk_iso.KolmogorovSpace ↥(mappedDomain S Ω) ℝ := hk_iso.rkhs
    let : RKHS ℝ hk_tl.KolmogorovSpace Ω ℝ := hk_tl.rkhs
    RKHS.powerFunction hk_tl.KolmogorovSpace x z =
      RKHS.powerFunction hk_iso.KolmogorovSpace (pullbackDomainEquiv hS Ω ∘ x)
        (pullbackDomainEquiv hS Ω z) := by
  intro _ _; rw [RKHS.powerFunction_def, RKHS.powerFunction_def]
  have hnorm : ∀ u : ι → ℝ, ‖RKHS.kerFun hk_iso.KolmogorovSpace (pullbackDomainEquiv hS Ω z) 1 -
      ∑ j, u j • RKHS.kerFun hk_iso.KolmogorovSpace ((pullbackDomainEquiv hS Ω ∘ x) j) 1‖ =
      ‖RKHS.kerFun hk_tl.KolmogorovSpace z 1 -
        ∑ j, u j • RKHS.kerFun hk_tl.KolmogorovSpace (x j) 1‖ := fun u ↦ by
    have hmap : twoLayeredNativeEquiv hS hk_iso hk_tl (RKHS.kerFun hk_iso.KolmogorovSpace
        (pullbackDomainEquiv hS Ω z) 1 - ∑ j, u j • RKHS.kerFun hk_iso.KolmogorovSpace
        ((pullbackDomainEquiv hS Ω ∘ x) j) 1) = RKHS.kerFun hk_tl.KolmogorovSpace z 1 -
        ∑ j, u j • RKHS.kerFun hk_tl.KolmogorovSpace (x j) 1 := by
      rw [map_sub, map_sum, hk_iso.rkhs_kerFun_one, twoLayeredNativeEquiv_feature,
        hk_tl.rkhs_kerFun_one]
      exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by
        rw [map_smul, hk_iso.rkhs_kerFun_one, Function.comp_apply, twoLayeredNativeEquiv_feature,
          hk_tl.rkhs_kerFun_one])
    rw [← (twoLayeredNativeEquiv hS hk_iso hk_tl).norm_map, hmap]
  congr 1; ext r; simp only [Set.mem_range]
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨u, hu ▸ hnorm u⟩, fun ⟨u, hu⟩ ↦ ⟨u, hu ▸ (hnorm u).symm⟩⟩
end TwoLayeredAPI
end TwoLayeredNativeSpace

/-! ### 3. 2L Convergence Bounds (Repaired Proposition 3.1) -/

section TwoLayeredConvergence
variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

private lemma isBounded_mappedDomain (S : Matrix (Fin d) (Fin d) ℝ)
    (hbdd : Bornology.IsBounded Ω) : Bornology.IsBounded (mappedDomain S Ω) :=
  (hbdd.isCompact_closure.image ((Matrix.toEuclideanCLM (𝕜 := ℝ) S).continuous.congr fun x ↦
    Matrix.toEuclideanCLM_apply S x)).isBounded.subset (Set.image_mono subset_closure)

private lemma closure_mappedDomain_eq {S : Matrix (Fin d) (Fin d) ℝ} (hS : IsUnit S.det)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    closure (mappedDomain S Ω) = mappedDomain S (closure Ω) := by
  let L := S.toEuclideanCLE (isUnit_iff_ne_zero.mp hS)
  have himg : ∀ T, mappedDomain S T = L.toHomeomorph '' T := fun T ↦ by
    rw [mappedDomain_def]; ext y; simp [L, Matrix.toEuclideanCLE_apply]
  rw [himg Ω, himg (closure Ω), ← L.toHomeomorph.image_closure Ω]

private lemma hasInteriorConeCondition_mappedDomain {R θ : ℝ}
    (hcone : Metric.HasInteriorConeCondition R θ Ω) {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsUnit S.det) :
    ∃ R' > 0, ∃ θ' ∈ Set.Ioo 0 (Real.pi / 2),
      Metric.HasInteriorConeCondition R' θ' (mappedDomain S Ω) := by
  let L := S.toEuclideanCLE (isUnit_iff_ne_zero.mp hS)
  have himg : mappedDomain S Ω = L '' Ω := by
    rw [mappedDomain_def]; ext y; simp [L, Matrix.toEuclideanCLE_apply]
  rw [himg]
  exact L.exists_hasInteriorConeCondition_image hcone

private lemma fillDistance_mappedNodes_pos [NeZero d] (hbdd : Bornology.IsBounded Ω) {R θ : ℝ}
    (hcone : Metric.HasInteriorConeCondition R θ Ω) {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsUnit S.det) {ι : Type*} [Finite ι] [Nonempty ι] (x : ι → Ω) :
    0 < Metric.fillDistance (Set.range (mappedNodes S x)) (mappedDomain S Ω) := by
  obtain ⟨R', _, θ', _, hcone'⟩ := hasInteriorConeCondition_mappedDomain hcone hS
  have hne : (mappedDomain S Ω).Nonempty :=
    ⟨mappedNodes S x (Classical.arbitrary ι), (x (Classical.arbitrary ι)).1,
      (x (Classical.arbitrary ι)).2, rfl⟩
  exact Metric.fillDistance_pos_of_hasInteriorConeCondition hcone'
    (isBounded_mappedDomain S hbdd) hne (mappedNodes S x)

/-- Smoothness transfer from `isotropicKernel ϕ 1` to `twoLayeredKernel ϕ S` on `Ω ×ˢ Ω`. -/
theorem contDiffOn_twoLayeredKernel_of_isotropic {ϕ : ℝ → ℝ} (S : Matrix (Fin d) (Fin d) ℝ)
    {m : WithTop ℕ∞} (hiso_smooth : ContDiffOn ℝ m (Function.uncurry (isotropicKernel ϕ 1))
      (mappedDomain S Ω ×ˢ mappedDomain S Ω)) :
    ContDiffOn ℝ m (Function.uncurry (twoLayeredKernel ϕ S)) (Ω ×ˢ Ω) := by
  let LS := Matrix.toEuclideanCLM (𝕜 := ℝ) S
  have hmaps : Set.MapsTo (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (LS p.1, LS p.2)) (Ω ×ˢ Ω) (mappedDomain S Ω ×ˢ mappedDomain S Ω) := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩; exact ⟨⟨a, ha, (Matrix.toEuclideanCLM_apply S a).symm⟩,
      ⟨b, hb, (Matrix.toEuclideanCLM_apply S b).symm⟩⟩
  have heq : Function.uncurry (twoLayeredKernel ϕ S) = Function.uncurry (isotropicKernel ϕ 1) ∘
      fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ (LS p.1, LS p.2) := by
    ext ⟨a, b⟩; dsimp only [Function.comp_apply, Function.uncurry_apply_pair, LS]
    rw [Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply]
    exact twoLayeredKernel_eq_isotropicKernel_one ϕ S a b
  rw [heq]; exact hiso_smooth.comp
    ((LS.contDiff.comp contDiff_fst).prodMk (LS.contDiff.comp contDiff_snd)).contDiffOn hmaps

/-- Power-function bound in the pulled-back native space. -/
theorem abs_sub_nodalInterpolant_pullback_le_powerFunction
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : IsUnit S.det)
    (hκS_spd : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ pullbackKernel κ S a.1 b.1))
    {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → Ω} (hx : Function.Injective x) :
    (let hkΨ := posSemidef_submatrix_of_pullbackKernel hS hκS_spd.posSemidef
    let H_S := (hkΨ.compEquiv (pullbackDomainEquiv hS Ω)).KolmogorovSpace
    let : RKHS ℝ hkΨ.KolmogorovSpace ↥(mappedDomain S Ω) ℝ := hkΨ.rkhs
    let : RKHS ℝ H_S Ω ℝ := (hkΨ.compEquiv (pullbackDomainEquiv hS Ω)).rkhs
    ∀ (f : H_S) (y : Ω),
      |f y - nodalInterpolant (pullbackKernel κ S) (fun j ↦ (x j).1) (fun j ↦ f (x j)) y.1| ≤
        ‖f‖ * RKHS.powerFunction hkΨ.KolmogorovSpace (pullbackDomainEquiv hS Ω ∘ x)
          (pullbackDomainEquiv hS Ω y)) := by
  intro hkΨ H_S _ _ f y
  have hκ_eq : ∀ a b : Ω, RKHS.kernel H_S a b 1 = pullbackKernel κ S a.1 b.1 := fun a b ↦ by
    rw [(hkΨ.compEquiv (pullbackDomainEquiv hS Ω)).rkhs_kernel_one,
      pullbackDomainEquiv_apply_coe, pullbackDomainEquiv_apply_coe, pullbackKernel_def]
  have hK_col := RKHS.posDef_collocationMatrix_of_isStrictlyPosDefKernel H_S
    (by simpa only [hκ_eq] using hκS_spd) hx
  rw [← powerFunction_pullbackNative hS hkΨ x y, mul_comm]
  exact abs_sub_nodalInterpolant_le_powerFunction_mul_norm hκ_eq hK_col f y

private lemma twoLayered_colloc_posDef {ϕ : ℝ → ℝ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hκ_spd : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ twoLayeredKernel ϕ S a.1 b.1))
    {ι : Type*} {x : ι → Ω} (hx : Function.Injective x) :
    let hk_tl := hκ_spd.posSemidef; let : RKHS ℝ hk_tl.KolmogorovSpace Ω ℝ := hk_tl.rkhs
    (RKHS.collocationMatrix hk_tl.KolmogorovSpace x).PosDef := by
  intro hk_tl _; exact RKHS.posDef_collocationMatrix_of_isStrictlyPosDefKernel
    hk_tl.KolmogorovSpace (by simpa only [fun a b ↦ hk_tl.rkhs_kernel_one a b] using hκ_spd) hx

/-- Repaired 2L fill-distance convergence bound for `pullbackKernel` on bounded interior-cone
domains `Ω` when `pullbackKernel κ S` is $C^{2\gamma}$ on `closure Ω ×ˢ closure Ω`. -/
theorem exists_abs_sub_nodalInterpolant_pullback_le_fillDistance_pow_of_isBounded [NeZero d]
    {γ : ℕ} (hγ : 1 ≤ γ) {R θ : ℝ} (hbdd : Bornology.IsBounded Ω)
    (hcone : Metric.HasInteriorConeCondition R θ Ω)
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : IsUnit S.det)
    (hκS_spd : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ pullbackKernel κ S a.1 b.1))
    (hκS_smooth : ContDiffOn ℝ (2 * γ : ℕ)
      (Function.uncurry (pullbackKernel κ S)) (closure Ω ×ˢ closure Ω)) :
    (let hkΨ := posSemidef_submatrix_of_pullbackKernel hS hκS_spd.posSemidef
    let H_S := (hkΨ.compEquiv (pullbackDomainEquiv hS Ω)).KolmogorovSpace
    let : RKHS ℝ H_S Ω ℝ := (hkΨ.compEquiv (pullbackDomainEquiv hS Ω)).rkhs
    ∃ h₀ > 0, ∃ C₂ > 0, ∃ C > 0,
      ∀ {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] (x : ι → Ω), Function.Injective x →
        Metric.fillDistance (Set.range (mappedNodes S x)) (mappedDomain S Ω) ≤ h₀ →
        0 < Metric.fillDistance (Set.range (mappedNodes S x)) (mappedDomain S Ω) ∧
        ∀ (f : H_S) (y : Ω),
          |f y - nodalInterpolant (pullbackKernel κ S) (fun j ↦ (x j).1) (fun j ↦ f (x j)) y.1| ≤
            twoLayeredPowerBound C C₂ γ S Ω κ x y *
              ‖f - RKHS.kernelInterpolant H_S x (fun j ↦ f (x j))‖ ∧
          |f y - nodalInterpolant (pullbackKernel κ S) (fun j ↦ (x j).1) (fun j ↦ f (x j)) y.1| ≤
            twoLayeredPowerBound C C₂ γ S Ω κ x y * ‖f‖) := by
  intro hkΨ H_S _; let : RKHS ℝ hkΨ.KolmogorovSpace (mappedDomain S Ω) ℝ := hkΨ.rkhs
  obtain ⟨_, _, _, _, hconeΨ⟩ := hasInteriorConeCondition_mappedDomain hcone hS
  have hκ_smooth : ContDiffOn ℝ (2 * γ : ℕ) (Function.uncurry κ)
      (closure (mappedDomain S Ω) ×ˢ closure (mappedDomain S Ω)) := by
    rw [closure_mappedDomain_eq hS Ω]
    exact contDiffOn_uncurry_of_pullbackKernel (Ω := closure Ω) hS hκS_smooth
  obtain ⟨h₀, hh₀, C₂, hC₂, C, hC, hpow⟩ :=
    exists_powerFunction_le_fillDistance_pow_of_isBounded_interiorCone hγ
      (isBounded_mappedDomain S hbdd) hconeΨ (fun a b ↦ hkΨ.rkhs_kernel_one a b) hκ_smooth
  refine ⟨h₀, hh₀, C₂, hC₂, C, hC, fun {ι} _ _ _ x hx hh_le ↦
    ⟨fillDistance_mappedNodes_pos hbdd hcone hS x, fun f y ↦ ?_⟩⟩
  have hκ_eq : ∀ a b : Ω, RKHS.kernel H_S a b 1 = pullbackKernel κ S a.1 b.1 := fun a b ↦ by
    rw [(hkΨ.compEquiv (pullbackDomainEquiv hS Ω)).rkhs_kernel_one,
      pullbackDomainEquiv_apply_coe, pullbackDomainEquiv_apply_coe, pullbackKernel_def]
  have hK_col := RKHS.posDef_collocationMatrix_of_isStrictlyPosDefKernel H_S
    (by simpa only [hκ_eq] using hκS_spd) hx
  have hP := hpow (pullbackDomainEquiv hS Ω ∘ x) hh_le (pullbackDomainEquiv hS Ω y)
  rw [pullbackDomainEquiv_apply_coe, ← powerFunction_pullbackNative hS hkΨ x y] at hP
  exact ⟨(abs_sub_nodalInterpolant_le_powerFunction_mul_norm_sub hκ_eq hK_col f y).trans
    (mul_le_mul_of_nonneg_right hP (norm_nonneg _)),
    (abs_sub_nodalInterpolant_le_powerFunction_mul_norm hκ_eq hK_col f y).trans
      (mul_le_mul_of_nonneg_right hP (norm_nonneg _))⟩

/-- Repaired 2L fill-distance convergence bound for `pullbackKernel` on compact interior-cone
domains `Ω`. -/
theorem exists_abs_sub_nodalInterpolant_pullback_le_fillDistance_pow [NeZero d] {γ : ℕ}
    (hγ : 1 ≤ γ) {R θ : ℝ} (hcomp : IsCompact Ω) (hcone : Metric.HasInteriorConeCondition R θ Ω)
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : IsUnit S.det)
    (hκS_spd : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ pullbackKernel κ S a.1 b.1))
    (hκS_smooth : ContDiffOn ℝ (2 * γ : ℕ) (Function.uncurry (pullbackKernel κ S)) (Ω ×ˢ Ω)) :
    (let hkΨ := posSemidef_submatrix_of_pullbackKernel hS hκS_spd.posSemidef
    let H_S := (hkΨ.compEquiv (pullbackDomainEquiv hS Ω)).KolmogorovSpace
    let : RKHS ℝ H_S Ω ℝ := (hkΨ.compEquiv (pullbackDomainEquiv hS Ω)).rkhs
    ∃ h₀ > 0, ∃ C₂ > 0, ∃ C > 0,
      ∀ {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] (x : ι → Ω), Function.Injective x →
        Metric.fillDistance (Set.range (mappedNodes S x)) (mappedDomain S Ω) ≤ h₀ →
        0 < Metric.fillDistance (Set.range (mappedNodes S x)) (mappedDomain S Ω) ∧
        ∀ (f : H_S) (y : Ω),
          |f y - nodalInterpolant (pullbackKernel κ S) (fun j ↦ (x j).1) (fun j ↦ f (x j)) y.1| ≤
            twoLayeredPowerBound C C₂ γ S Ω κ x y *
              ‖f - RKHS.kernelInterpolant H_S x (fun j ↦ f (x j))‖ ∧
          |f y - nodalInterpolant (pullbackKernel κ S) (fun j ↦ (x j).1) (fun j ↦ f (x j)) y.1| ≤
            twoLayeredPowerBound C C₂ γ S Ω κ x y * ‖f‖) :=
  exists_abs_sub_nodalInterpolant_pullback_le_fillDistance_pow_of_isBounded hγ hcomp.isBounded hcone
    hS hκS_spd (by rwa [hcomp.isClosed.closure_eq])

/-- Repaired 2L fill-distance convergence bound for `pullbackKernel` on compact convex `Ω` with
nonempty interior. -/
theorem exists_abs_sub_nodalInterpolant_pullback_le_fillDistance_pow_of_convex [NeZero d] {γ : ℕ}
    (hγ : 1 ≤ γ) (hcomp : IsCompact Ω) (hconv : Convex ℝ Ω) (hint : (interior Ω).Nonempty)
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : IsUnit S.det)
    (hκS_spd : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ pullbackKernel κ S a.1 b.1))
    (hκS_smooth : ContDiffOn ℝ (2 * γ : ℕ) (Function.uncurry (pullbackKernel κ S)) (Ω ×ˢ Ω)) :
    (let hkΨ := posSemidef_submatrix_of_pullbackKernel hS hκS_spd.posSemidef
    let H_S := (hkΨ.compEquiv (pullbackDomainEquiv hS Ω)).KolmogorovSpace
    let : RKHS ℝ H_S Ω ℝ := (hkΨ.compEquiv (pullbackDomainEquiv hS Ω)).rkhs
    ∃ h₀ > 0, ∃ C₂ > 0, ∃ C > 0,
      ∀ {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] (x : ι → Ω), Function.Injective x →
        Metric.fillDistance (Set.range (mappedNodes S x)) (mappedDomain S Ω) ≤ h₀ →
        0 < Metric.fillDistance (Set.range (mappedNodes S x)) (mappedDomain S Ω) ∧
        ∀ (f : H_S) (y : Ω),
          |f y - nodalInterpolant (pullbackKernel κ S) (fun j ↦ (x j).1) (fun j ↦ f (x j)) y.1| ≤
            twoLayeredPowerBound C C₂ γ S Ω κ x y *
              ‖f - RKHS.kernelInterpolant H_S x (fun j ↦ f (x j))‖ ∧
          |f y - nodalInterpolant (pullbackKernel κ S) (fun j ↦ (x j).1) (fun j ↦ f (x j)) y.1| ≤
            twoLayeredPowerBound C C₂ γ S Ω κ x y * ‖f‖) := by
  obtain ⟨_, _, _, _, hcone⟩ := hconv.exists_hasInteriorConeCondition hcomp.isBounded hint
  exact exists_abs_sub_nodalInterpolant_pullback_le_fillDistance_pow hγ hcomp hcone hS hκS_spd
    hκS_smooth

/-- Repaired 2L fill-distance convergence bound for `twoLayeredKernel` on bounded interior-cone
domains `Ω` when `twoLayeredKernel ϕ S` is $C^{2\gamma}$ on `closure Ω ×ˢ closure Ω`. -/
theorem exists_abs_sub_nodalInterpolant_twoLayered_le_fillDistance_pow_of_isBounded [NeZero d]
    {γ : ℕ} (hγ : 1 ≤ γ) {R θ : ℝ} (hbdd : Bornology.IsBounded Ω)
    (hcone : Metric.HasInteriorConeCondition R θ Ω)
    {ϕ : ℝ → ℝ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : IsUnit S.det)
    (hκ_spd : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ twoLayeredKernel ϕ S a.1 b.1))
    (hκ_smooth : ContDiffOn ℝ (2 * γ : ℕ)
      (Function.uncurry (twoLayeredKernel ϕ S)) (closure Ω ×ˢ closure Ω)) :
    (let hk_tl := hκ_spd.posSemidef
    let : RKHS ℝ hk_tl.KolmogorovSpace Ω ℝ := hk_tl.rkhs
    ∃ h₀ > 0, ∃ C₂ > 0, ∃ C > 0,
      ∀ {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] (x : ι → Ω), Function.Injective x →
        Metric.fillDistance (Set.range (mappedNodes S x)) (mappedDomain S Ω) ≤ h₀ →
        0 < Metric.fillDistance (Set.range (mappedNodes S x)) (mappedDomain S Ω) ∧
        ∀ (f : hk_tl.KolmogorovSpace) (y : Ω),
          |f y - nodalInterpolant (twoLayeredKernel ϕ S) (fun j ↦ (x j).1) (fun j ↦ f (x j)) y.1| ≤
            twoLayeredPowerBound C C₂ γ S Ω (isotropicKernel ϕ 1) x y *
              ‖f - RKHS.kernelInterpolant hk_tl.KolmogorovSpace x (fun j ↦ f (x j))‖ ∧
          |f y - nodalInterpolant (twoLayeredKernel ϕ S) (fun j ↦ (x j).1) (fun j ↦ f (x j)) y.1| ≤
            twoLayeredPowerBound C C₂ γ S Ω (isotropicKernel ϕ 1) x y * ‖f‖) := by
  intro hk_tl _; let hk_iso := posSemidef_isotropic_of_twoLayered hS hk_tl
  let : RKHS ℝ hk_iso.KolmogorovSpace (mappedDomain S Ω) ℝ := hk_iso.rkhs
  obtain ⟨_, _, _, _, hconeΨ⟩ := hasInteriorConeCondition_mappedDomain hcone hS
  have hκ_iso_smooth : ContDiffOn ℝ (2 * γ : ℕ) (Function.uncurry (isotropicKernel ϕ 1))
      (closure (mappedDomain S Ω) ×ˢ closure (mappedDomain S Ω)) := by
    rw [closure_mappedDomain_eq hS Ω]
    exact contDiffOn_uncurry_of_pullbackKernel (Ω := closure Ω) hS
      (by simpa only [pullbackKernel_isotropicKernel_one] using hκ_smooth)
  obtain ⟨h₀, hh₀, C₂, hC₂, C, hC, hpow⟩ :=
    exists_powerFunction_le_fillDistance_pow_of_isBounded_interiorCone hγ
      (isBounded_mappedDomain S hbdd) hconeΨ (fun a b ↦ hk_iso.rkhs_kernel_one a b) hκ_iso_smooth
  refine ⟨h₀, hh₀, C₂, hC₂, C, hC, fun {ι} _ _ _ x hx hh_le ↦
    ⟨fillDistance_mappedNodes_pos hbdd hcone hS x, fun f y ↦ ?_⟩⟩
  have hP := hpow (pullbackDomainEquiv hS Ω ∘ x) hh_le (pullbackDomainEquiv hS Ω y)
  rw [pullbackDomainEquiv_apply_coe, ← powerFunction_twoLayeredNative hS hk_iso hk_tl x y] at hP
  exact ⟨(abs_sub_nodalInterpolant_le_powerFunction_mul_norm_sub
      (fun a b ↦ hk_tl.rkhs_kernel_one a b) (twoLayered_colloc_posDef hκ_spd hx) f y).trans
      (mul_le_mul_of_nonneg_right hP (norm_nonneg _)),
    (abs_sub_nodalInterpolant_le_powerFunction_mul_norm (fun a b ↦ hk_tl.rkhs_kernel_one a b)
      (twoLayered_colloc_posDef hκ_spd hx) f y).trans
      (mul_le_mul_of_nonneg_right hP (norm_nonneg _))⟩

/-- Repaired 2L fill-distance convergence bound for `twoLayeredKernel` on compact interior-cone
domains `Ω`. -/
theorem exists_abs_sub_nodalInterpolant_twoLayered_le_fillDistance_pow [NeZero d] {γ : ℕ}
    (hγ : 1 ≤ γ) {R θ : ℝ} (hcomp : IsCompact Ω) (hcone : Metric.HasInteriorConeCondition R θ Ω)
    {ϕ : ℝ → ℝ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : IsUnit S.det)
    (hκ_spd : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ twoLayeredKernel ϕ S a.1 b.1))
    (hκ_smooth : ContDiffOn ℝ (2 * γ : ℕ) (Function.uncurry (twoLayeredKernel ϕ S)) (Ω ×ˢ Ω)) :
    (let hk_tl := hκ_spd.posSemidef
    let : RKHS ℝ hk_tl.KolmogorovSpace Ω ℝ := hk_tl.rkhs
    ∃ h₀ > 0, ∃ C₂ > 0, ∃ C > 0,
      ∀ {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] (x : ι → Ω), Function.Injective x →
        Metric.fillDistance (Set.range (mappedNodes S x)) (mappedDomain S Ω) ≤ h₀ →
        0 < Metric.fillDistance (Set.range (mappedNodes S x)) (mappedDomain S Ω) ∧
        ∀ (f : hk_tl.KolmogorovSpace) (y : Ω),
          |f y - nodalInterpolant (twoLayeredKernel ϕ S) (fun j ↦ (x j).1) (fun j ↦ f (x j)) y.1| ≤
            twoLayeredPowerBound C C₂ γ S Ω (isotropicKernel ϕ 1) x y *
              ‖f - RKHS.kernelInterpolant hk_tl.KolmogorovSpace x (fun j ↦ f (x j))‖ ∧
          |f y - nodalInterpolant (twoLayeredKernel ϕ S) (fun j ↦ (x j).1) (fun j ↦ f (x j)) y.1| ≤
            twoLayeredPowerBound C C₂ γ S Ω (isotropicKernel ϕ 1) x y * ‖f‖) :=
  exists_abs_sub_nodalInterpolant_twoLayered_le_fillDistance_pow_of_isBounded hγ hcomp.isBounded
    hcone hS hκ_spd (by rwa [hcomp.isClosed.closure_eq])

/-- Repaired 2L fill-distance convergence bound for `twoLayeredKernel` on compact convex `Ω` with
nonempty interior. -/
theorem exists_abs_sub_nodalInterpolant_twoLayered_le_fillDistance_pow_of_convex [NeZero d] {γ : ℕ}
    (hγ : 1 ≤ γ) (hcomp : IsCompact Ω) (hconv : Convex ℝ Ω) (hint : (interior Ω).Nonempty)
    {ϕ : ℝ → ℝ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : IsUnit S.det)
    (hκ_spd : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ twoLayeredKernel ϕ S a.1 b.1))
    (hκ_smooth : ContDiffOn ℝ (2 * γ : ℕ) (Function.uncurry (twoLayeredKernel ϕ S)) (Ω ×ˢ Ω)) :
    (let hk_tl := hκ_spd.posSemidef
    let : RKHS ℝ hk_tl.KolmogorovSpace Ω ℝ := hk_tl.rkhs
    ∃ h₀ > 0, ∃ C₂ > 0, ∃ C > 0,
      ∀ {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] (x : ι → Ω), Function.Injective x →
        Metric.fillDistance (Set.range (mappedNodes S x)) (mappedDomain S Ω) ≤ h₀ →
        0 < Metric.fillDistance (Set.range (mappedNodes S x)) (mappedDomain S Ω) ∧
        ∀ (f : hk_tl.KolmogorovSpace) (y : Ω),
          |f y - nodalInterpolant (twoLayeredKernel ϕ S) (fun j ↦ (x j).1) (fun j ↦ f (x j)) y.1| ≤
            twoLayeredPowerBound C C₂ γ S Ω (isotropicKernel ϕ 1) x y *
              ‖f - RKHS.kernelInterpolant hk_tl.KolmogorovSpace x (fun j ↦ f (x j))‖ ∧
          |f y - nodalInterpolant (twoLayeredKernel ϕ S) (fun j ↦ (x j).1) (fun j ↦ f (x j)) y.1| ≤
            twoLayeredPowerBound C C₂ γ S Ω (isotropicKernel ϕ 1) x y * ‖f‖) := by
  obtain ⟨_, _, _, _, hcone⟩ := hconv.exists_hasInteriorConeCondition hcomp.isBounded hint
  exact exists_abs_sub_nodalInterpolant_twoLayered_le_fillDistance_pow hγ hcomp hcone hS hκ_spd
    hκ_smooth

/-- Quadratic norm characterization of `RKHS.nodalSubspace` for `twoLayeredKernel ϕ S`. -/
theorem norm_sq_eq_dotProduct_inv_of_mem_nodalSubspace_twoLayered
    {ϕ : ℝ → ℝ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hκ_spd : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ twoLayeredKernel ϕ S a.1 b.1))
    {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → Ω} (hx : Function.Injective x) :
    (let hk_tl := hκ_spd.posSemidef; let : RKHS ℝ hk_tl.KolmogorovSpace Ω ℝ := hk_tl.rkhs
    ∀ f : hk_tl.KolmogorovSpace,
      (‖f‖ = Real.sqrt (dotProduct (fun i ↦ f (x i))
          ((kernelCollocMatrix (twoLayeredKernel ϕ S) (fun i ↦ (x i).1))⁻¹ *ᵥ
            fun i ↦ f (x i))) ↔ f ∈ RKHS.nodalSubspace hk_tl.KolmogorovSpace x) ∧
      (f ∈ RKHS.nodalSubspace hk_tl.KolmogorovSpace x → ∀ y : Ω, f y - nodalInterpolant
        (twoLayeredKernel ϕ S) (fun j ↦ (x j).1) (fun j ↦ f (x j)) y.1 = 0)) := by
  intro hk_tl _ f; refine ⟨norm_eq_sqrt_dotProduct_iff_mem_nodalSubspace
    (fun a b ↦ hk_tl.rkhs_kernel_one a b) (twoLayered_colloc_posDef hκ_spd hx) f, fun hf y ↦ ?_⟩
  rw [nodalInterpolant_subtype_eq_rkhs (fun a b ↦ hk_tl.rkhs_kernel_one a b),
    ← eq_kernelInterpolant_of_mem_nodalSubspace (twoLayered_colloc_posDef hκ_spd hx) hf, sub_self]
end TwoLayeredConvergence

end Papers.arxiv_2509_07806
end
