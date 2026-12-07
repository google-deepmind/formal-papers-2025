module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uwe D. Hanebeck, "Newton-Flow Particle
   Filters based on Generalized Cramér Distance", arXiv:2509.00182 (v2),
   https://arxiv.org/abs/2509.00182. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_00182.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Generalized Cramér Distance Calculus and Hessian Properties

Formalization of Appendix A (`Appendix.tex`, Subsections A.1–A.3) and the symmetry / distance
properties cited in the abstract of Uwe D. Hanebeck, *Newton-Flow Particle Filters based on
Generalized Cramér Distance* (`arXiv:2509.00182v2`):

- **Subsection A.1 (`Appendix.tex`, Eqs. `Eq_CvD`, (64)–(96))**: Parity and sign properties of
  the regularized kernel `cramerKernel`, symmetry and self-vanishing of `cramerDistCross`,
  `cramerMeanPenalty`, and `generalizedCramerDist`, and component-permutation invariance.
- **Subsection A.2 (`Appendix.tex`, Eqs. `Eq_Gradient`, (114)–(138))**: Exact Fréchet gradients
  of `cramerKernel`, `cramerMeanPenalty`, and `generalizedCramerDist` with respect to particle
  positions `x_k`, plus vanishing of the gradient block when `f = f̃`.
- **Subsection A.3 (`Appendix.tex`, Eqs. `Eq_Hessian`, (171), (187), (205))**: Exact Fréchet
  derivatives of `cramerKernelGrad` and `cramerGradBlock`, unconditional symmetry of the full
  `(L * N) × (L * N)` Hessian matrix `cramerHessMatrix`, sufficient conditions for positive
  definiteness (block diagonal dominance and large penalty `K` for a single particle), and a
  counterexample showing positive definiteness does not hold unconditionally for small `K`.
-/

namespace Papers.arxiv_2509_00182

open scoped BigOperators InnerProductSpace Matrix
open InnerProductSpace Matrix

public section

/-! ### Subsection A.1: Distance Measure Properties -/

private lemma denom_pos_of_ne_zero {N : ℕ} {d_min : ℝ} (hd : d_min ≠ 0)
    (d : EuclideanSpace ℝ (Fin N)) : 0 < d_min ^ 2 + ‖d‖ ^ 2 :=
  add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hd) (sq_nonneg _)

/-- Evenness of the regularized generalized Cramér kernel: `𝒟(-d) = 𝒟(d)`. -/
theorem cramerKernel_neg {N : ℕ} (d_min : ℝ) (d : EuclideanSpace ℝ (Fin N)) :
    cramerKernel d_min (-d) = cramerKernel d_min d := by
  simp [cramerKernel_apply, norm_neg]

/-- Vanishing of the regularized generalized Cramér kernel at zero separation: `𝒟(0) = 0`. -/
theorem cramerKernel_zero {N : ℕ} (d_min : ℝ) :
    cramerKernel d_min (0 : EuclideanSpace ℝ (Fin N)) = 0 := by
  simp [cramerKernel_apply]

/-- Nonpositivity of `𝒟(d)` when `0 < d_min² + ‖d‖² ≤ 1`
(`log(d_min² + ‖d‖²) ≤ 0`). -/
theorem cramerKernel_nonpos_of_add_le_one {N : ℕ} {d_min : ℝ}
    {d : EuclideanSpace ℝ (Fin N)} (hpos : 0 < d_min ^ 2 + ‖d‖ ^ 2)
    (hle : d_min ^ 2 + ‖d‖ ^ 2 ≤ 1) :
    cramerKernel d_min d ≤ 0 := by
  rw [cramerKernel_apply]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (Real.log_nonpos hpos.le hle)

/-- Symmetry of the cross-interaction term `D_{xx̃} = D_{x̃x}` (`Appendix.tex`, Eq. (71)). -/
theorem cramerDistCross_symm {N L M : ℕ} (d_min : ℝ)
    (w : Fin L → ℝ) (x : Fin L → EuclideanSpace ℝ (Fin N))
    (w_ref : Fin M → ℝ) (x_ref : Fin M → EuclideanSpace ℝ (Fin N)) :
    cramerDistCross d_min w x w_ref x_ref = cramerDistCross d_min w_ref x_ref w x := by
  simp only [cramerDistCross_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have hneg : x i - x_ref j = -(x_ref j - x i) := (neg_sub (x_ref j) (x i)).symm
  rw [hneg, cramerKernel_neg]
  ring

/-- Symmetry of the mean-difference penalty `D_E` (`Appendix.tex`, Eq. (93)). -/
theorem cramerMeanPenalty_symm {N L M : ℕ}
    (w : Fin L → ℝ) (x : Fin L → EuclideanSpace ℝ (Fin N))
    (w_ref : Fin M → ℝ) (x_ref : Fin M → EuclideanSpace ℝ (Fin N)) :
    cramerMeanPenalty w x w_ref x_ref = cramerMeanPenalty w_ref x_ref w x := by
  simp only [cramerMeanPenalty_def]
  rw [← norm_neg, neg_sub]

/-- Vanishing of the mean-difference penalty for identical mixtures: `D_E(f, f) = 0`. -/
@[simp]
theorem cramerMeanPenalty_self {N L : ℕ}
    (w : Fin L → ℝ) (x : Fin L → EuclideanSpace ℝ (Fin N)) :
    cramerMeanPenalty w x w x = 0 := by
  simp [cramerMeanPenalty_def]

/-- Symmetry of the generalized Cramér-von Mises squared distance `D(f̃, f) = D(f, f̃)`
(`Abstract.tex`, line 1; `Appendix.tex`, Eq. `Eq_CvD`). -/
theorem generalizedCramerDist_symm {N L M : ℕ} (K d_min : ℝ)
    (w_ref : Fin M → ℝ) (x_ref : Fin M → EuclideanSpace ℝ (Fin N))
    (w : Fin L → ℝ) (x : Fin L → EuclideanSpace ℝ (Fin N)) :
    generalizedCramerDist K d_min w_ref x_ref w x =
      generalizedCramerDist K d_min w x w_ref x_ref := by
  simp only [generalizedCramerDist_def]
  rw [cramerDistCross_symm d_min w x w_ref x_ref, cramerMeanPenalty_symm]
  ring

/-- Vanishing of the generalized Cramér-von Mises squared distance for identical mixtures:
`D(f, f) = 0` (`Appendix.tex`, Eq. `Eq_CvD`). -/
@[simp]
theorem generalizedCramerDist_self {N L : ℕ} (K d_min : ℝ)
    (w : Fin L → ℝ) (x : Fin L → EuclideanSpace ℝ (Fin N)) :
    generalizedCramerDist K d_min w x w x = 0 := by
  simp only [generalizedCramerDist_def, cramerMeanPenalty_self, mul_zero, add_zero]
  ring

/-- Invariance of `generalizedCramerDist` under permutation of the approximating components. -/
theorem generalizedCramerDist_perm_left {N L M : ℕ} (K d_min : ℝ)
    (w_ref : Fin M → ℝ) (x_ref : Fin M → EuclideanSpace ℝ (Fin N))
    (w : Fin L → ℝ) (x : Fin L → EuclideanSpace ℝ (Fin N)) (σ : Equiv.Perm (Fin L)) :
    generalizedCramerDist K d_min w_ref x_ref (w ∘ σ) (x ∘ σ) =
      generalizedCramerDist K d_min w_ref x_ref w x := by
  simp only [generalizedCramerDist_def, cramerDistCross_def, cramerMeanPenalty_def,
    Function.comp_apply]
  have h1 :
      (∑ i : Fin L, ∑ j : Fin M, w (σ i) * w_ref j * cramerKernel d_min (x (σ i) - x_ref j)) =
      ∑ i : Fin L, ∑ j : Fin M, w i * w_ref j * cramerKernel d_min (x i - x_ref j) :=
    Equiv.sum_comp σ fun i => ∑ j : Fin M, w i * w_ref j * cramerKernel d_min (x i - x_ref j)
  have h2 :
      (∑ i : Fin L, ∑ j : Fin L, w (σ i) * w (σ j) * cramerKernel d_min (x (σ i) - x (σ j))) =
      ∑ i : Fin L, ∑ j : Fin L, w i * w j * cramerKernel d_min (x i - x j) := by
    rw [Equiv.sum_comp σ fun i =>
      ∑ j : Fin L, w i * w (σ j) * cramerKernel d_min (x i - x (σ j))]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Equiv.sum_comp σ fun j => w i * w j * cramerKernel d_min (x i - x j)
  have h3 : (∑ i : Fin L, w (σ i) • x (σ i)) = ∑ i : Fin L, w i • x i :=
    Equiv.sum_comp σ fun i => w i • x i
  rw [h1, h2, h3]

/-- Invariance of `generalizedCramerDist` under permutation of the reference components. -/
theorem generalizedCramerDist_perm_right {N L M : ℕ} (K d_min : ℝ)
    (w_ref : Fin M → ℝ) (x_ref : Fin M → EuclideanSpace ℝ (Fin N))
    (w : Fin L → ℝ) (x : Fin L → EuclideanSpace ℝ (Fin N)) (τ : Equiv.Perm (Fin M)) :
    generalizedCramerDist K d_min (w_ref ∘ τ) (x_ref ∘ τ) w x =
      generalizedCramerDist K d_min w_ref x_ref w x := by
  rw [generalizedCramerDist_symm, generalizedCramerDist_perm_left, generalizedCramerDist_symm]

/-- Nonnegativity of `generalizedCramerDistSqrt = √D` (`Appendix.tex`, line 51). -/
theorem generalizedCramerDistSqrt_nonneg {N L M : ℕ} (K d_min : ℝ)
    (w_ref : Fin M → ℝ) (x_ref : Fin M → EuclideanSpace ℝ (Fin N))
    (w : Fin L → ℝ) (x : Fin L → EuclideanSpace ℝ (Fin N)) :
    0 ≤ generalizedCramerDistSqrt K d_min w_ref x_ref w x :=
  Real.sqrt_nonneg _

/-- Symmetry of `generalizedCramerDistSqrt = √D` (`Appendix.tex`, line 51 and Eq. (48)). -/
theorem generalizedCramerDistSqrt_symm {N L M : ℕ} (K d_min : ℝ)
    (w_ref : Fin M → ℝ) (x_ref : Fin M → EuclideanSpace ℝ (Fin N))
    (w : Fin L → ℝ) (x : Fin L → EuclideanSpace ℝ (Fin N)) :
    generalizedCramerDistSqrt K d_min w_ref x_ref w x =
      generalizedCramerDistSqrt K d_min w x w_ref x_ref := by
  simp only [generalizedCramerDistSqrt_def, generalizedCramerDist_symm]

/-- Vanishing of `generalizedCramerDistSqrt = √D` for identical mixtures (`Appendix.tex`,
line 51). -/
@[simp]
theorem generalizedCramerDistSqrt_self {N L : ℕ} (K d_min : ℝ)
    (w : Fin L → ℝ) (x : Fin L → EuclideanSpace ℝ (Fin N)) :
    generalizedCramerDistSqrt K d_min w x w x = 0 := by
  simp [generalizedCramerDistSqrt_def]

/-- Invariance of `generalizedCramerDistSqrt` under permutation of approximating components. -/
theorem generalizedCramerDistSqrt_perm_left {N L M : ℕ} (K d_min : ℝ)
    (w_ref : Fin M → ℝ) (x_ref : Fin M → EuclideanSpace ℝ (Fin N))
    (w : Fin L → ℝ) (x : Fin L → EuclideanSpace ℝ (Fin N)) (σ : Equiv.Perm (Fin L)) :
    generalizedCramerDistSqrt K d_min w_ref x_ref (w ∘ σ) (x ∘ σ) =
      generalizedCramerDistSqrt K d_min w_ref x_ref w x := by
  simp only [generalizedCramerDistSqrt_def, generalizedCramerDist_perm_left]

/-- Invariance of `generalizedCramerDistSqrt` under permutation of reference components. -/
theorem generalizedCramerDistSqrt_perm_right {N L M : ℕ} (K d_min : ℝ)
    (w_ref : Fin M → ℝ) (x_ref : Fin M → EuclideanSpace ℝ (Fin N))
    (w : Fin L → ℝ) (x : Fin L → EuclideanSpace ℝ (Fin N)) (τ : Equiv.Perm (Fin M)) :
    generalizedCramerDistSqrt K d_min (w_ref ∘ τ) (x_ref ∘ τ) w x =
      generalizedCramerDistSqrt K d_min w_ref x_ref w x := by
  simp only [generalizedCramerDistSqrt_def, generalizedCramerDist_perm_right]

/-- Whenever `0 ≤ D`, squaring `√D` recovers `generalizedCramerDist = D` (`Appendix.tex`,
line 51 and Eq. (48)). -/
theorem generalizedCramerDistSqrt_sq_of_nonneg {N L M : ℕ} {K d_min : ℝ}
    {w_ref : Fin M → ℝ} {x_ref : Fin M → EuclideanSpace ℝ (Fin N)}
    {w : Fin L → ℝ} {x : Fin L → EuclideanSpace ℝ (Fin N)}
    (hD : 0 ≤ generalizedCramerDist K d_min w_ref x_ref w x) :
    generalizedCramerDistSqrt K d_min w_ref x_ref w x ^ 2 =
      generalizedCramerDist K d_min w_ref x_ref w x :=
  Real.sq_sqrt hD

/-! ### Subsection A.2: Exact Gradient -/

/-- Oddness of the half-gradient vector field: `𝒢(-d) = -𝒢(d)` (`Appendix.tex`, Eq. (133)). -/
theorem cramerKernelGrad_neg {N : ℕ} (d_min : ℝ) (d : EuclideanSpace ℝ (Fin N)) :
    cramerKernelGrad d_min (-d) = -cramerKernelGrad d_min d := by
  simp [cramerKernelGrad_apply, norm_neg, smul_neg]

/-- Vanishing of the half-gradient vector field at zero: `𝒢(0) = 0`. -/
theorem cramerKernelGrad_zero {N : ℕ} (d_min : ℝ) :
    cramerKernelGrad d_min (0 : EuclideanSpace ℝ (Fin N)) = 0 := by
  simp [cramerKernelGrad_apply]

/-- Exact gradient of the regularized generalized Cramér kernel
`𝒟(d) = ‖d‖² log(d_min² + ‖d‖²)` for `d_min ≠ 0`: `∇𝒟(d) = 2 • 𝒢(d)`
(`Appendix.tex`, Eqs. (129)–(138)). -/
theorem hasGradientAt_cramerKernel {N : ℕ} {d_min : ℝ} (hd : d_min ≠ 0)
    (d : EuclideanSpace ℝ (Fin N)) :
    HasGradientAt (cramerKernel d_min) (2 • cramerKernelGrad d_min d) d := by
  have hpos : 0 < d_min ^ 2 + ‖d‖ ^ 2 := denom_pos_of_ne_zero hd d
  have hne : d_min ^ 2 + ‖d‖ ^ 2 ≠ 0 := ne_of_gt hpos
  have hnsq : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin N) => ‖u‖ ^ 2)
      (2 • innerSL ℝ d) d := by
    simpa using (hasFDerivAt_id d).norm_sq
  have hlog_deriv : HasDerivAt (fun t : ℝ => Real.log (d_min ^ 2 + t))
      ((d_min ^ 2 + ‖d‖ ^ 2)⁻¹) (‖d‖ ^ 2) :=
    (((Real.hasDerivAt_log hne).comp (‖d‖ ^ 2)
      ((hasDerivAt_id (‖d‖ ^ 2)).const_add _)).congr_deriv
      (mul_one _)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl)
  have hlog : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin N) => Real.log (d_min ^ 2 + ‖u‖ ^ 2))
      ((d_min ^ 2 + ‖d‖ ^ 2)⁻¹ • (2 • innerSL ℝ d)) d :=
    (hlog_deriv.comp_hasFDerivAt d hnsq).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl)
  have hprod : HasFDerivAt (cramerKernel d_min)
      (‖d‖ ^ 2 • ((d_min ^ 2 + ‖d‖ ^ 2)⁻¹ • (2 • innerSL ℝ d)) +
        Real.log (d_min ^ 2 + ‖d‖ ^ 2) • (2 • innerSL ℝ d)) d :=
    (hnsq.mul hlog).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hprod.congr_fderiv ?_
  ext v
  simp only [cramerKernelGrad_apply, toDual_apply_apply, two_smul, inner_add_right,
    real_inner_smul_right, real_inner_comm, add_apply, smul_apply, coe_innerSL_apply,
    smul_eq_mul, div_eq_mul_inv]
  ring

private lemma hasGradientAt_cramerKernel_sub {N : ℕ} {d_min : ℝ} (hd : d_min ≠ 0)
    (c y : EuclideanSpace ℝ (Fin N)) :
    HasGradientAt (fun u : EuclideanSpace ℝ (Fin N) => cramerKernel d_min (u - c))
      (2 • cramerKernelGrad d_min (y - c)) y := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hcomp := (hasGradientAt_cramerKernel hd (y - c)).hasFDerivAt.comp y
    ((hasFDerivAt_id y).sub_const c)
  refine hcomp.congr_fderiv ?_
  ext v
  simp [toDual_apply_apply]

/-- Exact gradient of the mean-difference penalty `D_E` with respect to particle location `x_k`
(`Appendix.tex`, Eq. (120)). -/
theorem hasGradientAt_cramerMeanPenalty_update {N L M : ℕ}
    (w : Fin L → ℝ) (x : Fin L → EuclideanSpace ℝ (Fin N))
    (w_ref : Fin M → ℝ) (x_ref : Fin M → EuclideanSpace ℝ (Fin N)) (k : Fin L) :
    HasGradientAt
      (fun x_k => cramerMeanPenalty w (Function.update x k x_k) w_ref x_ref)
      ((2 * w k) • ((∑ i : Fin L, w i • x i) - (∑ j : Fin M, w_ref j • x_ref j)))
      (x k) := by
  let rest : EuclideanSpace ℝ (Fin N) :=
    (∑ i ∈ Finset.univ.erase k, w i • x i) - (∑ j : Fin M, w_ref j • x_ref j)
  have hsum_eq : ∀ y : EuclideanSpace ℝ (Fin N),
      (∑ i : Fin L, w i • Function.update x k y i) - (∑ j : Fin M, w_ref j • x_ref j) =
        w k • y + rest := by
    intro y
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), Function.update_self]
    have herase : (∑ i ∈ Finset.univ.erase k, w i • Function.update x k y i) =
        ∑ i ∈ Finset.univ.erase k, w i • x i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [herase]
    dsimp [rest]
    abel
  have hval : w k • x k + rest =
      (∑ i : Fin L, w i • x i) - (∑ j : Fin M, w_ref j • x_ref j) := by
    simpa [Function.update_eq_self] using (hsum_eq (x k)).symm
  have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) => w k • y + rest)
      (w k • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))) (x k) :=
    ((hasFDerivAt_id (x k)).const_smul (w k)).add_const rest
  have hnsq : HasFDerivAt
      (fun x_k => cramerMeanPenalty w (Function.update x k x_k) w_ref x_ref)
      ((2 • innerSL ℝ (w k • x k + rest)).comp
        (w k • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))))
      (x k) :=
    hlin.norm_sq.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => by simp [cramerMeanPenalty_def, hsum_eq y])
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hnsq.congr_fderiv ?_
  ext v
  simp only [hval, toDual_apply_apply, real_inner_comm, ContinuousLinearMap.comp_apply,
    smul_apply, coe_innerSL_apply, ContinuousLinearMap.id_apply, inner_smul_right, nsmul_eq_mul,
    Nat.cast_ofNat]
  ring

private lemma hasGradientAt_cramerDistCross_ref_update {N L M : ℕ} {d_min : ℝ}
    (hd : d_min ≠ 0) (w : Fin L → ℝ) (x : Fin L → EuclideanSpace ℝ (Fin N))
    (w_ref : Fin M → ℝ) (x_ref : Fin M → EuclideanSpace ℝ (Fin N)) (k : Fin L) :
    HasGradientAt
      (fun x_k => cramerDistCross d_min w (Function.update x k x_k) w_ref x_ref)
      ((2 * w k) • ∑ j : Fin M, w_ref j • cramerKernelGrad d_min (x k - x_ref j))
      (x k) := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let tail : ℝ := ∑ i ∈ Finset.univ.erase k, ∑ j : Fin M,
    w i * w_ref j * cramerKernel d_min (x i - x_ref j)
  have hdecomp : ∀ y : EuclideanSpace ℝ (Fin N),
      cramerDistCross d_min w (Function.update x k y) w_ref x_ref =
        (∑ j : Fin M, w k * w_ref j * cramerKernel d_min (y - x_ref j)) + tail := by
    intro y
    simp only [cramerDistCross_def, tail]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j _ => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have hsum : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin N) =>
        ∑ j : Fin M, w k * w_ref j * cramerKernel d_min (y - x_ref j))
      (∑ j : Fin M, (w k * w_ref j) •
        (toDual ℝ (EuclideanSpace ℝ (Fin N)) (2 • cramerKernelGrad d_min (x k - x_ref j))))
      (x k) := by
    refine HasFDerivAt.fun_sum fun j _ => ?_
    exact ((hasGradientAt_cramerKernel_sub hd (x_ref j) (x k)).hasFDerivAt).const_mul _
  have hall : HasFDerivAt
      (fun x_k => cramerDistCross d_min w (Function.update x k x_k) w_ref x_ref)
      (∑ j : Fin M, (w k * w_ref j) •
        (toDual ℝ (EuclideanSpace ℝ (Fin N)) (2 • cramerKernelGrad d_min (x k - x_ref j))))
      (x k) :=
    (hsum.add_const tail).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => hdecomp y)
  refine hall.congr_fderiv ?_
  ext v
  simp only [map_smul, map_sum, toDual_apply_apply, sum_apply, smul_apply, smul_eq_mul,
    two_smul, inner_add_left]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma hasGradientAt_cramerDistCross_self_update {N L : ℕ} {d_min : ℝ} (hd : d_min ≠ 0)
    (w : Fin L → ℝ) (x : Fin L → EuclideanSpace ℝ (Fin N)) (k : Fin L) :
    HasGradientAt
      (fun x_k => cramerDistCross d_min w (Function.update x k x_k) w (Function.update x k x_k))
      ((4 * w k) • ∑ i ∈ Finset.univ.erase k, w i • cramerKernelGrad d_min (x k - x i))
      (x k) := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let tail : ℝ := ∑ i ∈ Finset.univ.erase k, ∑ j ∈ Finset.univ.erase k,
    w i * w j * cramerKernel d_min (x i - x j)
  have hdecomp : ∀ y : EuclideanSpace ℝ (Fin N),
      cramerDistCross d_min w (Function.update x k y) w (Function.update x k y) =
        (∑ i ∈ Finset.univ.erase k, 2 * w k * w i * cramerKernel d_min (y - x i)) + tail := by
    intro y
    simp only [cramerDistCross_def, tail]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ k), Function.update_self, sub_self,
      cramerKernel_zero, mul_zero, zero_add]
    have hrow : (∑ j ∈ Finset.univ.erase k,
        w k * w j * cramerKernel d_min (y - Function.update x k y j)) =
        ∑ i ∈ Finset.univ.erase k, w k * w i * cramerKernel d_min (y - x i) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have hcol : (∑ i ∈ Finset.univ.erase k, ∑ j : Fin L, w i * w j *
          cramerKernel d_min (Function.update x k y i - Function.update x k y j)) =
        (∑ i ∈ Finset.univ.erase k, w k * w i * cramerKernel d_min (y - x i)) + tail := by
      have hsplit : ∀ i ∈ Finset.univ.erase k,
          (∑ j : Fin L, w i * w j *
            cramerKernel d_min (Function.update x k y i - Function.update x k y j)) =
            w k * w i * cramerKernel d_min (y - x i) +
              ∑ j ∈ Finset.univ.erase k, w i * w j * cramerKernel d_min (x i - x j) := by
        intro i hi
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
          Function.update_of_ne (Finset.ne_of_mem_erase hi), Function.update_self]
        have hneg : x i - y = -(y - x i) := (neg_sub y (x i)).symm
        rw [hneg, cramerKernel_neg]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun j hj => ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    rw [hrow, hcol, ← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hsum : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin N) =>
        ∑ i ∈ Finset.univ.erase k, 2 * w k * w i * cramerKernel d_min (y - x i))
      (∑ i ∈ Finset.univ.erase k, (2 * w k * w i) •
        (toDual ℝ (EuclideanSpace ℝ (Fin N)) (2 • cramerKernelGrad d_min (x k - x i))))
      (x k) := by
    refine HasFDerivAt.fun_sum fun i _ => ?_
    exact ((hasGradientAt_cramerKernel_sub hd (x i) (x k)).hasFDerivAt).const_mul _
  have hall : HasFDerivAt
      (fun x_k => cramerDistCross d_min w (Function.update x k x_k) w (Function.update x k x_k))
      (∑ i ∈ Finset.univ.erase k, (2 * w k * w i) •
        (toDual ℝ (EuclideanSpace ℝ (Fin N)) (2 • cramerKernelGrad d_min (x k - x i))))
      (x k) :=
    (hsum.add_const tail).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => hdecomp y)
  refine hall.congr_fderiv ?_
  ext v
  simp only [map_smul, map_sum, toDual_apply_apply, sum_apply, smul_apply, smul_eq_mul,
    two_smul, inner_add_left]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Exact gradient of the generalized Cramér-von Mises squared distance `D(f̃, f)` with respect to
particle location `x_k` (`Appendix.tex`, Eq. `Eq_Gradient`). -/
theorem hasGradientAt_generalizedCramerDist_update {N L M : ℕ} {K d_min : ℝ} (hd : d_min ≠ 0)
    (w_ref : Fin M → ℝ) (x_ref : Fin M → EuclideanSpace ℝ (Fin N))
    (w : Fin L → ℝ) (x : Fin L → EuclideanSpace ℝ (Fin N)) (k : Fin L) :
    HasGradientAt
      (fun x_k => generalizedCramerDist K d_min w_ref x_ref w (Function.update x k x_k))
      (cramerGradBlock K d_min w_ref x_ref w x k)
      (x k) := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hconst : HasFDerivAt
      (fun _ : EuclideanSpace ℝ (Fin N) => cramerDistCross d_min w_ref x_ref w_ref x_ref)
      (0 : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) (x k) :=
    hasFDerivAt_const _ _
  have hcross :=
    (hasGradientAt_cramerDistCross_ref_update hd w x w_ref x_ref k).hasFDerivAt.const_mul 2
  have hself := (hasGradientAt_cramerDistCross_self_update hd w x k).hasFDerivAt
  have hpen := (hasGradientAt_cramerMeanPenalty_update w x w_ref x_ref k).hasFDerivAt.const_mul K
  have hall := ((hconst.sub hcross).add hself).add hpen
  refine hall.congr_fderiv ?_
  ext v
  simp only [cramerGradBlock_def, map_add, map_sub, map_smul, toDual_apply_apply,
    add_apply, sub_apply, smul_apply, zero_apply, smul_eq_mul]
  ring

/-- Exact gradient of `√D` (`Appendix.tex`, line 51) at any configuration with `0 < D`:
`∇(√D) = (1 / (2 √D)) • G_k`, showing stationary points match those of `D` (`Appendix.tex`,
line 111, fn. 1). -/
theorem hasGradientAt_generalizedCramerDistSqrt_update {N L M : ℕ} {K d_min : ℝ}
    (hd : d_min ≠ 0) (w_ref : Fin M → ℝ) (x_ref : Fin M → EuclideanSpace ℝ (Fin N))
    (w : Fin L → ℝ) (x : Fin L → EuclideanSpace ℝ (Fin N)) (k : Fin L)
    (hD : 0 < generalizedCramerDist K d_min w_ref x_ref w x) :
    HasGradientAt
      (fun x_k => generalizedCramerDistSqrt K d_min w_ref x_ref w (Function.update x k x_k))
      ((1 / (2 * generalizedCramerDistSqrt K d_min w_ref x_ref w x)) •
        cramerGradBlock K d_min w_ref x_ref w x k)
      (x k) := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hf : HasFDerivAt
      (fun x_k => generalizedCramerDist K d_min w_ref x_ref w (Function.update x k x_k))
      (toDual ℝ (EuclideanSpace ℝ (Fin N)) (cramerGradBlock K d_min w_ref x_ref w x k))
      (x k) :=
    (hasGradientAt_generalizedCramerDist_update hd w_ref x_ref w x k).hasFDerivAt
  have hup : Function.update x k (x k) = x := Function.update_eq_self k x
  have hne : generalizedCramerDist K d_min w_ref x_ref w (Function.update x k (x k)) ≠ 0 := by
    rw [hup]
    exact hD.ne'
  have hsqrt : HasDerivAt Real.sqrt
      (1 / (2 * Real.sqrt
        (generalizedCramerDist K d_min w_ref x_ref w (Function.update x k (x k)))))
      (generalizedCramerDist K d_min w_ref x_ref w (Function.update x k (x k))) := by
    simpa [one_div, mul_comm, mul_left_comm, mul_assoc] using
      (Real.hasDerivAt_sqrt hne)
  have hcomp := hsqrt.comp_hasFDerivAt (x k) hf
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [generalizedCramerDistSqrt_def, hup, smul_apply, map_smul,
    toDual_apply_apply, smul_eq_mul]

/-- Vanishing of the partial gradient block `G_k` when `f = f̃` (`M = L`, `w_ref = w`,
`x_ref = x`). -/
@[simp]
theorem cramerGradBlock_self {N L : ℕ} (K d_min : ℝ)
    (w : Fin L → ℝ) (x : Fin L → EuclideanSpace ℝ (Fin N)) (k : Fin L) :
    cramerGradBlock K d_min w x w x k = 0 := by
  simp only [cramerGradBlock_def, sub_self, smul_zero, add_zero]
  have hsum : (∑ i ∈ Finset.univ.erase k, w i • cramerKernelGrad d_min (x k - x i)) =
      ∑ j : Fin L, w j • cramerKernelGrad d_min (x k - x j) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), sub_self, cramerKernelGrad_zero,
      smul_zero, zero_add]
  rw [hsum, sub_self, smul_zero]

/-! ### Subsection A.3: Exact Hessian & Symmetry / Positive Definiteness -/

/-- Evenness of the kernel Hessian matrix: `ℋ(-d) = ℋ(d)` (`Appendix.tex`, Eq. (187)). -/
@[simp]
theorem cramerKernelHess_neg {N : ℕ} (d_min : ℝ) (d : EuclideanSpace ℝ (Fin N)) :
    cramerKernelHess d_min (-d) = cramerKernelHess d_min d := by
  simp [cramerKernelHess_def, norm_neg, Matrix.vecMulVec_neg]

/-- Evaluation of the kernel Hessian matrix at zero separation: `ℋ(0) = log(d_min²) I_N`
(`Appendix.tex`, Eq. (187)). -/
@[simp]
theorem cramerKernelHess_zero {N : ℕ} (d_min : ℝ) :
    cramerKernelHess d_min (0 : EuclideanSpace ℝ (Fin N)) =
      Real.log (d_min ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
  simp [cramerKernelHess_def]

/-- Symmetry of the kernel Hessian matrix: `ℋ(d)ᵀ = ℋ(d)` (`Appendix.tex`, Eq. (187)). -/
theorem cramerKernelHess_isSymm {N : ℕ} (d_min : ℝ) (d : EuclideanSpace ℝ (Fin N)) :
    (cramerKernelHess d_min d).IsSymm := by
  ext a b
  simp only [Matrix.transpose_apply, cramerKernelHess_def, Matrix.add_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Matrix.one_apply, smul_eq_mul, eq_comm (a := b) (b := a)]
  ring

private lemma toEuclideanLin_cramerKernelHess_apply {N : ℕ} (d_min : ℝ)
    (d v : EuclideanSpace ℝ (Fin N)) :
    Matrix.toEuclideanLin (cramerKernelHess d_min d) v =
      (2 * ((2 * d_min ^ 2 + ‖d‖ ^ 2) / (d_min ^ 2 + ‖d‖ ^ 2) ^ 2) * inner ℝ d v) • d +
        (‖d‖ ^ 2 / (d_min ^ 2 + ‖d‖ ^ 2) + Real.log (d_min ^ 2 + ‖d‖ ^ 2)) • v := by
  ext a
  simp only [cramerKernelHess_def, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hone : (Matrix.toEuclideanLin (1 : Matrix (Fin N) (Fin N) ℝ) v).ofLp a = v.ofLp a := by
    simp [Matrix.toEuclideanLin]
  have hrank : (Matrix.toEuclideanLin (Matrix.vecMulVec d.ofLp d.ofLp) v).ofLp a =
      inner ℝ d v * d.ofLp a := by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.vecMulVec_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [hrank, hone]
  ring

/-- Exact Fréchet derivative of the half-gradient vector field `𝒢(d)`: `D𝒢(d) = ℋ(d)`
(`Appendix.tex`, Eq. (187)). -/
theorem hasFDerivAt_cramerKernelGrad {N : ℕ} {d_min : ℝ} (hd : d_min ≠ 0)
    (d : EuclideanSpace ℝ (Fin N)) :
    HasFDerivAt (cramerKernelGrad d_min)
      (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (cramerKernelHess d_min d))) d := by
  have hpos : 0 < d_min ^ 2 + ‖d‖ ^ 2 := denom_pos_of_ne_zero hd d
  have hne : d_min ^ 2 + ‖d‖ ^ 2 ≠ 0 := ne_of_gt hpos
  have hnsq : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin N) => ‖u‖ ^ 2)
      (2 • innerSL ℝ d) d := by
    simpa using (hasFDerivAt_id d).norm_sq
  have hphi_deriv : HasDerivAt (fun t : ℝ => t / (d_min ^ 2 + t) + Real.log (d_min ^ 2 + t))
      ((2 * d_min ^ 2 + ‖d‖ ^ 2) / (d_min ^ 2 + ‖d‖ ^ 2) ^ 2) (‖d‖ ^ 2) := by
    have h1 : HasDerivAt (fun t : ℝ => t) 1 (‖d‖ ^ 2) := hasDerivAt_id _
    have h2 : HasDerivAt (fun t : ℝ => d_min ^ 2 + t) 1 (‖d‖ ^ 2) :=
      (hasDerivAt_id _).const_add _
    have hdiv := h1.div h2 hne
    have hlog := (Real.hasDerivAt_log hne).comp (‖d‖ ^ 2) h2
    refine (hdiv.add hlog).congr_deriv ?_
    field_simp [hne]
    ring
  have hg : HasFDerivAt
      (fun u : EuclideanSpace ℝ (Fin N) =>
        ‖u‖ ^ 2 / (d_min ^ 2 + ‖u‖ ^ 2) + Real.log (d_min ^ 2 + ‖u‖ ^ 2))
      (((2 * d_min ^ 2 + ‖d‖ ^ 2) / (d_min ^ 2 + ‖d‖ ^ 2) ^ 2) •
        (2 • innerSL ℝ d)) d :=
    (hphi_deriv.comp_hasFDerivAt d hnsq).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl)
  have hsmul := (hg.smul (hasFDerivAt_id d)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ => rfl)
  refine hsmul.congr_fderiv ?_
  ext v a
  have hlin := congrArg (fun z : EuclideanSpace ℝ (Fin N) => z.ofLp a)
    (toEuclideanLin_cramerKernelHess_apply d_min d v)
  simp only [LinearMap.coe_toContinuousLinearMap', add_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, coe_innerSL_apply,
    ContinuousLinearMap.id_apply, id_eq, PiLp.add_apply, PiLp.smul_apply, nsmul_eq_mul,
    Nat.cast_ofNat, smul_eq_mul] at hlin ⊢
  linarith

/-- Exact Fréchet derivative of the `k`-th gradient block `G_k` with respect to `x_k`:
`∂G_k / ∂x_kᵀ = H_{kk}` (`Appendix.tex`, Eq. (171)). -/
theorem hasFDerivAt_cramerGradBlock_self {N L M : ℕ} {K d_min : ℝ} (hd : d_min ≠ 0)
    (w_ref : Fin M → ℝ) (x_ref : Fin M → EuclideanSpace ℝ (Fin N))
    (w : Fin L → ℝ) (x : Fin L → EuclideanSpace ℝ (Fin N)) (k : Fin L) :
    HasFDerivAt
      (fun x_k => cramerGradBlock K d_min w_ref x_ref w (Function.update x k x_k) k)
      (LinearMap.toContinuousLinearMap
        (Matrix.toEuclideanLin (cramerHessDiagBlock K d_min w_ref x_ref w x k)))
      (x k) := by
  let meanTail : EuclideanSpace ℝ (Fin N) :=
    (∑ i ∈ Finset.univ.erase k, w i • x i) - (∑ j : Fin M, w_ref j • x_ref j)
  have hdecomp : ∀ y : EuclideanSpace ℝ (Fin N),
      cramerGradBlock K d_min w_ref x_ref w (Function.update x k y) k =
        (4 * w k) •
          ((∑ i ∈ Finset.univ.erase k, w i • cramerKernelGrad d_min (y - x i)) -
            (∑ j : Fin M, w_ref j • cramerKernelGrad d_min (y - x_ref j))) +
          (2 * K * w k) • (w k • y + meanTail) := by
    intro y
    simp only [cramerGradBlock_def, Function.update_self, meanTail]
    congr 2
    · congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), Function.update_self]
      have herase : (∑ i ∈ Finset.univ.erase k, w i • Function.update x k y i) =
          ∑ i ∈ Finset.univ.erase k, w i • x i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [herase]
      abel
  have hsum1 : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin N) =>
        ∑ i ∈ Finset.univ.erase k, w i • cramerKernelGrad d_min (y - x i))
      (∑ i ∈ Finset.univ.erase k, w i •
        LinearMap.toContinuousLinearMap
          (Matrix.toEuclideanLin (cramerKernelHess d_min (x k - x i))))
      (x k) := by
    refine HasFDerivAt.fun_sum fun i _ => ?_
    exact ((hasFDerivAt_cramerKernelGrad hd (x k - x i)).comp (x k)
      ((hasFDerivAt_id (x k)).sub_const (x i))).const_smul (w i)
  have hsum2 : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin N) =>
        ∑ j : Fin M, w_ref j • cramerKernelGrad d_min (y - x_ref j))
      (∑ j : Fin M, w_ref j •
        LinearMap.toContinuousLinearMap
          (Matrix.toEuclideanLin (cramerKernelHess d_min (x k - x_ref j))))
      (x k) := by
    refine HasFDerivAt.fun_sum fun j _ => ?_
    exact ((hasFDerivAt_cramerKernelGrad hd (x k - x_ref j)).comp (x k)
      ((hasFDerivAt_id (x k)).sub_const (x_ref j))).const_smul (w_ref j)
  have hmean : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin N) => w k • y + meanTail)
      (w k • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))) (x k) :=
    ((hasFDerivAt_id (x k)).const_smul (w k)).add_const meanTail
  have hall : HasFDerivAt
      (fun x_k => cramerGradBlock K d_min w_ref x_ref w (Function.update x k x_k) k)
      ((4 * w k) •
        ((∑ i ∈ Finset.univ.erase k, w i •
          LinearMap.toContinuousLinearMap
            (Matrix.toEuclideanLin (cramerKernelHess d_min (x k - x i)))) -
          (∑ j : Fin M, w_ref j •
            LinearMap.toContinuousLinearMap
              (Matrix.toEuclideanLin (cramerKernelHess d_min (x k - x_ref j))))) +
        (2 * K * w k) • (w k • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))))
      (x k) :=
    (((hsum1.sub hsum2).const_smul (4 * w k)).add
      (hmean.const_smul (2 * K * w k))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y => hdecomp y)
  refine hall.congr_fderiv ?_
  ext v a
  simp only [cramerHessDiagBlock_def, map_add, map_sub, map_smul, map_sum,
    LinearMap.coe_toContinuousLinearMap', add_apply, sub_apply,
    smul_apply, sum_apply, ContinuousLinearMap.id_apply,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  have hone : (Matrix.toEuclideanLin (1 : Matrix (Fin N) (Fin N) ℝ) v).ofLp a = v.ofLp a := by
    simp [Matrix.toEuclideanLin]
  rw [hone]
  ring

/-- Exact Fréchet derivative of the `k`-th gradient block `G_k` with respect to `x_l` (`l ≠ k`):
`∂G_k / ∂x_lᵀ = H_{kl}` (`Appendix.tex`, Eq. (205)). -/
theorem hasFDerivAt_cramerGradBlock_of_ne {N L M : ℕ} {K d_min : ℝ} (hd : d_min ≠ 0)
    (w_ref : Fin M → ℝ) (x_ref : Fin M → EuclideanSpace ℝ (Fin N))
    (w : Fin L → ℝ) (x : Fin L → EuclideanSpace ℝ (Fin N)) {k l : Fin L} (hkl : l ≠ k) :
    HasFDerivAt
      (fun x_l => cramerGradBlock K d_min w_ref x_ref w (Function.update x l x_l) k)
      (LinearMap.toContinuousLinearMap
        (Matrix.toEuclideanLin (cramerHessOffDiagBlock K d_min w x k l)))
      (x l) := by
  have hl_mem : l ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hkl, Finset.mem_univ l⟩
  let c1 : EuclideanSpace ℝ (Fin N) :=
    ∑ i ∈ (Finset.univ.erase k).erase l, w i • cramerKernelGrad d_min (x k - x i)
  let c2 : EuclideanSpace ℝ (Fin N) :=
    ∑ j : Fin M, w_ref j • cramerKernelGrad d_min (x k - x_ref j)
  let meanTail : EuclideanSpace ℝ (Fin N) :=
    (∑ i ∈ Finset.univ.erase l, w i • x i) - (∑ j : Fin M, w_ref j • x_ref j)
  have hdecomp : ∀ y : EuclideanSpace ℝ (Fin N),
      cramerGradBlock K d_min w_ref x_ref w (Function.update x l y) k =
        (4 * w k) • ((w l • cramerKernelGrad d_min (x k - y) + c1) - c2) +
          (2 * K * w k) • (w l • y + meanTail) := by
    intro y
    simp only [cramerGradBlock_def, Function.update_of_ne hkl.symm, c1, c2, meanTail]
    congr 2
    · congr 1
      rw [← Finset.add_sum_erase _ _ hl_mem, Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l), Function.update_self]
      have herase : (∑ i ∈ Finset.univ.erase l, w i • Function.update x l y i) =
          ∑ i ∈ Finset.univ.erase l, w i • x i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [herase]
      abel
  have hkern : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin N) => w l • cramerKernelGrad d_min (x k - y))
      (w l •
        ((LinearMap.toContinuousLinearMap
          (Matrix.toEuclideanLin (cramerKernelHess d_min (x k - x l)))).comp
          (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)))))
      (x l) :=
    ((hasFDerivAt_cramerKernelGrad hd (x k - x l)).comp (x l)
      ((hasFDerivAt_id (x l)).const_sub (x k))).const_smul (w l)
  have hmean : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin N) => w l • y + meanTail)
      (w l • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))) (x l) :=
    ((hasFDerivAt_id (x l)).const_smul (w l)).add_const meanTail
  have hall := (((hkern.add_const c1).sub_const c2).const_smul (4 * w k)).add
    (hmean.const_smul (2 * K * w k))
  have hall' : HasFDerivAt
      (fun x_l => cramerGradBlock K d_min w_ref x_ref w (Function.update x l x_l) k)
      ((4 * w k) • (w l •
        ((LinearMap.toContinuousLinearMap
          (Matrix.toEuclideanLin (cramerKernelHess d_min (x k - x l)))).comp
          (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))))) +
        (2 * K * w k) • (w l • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))))
      (x l) :=
    hall.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => hdecomp y)
  refine hall'.congr_fderiv ?_
  ext v a
  simp only [cramerHessOffDiagBlock_def, map_sub, map_smul, two_smul, map_add,
    LinearMap.coe_toContinuousLinearMap', add_apply, sub_apply, smul_apply,
    ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply,
    map_neg, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
  have hone : (Matrix.toEuclideanLin (1 : Matrix (Fin N) (Fin N) ℝ) v).ofLp a = v.ofLp a := by
    simp [Matrix.toEuclideanLin]
  rw [hone]
  ring

private lemma cramerHessDiagBlock_isSymm {N L M : ℕ} (K d_min : ℝ)
    (w_ref : Fin M → ℝ) (x_ref : Fin M → EuclideanSpace ℝ (Fin N))
    (w : Fin L → ℝ) (x : Fin L → EuclideanSpace ℝ (Fin N)) (k : Fin L) :
    (cramerHessDiagBlock K d_min w_ref x_ref w x k).IsSymm := by
  ext a b
  simp only [Matrix.transpose_apply, cramerHessDiagBlock_def, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.sum_apply, Matrix.one_apply, smul_eq_mul, eq_comm (a := b) (b := a)]
  congr 2
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := congrFun (congrFun (cramerKernelHess_isSymm d_min (x k - x i)) a) b
    simp only [Matrix.transpose_apply] at h1
    rw [h1]
  · refine Finset.sum_congr rfl fun j _ => ?_
    have h2 := congrFun (congrFun (cramerKernelHess_isSymm d_min (x k - x_ref j)) a) b
    simp only [Matrix.transpose_apply] at h2
    rw [h2]

private lemma cramerHessOffDiagBlock_transpose {N L : ℕ} (K d_min : ℝ)
    (w : Fin L → ℝ) (x : Fin L → EuclideanSpace ℝ (Fin N)) (k l : Fin L) :
    (cramerHessOffDiagBlock K d_min w x k l)ᵀ = cramerHessOffDiagBlock K d_min w x l k := by
  ext a b
  simp only [Matrix.transpose_apply, cramerHessOffDiagBlock_def, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hneg : x k - x l = -(x l - x k) := (neg_sub (x l) (x k)).symm
  have hsymm : cramerKernelHess d_min (x k - x l) b a =
      cramerKernelHess d_min (x l - x k) a b := by
    rw [hneg, cramerKernelHess_neg]
    exact congrFun (congrFun (cramerKernelHess_isSymm d_min (x l - x k)) a) b
  simp only [hsymm, eq_comm (a := b) (b := a)]
  ring

/-- Unconditional symmetry of the full `(L * N) × (L * N)` block Hessian matrix `H`: `Hᵀ = H`
(`Appendix.tex`, line 217). -/
theorem cramerHessMatrix_isSymm {N L M : ℕ} (K d_min : ℝ)
    (w_ref : Fin M → ℝ) (x_ref : Fin M → EuclideanSpace ℝ (Fin N))
    (w : Fin L → ℝ) (x : Fin L → EuclideanSpace ℝ (Fin N)) :
    (cramerHessMatrix K d_min w_ref x_ref w x).IsSymm := by
  ext p q
  simp only [Matrix.transpose_apply, cramerHessMatrix_apply]
  by_cases hpq : p.1 = q.1
  · simp only [hpq, cramerHessBlock_self]
    exact congrFun (congrFun (cramerHessDiagBlock_isSymm K d_min w_ref x_ref w x q.1) p.2) q.2
  · rw [cramerHessBlock_of_ne K d_min w_ref x_ref w x (Ne.symm hpq),
      cramerHessBlock_of_ne K d_min w_ref x_ref w x hpq]
    exact congrFun (congrFun (cramerHessOffDiagBlock_transpose K d_min w x q.1 p.1) p.2) q.2

private lemma abs_dotProduct_mulVec_le {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (u z : Fin N → ℝ) :
    |dotProduct u (A *ᵥ z)| ≤
      (∑ a : Fin N, ∑ b : Fin N, |A a b|) *
        ((∑ a : Fin N, u a ^ 2) + (∑ b : Fin N, z b ^ 2)) / 2 := by
  have hmul : ∀ a b : Fin N,
      |u a * z b| ≤ ((∑ c : Fin N, u c ^ 2) + (∑ c : Fin N, z c ^ 2)) / 2 := by
    intro a b
    have ha : u a ^ 2 ≤ ∑ c : Fin N, u c ^ 2 :=
      Finset.single_le_sum (fun c _ => sq_nonneg (u c)) (Finset.mem_univ a)
    have hb : z b ^ 2 ≤ ∑ c : Fin N, z c ^ 2 :=
      Finset.single_le_sum (fun c _ => sq_nonneg (z c)) (Finset.mem_univ b)
    have h2ab : 2 * |u a * z b| ≤ u a ^ 2 + z b ^ 2 := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|u a| - |z b|), sq_abs (u a), sq_abs (z b)]
    linarith
  have hsum_le : |dotProduct u (A *ᵥ z)| ≤
      ∑ a : Fin N, ∑ b : Fin N,
        |A a b| * (((∑ c : Fin N, u c ^ 2) + (∑ c : Fin N, z c ^ 2)) / 2) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    calc |∑ a : Fin N, ∑ b : Fin N, u a * (A a b * z b)|
        ≤ ∑ a : Fin N, |∑ b : Fin N, u a * (A a b * z b)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : Fin N, ∑ b : Fin N, |u a * (A a b * z b)| :=
          Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : Fin N, ∑ b : Fin N,
            |A a b| * (((∑ c : Fin N, u c ^ 2) + (∑ c : Fin N, z c ^ 2)) / 2) := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          have heq : |u a * (A a b * z b)| = |A a b| * |u a * z b| := by
            rw [abs_mul, abs_mul, abs_mul]
            ring
          rw [heq]
          exact mul_le_mul_of_nonneg_left (hmul a b) (abs_nonneg _)
  have hfactor : (∑ a : Fin N, ∑ b : Fin N,
      |A a b| * (((∑ c : Fin N, u c ^ 2) + (∑ c : Fin N, z c ^ 2)) / 2)) =
      (∑ a : Fin N, ∑ b : Fin N, |A a b|) *
        ((∑ a : Fin N, u a ^ 2) + (∑ b : Fin N, z b ^ 2)) / 2 := by
    simp only [← Finset.sum_mul]
    ring
  linarith

private lemma abs_quadForm_le {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (u : Fin N → ℝ) :
    |dotProduct u (A *ᵥ u)| ≤
      (∑ a : Fin N, ∑ b : Fin N, |A a b|) * (∑ a : Fin N, u a ^ 2) := by
  have h := abs_dotProduct_mulVec_le A u u
  linarith

private lemma posDef_of_isSymm_of_dotProduct_mulVec_pos {ι : Type*} [Fintype ι]
    {H : Matrix ι ι ℝ} (hsymm : H.IsSymm)
    (hpos : ∀ v : ι → ℝ, v ≠ 0 → 0 < dotProduct v (H *ᵥ v)) :
    H.PosDef := by
  refine ⟨hsymm, fun x hx => ?_⟩
  let v : ι → ℝ := fun i => x i
  have hv : v ≠ 0 := by
    intro h0
    apply hx
    ext i
    exact congrFun h0 i
  have heq : (x.sum fun i xi => x.sum fun j xj => star xi * H i j * xj) =
      dotProduct v (H *ᵥ v) := by
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
    simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum, v]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [heq]
  exact hpos v hv

/-- Positive definiteness of the full Hessian matrix `H` under strict block diagonal dominance:
each diagonal block `H_{kk}` is bounded below by `c k • I_N` where `c k` strictly exceeds the
sum of entrywise `ℓ¹` norms of the off-diagonal blocks `H_{kl}` (`l ≠ k`). -/
theorem cramerHessMatrix_posDef_of_diagDom {N L M : ℕ} (K d_min : ℝ)
    (w_ref : Fin M → ℝ) (x_ref : Fin M → EuclideanSpace ℝ (Fin N))
    (w : Fin L → ℝ) (x : Fin L → EuclideanSpace ℝ (Fin N))
    (c : Fin L → ℝ)
    (hdiag : ∀ k : Fin L, ∀ u : Fin N → ℝ,
      c k * (∑ a : Fin N, u a ^ 2) ≤
        dotProduct u (cramerHessDiagBlock K d_min w_ref x_ref w x k *ᵥ u))
    (hdom : ∀ k : Fin L,
      (∑ l ∈ Finset.univ.erase k, ∑ a : Fin N, ∑ b : Fin N,
        |cramerHessOffDiagBlock K d_min w x k l a b|) < c k) :
    (cramerHessMatrix K d_min w_ref x_ref w x).PosDef := by
  refine posDef_of_isSymm_of_dotProduct_mulVec_pos
    (cramerHessMatrix_isSymm K d_min w_ref x_ref w x) fun v hv => ?_
  let vk : Fin L → Fin N → ℝ := fun k a => v (k, a)
  let sk : Fin L → ℝ := fun k => ∑ a : Fin N, vk k a ^ 2
  let B : Fin L → Fin L → ℝ := fun k l =>
    ∑ a : Fin N, ∑ b : Fin N, |cramerHessOffDiagBlock K d_min w x k l a b|
  have hB_symm : ∀ k l : Fin L, B k l = B l k := by
    intro k l
    simp only [B]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    have ht := congrFun (congrFun (cramerHessOffDiagBlock_transpose K d_min w x k l) b) a
    simp only [Matrix.transpose_apply] at ht
    rw [ht]
  have hquad : dotProduct v (cramerHessMatrix K d_min w_ref x_ref w x *ᵥ v) =
      (∑ k : Fin L, dotProduct (vk k) (cramerHessDiagBlock K d_min w_ref x_ref w x k *ᵥ vk k)) +
        ∑ k : Fin L, ∑ l ∈ Finset.univ.erase k,
          dotProduct (vk k) (cramerHessOffDiagBlock K d_min w x k l *ᵥ vk l) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, cramerHessMatrix_apply,
      Finset.mul_sum, vk]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    simp only [cramerHessBlock_self]
    congr 1
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [cramerHessBlock_of_ne K d_min w_ref x_ref w x (Ne.symm (Finset.ne_of_mem_erase hl))]
  have hoff_bound : -(∑ k : Fin L, (∑ l ∈ Finset.univ.erase k, B k l) * sk k) ≤
      ∑ k : Fin L, ∑ l ∈ Finset.univ.erase k,
        dotProduct (vk k) (cramerHessOffDiagBlock K d_min w x k l *ᵥ vk l) := by
    have habs_le : (∑ k : Fin L, ∑ l ∈ Finset.univ.erase k,
        |dotProduct (vk k) (cramerHessOffDiagBlock K d_min w x k l *ᵥ vk l)|) ≤
        ∑ k : Fin L, (∑ l ∈ Finset.univ.erase k, B k l) * sk k := by
      calc (∑ k : Fin L, ∑ l ∈ Finset.univ.erase k,
              |dotProduct (vk k) (cramerHessOffDiagBlock K d_min w x k l *ᵥ vk l)|)
          ≤ ∑ k : Fin L, ∑ l ∈ Finset.univ.erase k, B k l * (sk k + sk l) / 2 :=
            Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ =>
              abs_dotProduct_mulVec_le _ (vk k) (vk l)
        _ = (∑ k : Fin L, ∑ l ∈ Finset.univ.erase k, B k l * sk k / 2) +
              ∑ k : Fin L, ∑ l ∈ Finset.univ.erase k, B k l * sk l / 2 := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun l _ => by ring
        _ = ∑ k : Fin L, (∑ l ∈ Finset.univ.erase k, B k l) * sk k := by
            have hswap : (∑ k : Fin L, ∑ l ∈ Finset.univ.erase k, B k l * sk l / 2) =
                ∑ k : Fin L, ∑ l ∈ Finset.univ.erase k, B k l * sk k / 2 := by
              have hfilter : ∀ f : Fin L → Fin L → ℝ,
                  (∑ k : Fin L, ∑ l ∈ Finset.univ.erase k, f k l) =
                    ∑ k : Fin L, ∑ l : Fin L, if l = k then 0 else f k l := by
                intro f
                refine Finset.sum_congr rfl fun k _ => ?_
                have hite : (∑ l : Fin L, if l = k then (0 : ℝ) else f k l) =
                    ∑ l ∈ Finset.univ.filter (fun l : Fin L => ¬ l = k), f k l := by
                  rw [Finset.sum_ite]
                  simp
                have hset : Finset.univ.filter (fun l : Fin L => ¬ l = k) =
                    Finset.univ.erase k := by
                  ext l
                  simp
                rw [hite, hset]
              rw [hfilter, hfilter, Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
              by_cases hlk : l = k
              · subst hlk; simp
              · simp [hlk, Ne.symm hlk, hB_symm k l]
            rw [hswap, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← Finset.sum_add_distrib, Finset.sum_mul]
            refine Finset.sum_congr rfl fun l _ => by ring
    have htri : -(∑ k : Fin L, ∑ l ∈ Finset.univ.erase k,
        |dotProduct (vk k) (cramerHessOffDiagBlock K d_min w x k l *ᵥ vk l)|) ≤
        ∑ k : Fin L, ∑ l ∈ Finset.univ.erase k,
          dotProduct (vk k) (cramerHessOffDiagBlock K d_min w x k l *ᵥ vk l) := by
      have h1 : |∑ k : Fin L, ∑ l ∈ Finset.univ.erase k,
          dotProduct (vk k) (cramerHessOffDiagBlock K d_min w x k l *ᵥ vk l)| ≤
          ∑ k : Fin L, ∑ l ∈ Finset.univ.erase k,
            |dotProduct (vk k) (cramerHessOffDiagBlock K d_min w x k l *ᵥ vk l)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun k _ => Finset.abs_sum_le_sum_abs _ _)
      exact neg_le_of_abs_le h1
    linarith
  have hdiag_sum : (∑ k : Fin L, c k * sk k) ≤
      ∑ k : Fin L, dotProduct (vk k) (cramerHessDiagBlock K d_min w_ref x_ref w x k *ᵥ vk k) :=
    Finset.sum_le_sum fun k _ => hdiag k (vk k)
  have hsk_nonneg : ∀ k : Fin L, 0 ≤ sk k := fun k => Finset.sum_nonneg fun a _ => sq_nonneg _
  have hexists_pos : ∃ k : Fin L, 0 < sk k := by
    by_contra hall
    push Not at hall
    apply hv
    ext ⟨k, a⟩
    have hsk0 : sk k = 0 := le_antisymm (hall k) (hsk_nonneg k)
    have ha0 : vk k a ^ 2 = 0 :=
      le_antisymm ((Finset.single_le_sum (fun b _ => sq_nonneg (vk k b)) (Finset.mem_univ a)).trans
        hsk0.le) (sq_nonneg _)
    exact sq_eq_zero_iff.mp ha0
  obtain ⟨k₀, hk₀⟩ := hexists_pos
  have hstrict : 0 < ∑ k : Fin L, (c k - ∑ l ∈ Finset.univ.erase k, B k l) * sk k := by
    refine Finset.sum_pos' (fun k _ => ?_) ⟨k₀, Finset.mem_univ k₀, ?_⟩
    · exact mul_nonneg (sub_nonneg.mpr (le_of_lt (hdom k))) (hsk_nonneg k)
    · exact mul_pos (sub_pos.mpr (hdom k₀)) hk₀
  have hrewrite : (∑ k : Fin L, (c k - ∑ l ∈ Finset.univ.erase k, B k l) * sk k) =
      (∑ k : Fin L, c k * sk k) -
        ∑ k : Fin L, (∑ l ∈ Finset.univ.erase k, B k l) * sk k := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  linarith

/-- Positive definiteness of the Hessian matrix `H` for a single approximating particle (`L = 1`)
whenever `w 0 > 0` and the mean-penalty constant `K` is sufficiently large. -/
theorem cramerHessMatrix_posDef_of_one_particle_large_K {N M : ℕ} {K d_min : ℝ}
    (w_ref : Fin M → ℝ) (x_ref : Fin M → EuclideanSpace ℝ (Fin N))
    (w : Fin 1 → ℝ) (x : Fin 1 → EuclideanSpace ℝ (Fin N))
    (hw : 0 < w 0)
    (hK : (2 * ∑ j : Fin M, |w_ref j| * ∑ a : Fin N, ∑ b : Fin N,
      |cramerKernelHess d_min (x 0 - x_ref j) a b|) / w 0 < K) :
    (cramerHessMatrix K d_min w_ref x_ref w x).PosDef := by
  let Mbound : ℝ := ∑ j : Fin M, |w_ref j| * ∑ a : Fin N, ∑ b : Fin N,
    |cramerKernelHess d_min (x 0 - x_ref j) a b|
  let c₀ : ℝ := 2 * K * w 0 ^ 2 - 4 * w 0 * Mbound
  have hc₀_pos : 0 < c₀ := by
    have h1 : 2 * Mbound < K * w 0 := (div_lt_iff₀ hw).mp hK
    dsimp [c₀]
    nlinarith [sq_pos_of_pos hw]
  refine cramerHessMatrix_posDef_of_diagDom K d_min w_ref x_ref w x (fun _ => c₀) ?_ ?_
  · intro k u
    obtain rfl : k = 0 := Subsingleton.elim k 0
    have hquad : dotProduct u (cramerHessDiagBlock K d_min w_ref x_ref w x 0 *ᵥ u) =
        (2 * K * w 0 ^ 2) * (∑ a : Fin N, u a ^ 2) -
          4 * w 0 * ∑ j : Fin M, w_ref j *
            dotProduct u (cramerKernelHess d_min (x 0 - x_ref j) *ᵥ u) := by
      simp only [cramerHessDiagBlock_def, Finset.univ_unique, Fin.default_eq_zero,
        Finset.erase_singleton, Finset.sum_empty, zero_sub, smul_neg, dotProduct, Matrix.mulVec,
        Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.one_apply,
        smul_eq_mul, Finset.mul_sum]
      have hsplit_a : ∀ a : Fin N,
          (∑ b : Fin N, u a * (((2 * K * w 0 ^ 2 * if a = b then (1 : ℝ) else 0) +
            -∑ j : Fin M, 4 * w 0 * (w_ref j * cramerKernelHess d_min (x 0 - x_ref j) a b)) *
              u b)) =
          2 * K * w 0 ^ 2 * u a ^ 2 -
            4 * w 0 * ∑ j : Fin M, w_ref j *
              ∑ b : Fin N, u a * (cramerKernelHess d_min (x 0 - x_ref j) a b * u b) := by
        intro a
        simp only [add_mul, mul_add, Finset.sum_add_distrib]
        have hid : (∑ b : Fin N,
            u a * ((2 * K * w 0 ^ 2 * if a = b then (1 : ℝ) else 0) * u b)) =
            2 * K * w 0 ^ 2 * u a ^ 2 := by
          rw [Finset.sum_eq_single a]
          · simp; ring
          · intro b _ hba; simp [Ne.symm hba]
          · intro ha; exact (ha (Finset.mem_univ a)).elim
        have href : (∑ b : Fin N, u a * ((-∑ j : Fin M,
              4 * w 0 * (w_ref j * cramerKernelHess d_min (x 0 - x_ref j) a b)) * u b)) =
            -(4 * w 0 * ∑ j : Fin M, w_ref j *
              ∑ b : Fin N, u a * (cramerKernelHess d_min (x 0 - x_ref j) a b * u b)) := by
          simp only [neg_mul, mul_neg, Finset.sum_neg_distrib, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => by ring
        rw [hid, href]
        ring
      rw [Finset.sum_congr rfl fun a _ => hsplit_a a, Finset.sum_sub_distrib, ← Finset.mul_sum]
      congr 1
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp only [Finset.mul_sum]
    have hbound : ∑ j : Fin M, w_ref j *
        dotProduct u (cramerKernelHess d_min (x 0 - x_ref j) *ᵥ u) ≤
        Mbound * (∑ a : Fin N, u a ^ 2) := by
      calc ∑ j : Fin M, w_ref j * dotProduct u (cramerKernelHess d_min (x 0 - x_ref j) *ᵥ u)
          ≤ ∑ j : Fin M,
              |w_ref j * dotProduct u (cramerKernelHess d_min (x 0 - x_ref j) *ᵥ u)| :=
            Finset.sum_le_sum fun j _ => le_abs_self _
        _ ≤ ∑ j : Fin M, |w_ref j| *
              ((∑ a : Fin N, ∑ b : Fin N, |cramerKernelHess d_min (x 0 - x_ref j) a b|) *
                (∑ a : Fin N, u a ^ 2)) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (abs_quadForm_le _ u) (abs_nonneg _)
        _ = Mbound * (∑ a : Fin N, u a ^ 2) := by
            simp only [Mbound, Finset.sum_mul, mul_assoc]
    rw [hquad]
    dsimp [c₀]
    nlinarith [hw]
  · intro k
    obtain rfl : k = 0 := Subsingleton.elim k 0
    simpa using hc₀_pos

/-- Counterexample showing that `cramerHessMatrix` is not unconditionally positive definite for
small `K`: for `N = L = M = 1` with unit-weight Dirac mixtures at `0`, `d_min = 2`, and `K = 1`,
the single entry of `H` is `2 - 4 log 4 < 0`. -/
theorem not_cramerHessMatrix_posDef_counterexample :
    let dm : DiracMixture 1 1 :=
      { weights := fun _ => 1
        locations := fun _ => 0
        weights_pos := fun _ => zero_lt_one
        weights_sum := by simp }
    ¬ (cramerHessMatrix (1 : ℝ) (2 : ℝ) dm.weights dm.locations
        dm.weights dm.locations).PosDef := by
  intro dm hpos
  have hdiag := hpos.diag_pos (i := (0, 0))
  have hentry :
      cramerHessMatrix (1 : ℝ) (2 : ℝ) dm.weights dm.locations dm.weights dm.locations
        (0, 0) (0, 0) = 2 - 4 * Real.log 4 := by
    simp only [cramerHessMatrix_apply, cramerHessBlock_self, cramerHessDiagBlock_def,
      Finset.univ_unique, Fin.default_eq_zero, Finset.erase_singleton, Finset.sum_empty,
      sub_self, cramerKernelHess_zero, zero_sub, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, dm]
    norm_num
    ring
  have hexp_half : Real.exp (1 / 2) < 2 := by
    have h1 : (1 / 2 : ℝ) < Real.exp (-1 / 2) := by
      linarith [Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)]
    have h2 : Real.exp (-1 / 2) = (Real.exp (1 / 2))⁻¹ := by
      rw [← Real.exp_neg]
      ring_nf
    rw [h2] at h1
    have hpos_half : 0 < Real.exp (1 / 2) := Real.exp_pos _
    have hmul : (1 / 2 : ℝ) * Real.exp (1 / 2) < 1 := by
      simpa [inv_mul_cancel₀ (ne_of_gt hpos_half)] using mul_lt_mul_of_pos_right h1 hpos_half
    linarith
  have hlog : 1 < Real.log 4 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have h1 : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
      rw [← Real.exp_add]
      norm_num
    rw [h1]
    nlinarith [Real.exp_pos (1 / 2)]
  linarith

end

end Papers.arxiv_2509_00182
