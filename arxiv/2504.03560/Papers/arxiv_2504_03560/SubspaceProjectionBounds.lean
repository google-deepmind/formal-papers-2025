module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liviu Aolaritei, Bart P. G. Van Parys,
   Henry Lam, Michael I. Jordan, "Stochastic Optimization with Optimal Importance Sampling",
   arXiv:2504.03560, https://arxiv.org/abs/2504.03560. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.Analysis.InnerProductSpace.MoorePenrose
public import PaperLib.Probability.StochasticApproximation.StepSize
public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Matrix.PosDef
import PaperLib.Analysis.SpecificLimits.StolzCesaro
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Subspace Projection Bounds and Polyak–Juditsky Weights (`arXiv:2504.03560`)

This module defines the generic subspace asymptotic normality assumptions
(`AssumptionGenericCLTI` and `AssumptionGenericCLTII`), constructs the coercive subspace
restriction isomorphism and its Moore–Penrose covariance identity, and establishes uniform and
Cesàro bounds for Polyak–Juditsky averaging weights (`pjPhi`, `pj_unroll_sum`,
`pj_weights_bound_and_cesaro`) for *Stochastic Optimization with Optimal Importance Sampling*
(`arXiv:2504.03560v3`), under standard Lean axioms.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace Matrix

namespace Papers.arxiv_2504_03560

/-! ### Subspace CLT Assumptions and Operator Bounds -/

/-- **Generic Asymptotic Normality I**: `H` is coercive on `𝒯`, `ξ` is an $L^2$ martingale
difference sequence with uniformly bounded predictable second moments, `S` is positive
semidefinite, and `(√n)⁻¹ • ∑_{k < n} ξ k` converges in distribution to
`multivariateGaussian 0 S`. -/
def AssumptionGenericCLTI {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (𝒯 : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (H S : Matrix (Fin d) (Fin d) ℝ)
    (ℱ : Filtration ℕ mΩ) (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∃ c > 0, ∀ w ∈ 𝒯, c * ‖w‖ ^ 2 ≤ ⟪w, H.toEuclideanLin w⟫) ∧
  MeasureTheory.IsMartingaleDifference ξ ℱ P ∧ (∀ n, MemLp (ξ n) 2 P) ∧
  (∃ C : ℝ, ∀ n, P[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[P] fun _ ↦ C) ∧ S.PosSemidef ∧
  TendstoInDistribution (fun (n : ℕ) ω ↦ (√(n : ℝ))⁻¹ • ∑ k ∈ Finset.range n, ξ k ω)
    atTop id (fun _ ↦ P) (ProbabilityTheory.multivariateGaussian 0 S)

/-- Definitional unfolding of `AssumptionGenericCLTI`. -/
theorem assumptionGenericCLTI_def {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (𝒯 : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (H S : Matrix (Fin d) (Fin d) ℝ)
    (ℱ : Filtration ℕ mΩ) (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) :
    AssumptionGenericCLTI 𝒯 H S ℱ P ξ =
      ((∃ c > 0, ∀ w ∈ 𝒯, c * ‖w‖ ^ 2 ≤ ⟪w, H.toEuclideanLin w⟫) ∧
        MeasureTheory.IsMartingaleDifference ξ ℱ P ∧ (∀ n, MemLp (ξ n) 2 P) ∧
        (∃ C : ℝ, ∀ n, P[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[P] fun _ ↦ C) ∧ S.PosSemidef ∧
        TendstoInDistribution (fun (n : ℕ) ω ↦ (√(n : ℝ))⁻¹ • ∑ k ∈ Finset.range n, ξ k ω)
          atTop id (fun _ ↦ P) (ProbabilityTheory.multivariateGaussian 0 S)) := by rfl

/-- Equivalence characterization of `AssumptionGenericCLTI`. -/
@[local simp] theorem assumptionGenericCLTI_iff {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒯 : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {H S : Matrix (Fin d) (Fin d) ℝ}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} :
    AssumptionGenericCLTI 𝒯 H S ℱ P ξ ↔
      (∃ c > 0, ∀ w ∈ 𝒯, c * ‖w‖ ^ 2 ≤ ⟪w, H.toEuclideanLin w⟫) ∧
      MeasureTheory.IsMartingaleDifference ξ ℱ P ∧ (∀ n, MemLp (ξ n) 2 P) ∧
      (∃ C : ℝ, ∀ n, P[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[P] fun _ ↦ C) ∧ S.PosSemidef ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦ (√(n : ℝ))⁻¹ • ∑ k ∈ Finset.range n, ξ k ω)
        atTop id (fun _ ↦ P) (ProbabilityTheory.multivariateGaussian 0 S) := by rfl

/-- **Generic Asymptotic Normality II**: `(√n)⁻¹ ∑ ‖P ζ_k‖ → 0` a.s., `ε_n` vanishes after an a.s.
finite random index `N`, and `Δ_n → 0` with `(√n)⁻¹ ∑_{k < n} ‖Δ_k‖^2 → 0` almost surely. -/
def AssumptionGenericCLTII {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (𝒯 : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (P : Measure Ω)
    (ζ ε Δ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ᵐ ω ∂P, Tendsto
    (fun n : ℕ ↦ (√(n : ℝ))⁻¹ * ∑ k ∈ Finset.range n, ‖𝒯.starProjection (ζ k ω)‖) atTop (𝓝 0)) ∧
  (∀ᵐ ω ∂P, ∃ N : ℕ, ∀ n ≥ N, ε n ω = 0) ∧
  (∀ᵐ ω ∂P, Tendsto (fun n ↦ Δ n ω) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ (√(n : ℝ))⁻¹ * ∑ k ∈ Finset.range n, ‖Δ k ω‖ ^ 2) atTop (𝓝 0))

/-- Definitional unfolding of `AssumptionGenericCLTII`. -/
theorem assumptionGenericCLTII_def {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (𝒯 : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (P : Measure Ω)
    (ζ ε Δ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) :
    AssumptionGenericCLTII 𝒯 P ζ ε Δ =
      ((∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (√(n : ℝ))⁻¹ *
          ∑ k ∈ Finset.range n, ‖𝒯.starProjection (ζ k ω)‖) atTop (𝓝 0)) ∧
        (∀ᵐ ω ∂P, ∃ N : ℕ, ∀ n ≥ N, ε n ω = 0) ∧
        (∀ᵐ ω ∂P, Tendsto (fun n ↦ Δ n ω) atTop (𝓝 0) ∧
          Tendsto (fun n : ℕ ↦ (√(n : ℝ))⁻¹ * ∑ k ∈ Finset.range n, ‖Δ k ω‖ ^ 2)
            atTop (𝓝 0))) := by rfl

/-- Equivalence characterization of `AssumptionGenericCLTII`. -/
@[local simp] theorem assumptionGenericCLTII_iff {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒯 : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {P : Measure Ω}
    {ζ ε Δ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} :
    AssumptionGenericCLTII 𝒯 P ζ ε Δ ↔
      (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (√(n : ℝ))⁻¹ *
        ∑ k ∈ Finset.range n, ‖𝒯.starProjection (ζ k ω)‖) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂P, ∃ N : ℕ, ∀ n ≥ N, ε n ω = 0) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ Δ n ω) atTop (𝓝 0) ∧
        Tendsto (fun n : ℕ ↦ (√(n : ℝ))⁻¹ * ∑ k ∈ Finset.range n, ‖Δ k ω‖ ^ 2)
          atTop (𝓝 0)) := by rfl

/-- Linear isomorphism `𝒯 ≃ₗ[ℝ] 𝒯` induced by projecting `H` onto `𝒯` when `H` is coercive on
`𝒯`. -/
noncomputable def subspaceRestrictEquiv {d : ℕ}
    {𝒯 : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {H : Matrix (Fin d) (Fin d) ℝ} {c : ℝ}
    (hc : 0 < c) (hcoerc : ∀ w ∈ 𝒯, c * ‖w‖ ^ 2 ≤ ⟪w, H.toEuclideanLin w⟫) : 𝒯 ≃ₗ[ℝ] 𝒯 := by
  let A : 𝒯 →ₗ[ℝ] 𝒯 := 𝒯.orthogonalProjectionOnto.toLinearMap ∘ₗ H.toEuclideanLin ∘ₗ 𝒯.subtype
  have hA_inj : Function.Injective A := fun u v huv ↦ by
    have h_in : ⟪(u - v : 𝒯), A (u - v)⟫ = ⟪((u - v : 𝒯) : EuclideanSpace ℝ (Fin d)),
        H.toEuclideanLin ((u - v : 𝒯) : EuclideanSpace ℝ (Fin d))⟫ := by
      change ⟪((u - v : 𝒯) : EuclideanSpace ℝ (Fin d)),
        𝒯.starProjection (H.toEuclideanLin ((u - v : 𝒯) : EuclideanSpace ℝ (Fin d)))⟫ = _
      rw [← Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr (u - v).2]
    have hle := hcoerc _ (u - v).2
    rw [← h_in, map_sub, huv, sub_self, inner_zero_right, Submodule.norm_coe] at hle
    exact sub_eq_zero.mp (norm_eq_zero.mp (by
      by_contra hne; nlinarith [sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne))]))
  exact LinearEquiv.ofBijective A ⟨hA_inj, LinearMap.injective_iff_surjective.mp hA_inj⟩

/-- Definitional function characterization of `subspaceRestrictEquiv`. -/
theorem subspaceRestrictEquiv_def {d : ℕ}
    {𝒯 : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {H : Matrix (Fin d) (Fin d) ℝ} {c : ℝ}
    (hc : 0 < c) (hcoerc : ∀ w ∈ 𝒯, c * ‖w‖ ^ 2 ≤ ⟪w, H.toEuclideanLin w⟫) :
    (subspaceRestrictEquiv hc hcoerc : 𝒯 → 𝒯) =
      fun w : 𝒯 ↦ 𝒯.orthogonalProjectionOnto (H.toEuclideanLin w) := by
  rfl

/-- Pointwise evaluation of `subspaceRestrictEquiv`. -/
@[local simp] theorem subspaceRestrictEquiv_apply {d : ℕ}
    {𝒯 : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {H : Matrix (Fin d) (Fin d) ℝ} {c : ℝ}
    (hc : 0 < c) (hcoerc : ∀ w ∈ 𝒯, c * ‖w‖ ^ 2 ≤ ⟪w, H.toEuclideanLin w⟫) (w : 𝒯) :
    subspaceRestrictEquiv hc hcoerc w = 𝒯.orthogonalProjectionOnto (H.toEuclideanLin w) := by
  rfl

/-- Moore–Penrose pseudoinverse formula `(P H P)† = ι ∘ A⁻¹ ∘ P` for a coercive restriction `A` on
the subspace `𝒯`. -/
theorem moorePenroseInverse_subspace_eq {d : ℕ}
    {𝒯 : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {H : Matrix (Fin d) (Fin d) ℝ} {c : ℝ}
    (hc : 0 < c) (hcoerc : ∀ w ∈ 𝒯, c * ‖w‖ ^ 2 ≤ ⟪w, H.toEuclideanLin w⟫) :
    (𝒯.starProjection.toLinearMap ∘ₗ H.toEuclideanLin ∘ₗ
        𝒯.starProjection.toLinearMap).moorePenroseInverse =
      𝒯.subtype ∘ₗ (subspaceRestrictEquiv hc hcoerc).symm.toLinearMap ∘ₗ
        𝒯.orthogonalProjectionOnto.toLinearMap := by
  let P_𝒯 := 𝒯.starProjection.toLinearMap; let eA := subspaceRestrictEquiv hc hcoerc
  let Q := P_𝒯 ∘ₗ H.toEuclideanLin ∘ₗ P_𝒯
  let B := 𝒯.subtype ∘ₗ eA.symm.toLinearMap ∘ₗ 𝒯.orthogonalProjectionOnto.toLinearMap
  have hQ_eq : Q = 𝒯.subtype ∘ₗ eA.toLinearMap ∘ₗ 𝒯.orthogonalProjectionOnto.toLinearMap :=
    LinearMap.ext fun _ ↦ rfl
  have hpr_self (w : 𝒯) : 𝒯.orthogonalProjectionOnto (w : EuclideanSpace ℝ (Fin d)) = w :=
    Subtype.ext (Submodule.starProjection_eq_self_iff.mpr w.2)
  have hQB : Q ∘ₗ B = P_𝒯 := LinearMap.ext fun x ↦ by
    rw [hQ_eq]; change ((eA (𝒯.orthogonalProjectionOnto (eA.symm (𝒯.orthogonalProjectionOnto x) :
      EuclideanSpace ℝ (Fin d))) : 𝒯) : EuclideanSpace ℝ (Fin d)) =
      (𝒯.orthogonalProjectionOnto x : EuclideanSpace ℝ (Fin d))
    rw [hpr_self, eA.apply_symm_apply]
  have hBQ : B ∘ₗ Q = P_𝒯 := LinearMap.ext fun x ↦ by
    rw [hQ_eq]; change ((eA.symm (𝒯.orthogonalProjectionOnto (eA (𝒯.orthogonalProjectionOnto x) :
      EuclideanSpace ℝ (Fin d))) : 𝒯) : EuclideanSpace ℝ (Fin d)) =
      (𝒯.orthogonalProjectionOnto x : EuclideanSpace ℝ (Fin d))
    rw [hpr_self, eA.symm_apply_apply]
  have hPsym : P_𝒯.IsSymmetric := fun x y ↦ Submodule.inner_starProjection_left_eq_right 𝒯 x y
  symm; rw [← LinearMap.isMoorePenroseInverse_iff_eq_moorePenroseInverse]
  refine ⟨?_, ?_, hQB ▸ hPsym, hBQ ▸ hPsym⟩
  · rw [← LinearMap.comp_assoc, hQB]; exact LinearMap.ext fun _ ↦
      Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem 𝒯 _)
  · rw [← LinearMap.comp_assoc, hBQ]; exact LinearMap.ext fun x ↦
      Submodule.starProjection_eq_self_iff.mpr (eA.symm (𝒯.orthogonalProjectionOnto x)).2

/-- **Moore–Penrose subspace covariance absorption**: for any subspace `𝒯` of
`EuclideanSpace ℝ (Fin d)` and matrices `H S : Matrix (Fin d) (Fin d) ℝ`,
`(P H P)† P S P ((P H P)†)ᵀ = (P H P)† S ((P H P)†)ᵀ`. -/
theorem moorePenrose_proj_cov_eq {d : ℕ} (𝒯 : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (H S : Matrix (Fin d) (Fin d) ℝ) :
    let P_𝒯 := 𝒯.starProjection.toLinearMap
    let P_mat := Matrix.toEuclideanLin.symm P_𝒯
    let Q_pinv := Matrix.toEuclideanLin.symm (P_𝒯 ∘ₗ H.toEuclideanLin ∘ₗ P_𝒯).moorePenroseInverse
    Q_pinv * P_mat * S * P_mat * Q_pinv.transpose = Q_pinv * S * Q_pinv.transpose := by
  intro P_𝒯 P_mat Q_pinv; let Q := P_𝒯 ∘ₗ H.toEuclideanLin ∘ₗ P_𝒯
  have hPQ : P_𝒯 ∘ₗ Q = Q := LinearMap.ext fun _ ↦
    Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem 𝒯 _)
  have hmp := Q.isMoorePenroseInverse_moorePenroseInverse
  have hP_sym : P_𝒯.IsSymmetric := fun x y ↦ Submodule.inner_starProjection_left_eq_right 𝒯 x y
  have h2 : (Q ∘ₗ Q.moorePenroseInverse) ∘ₗ P_𝒯 = Q ∘ₗ Q.moorePenroseInverse := by
    rw [← hmp.isSymmetric_comp.adjoint_eq, ← hP_sym.adjoint_eq, ← LinearMap.adjoint_comp,
      ← LinearMap.comp_assoc, hPQ, hmp.isSymmetric_comp.adjoint_eq]
  have hQP_mat : Q_pinv * P_mat = Q_pinv := Matrix.toEuclideanLin.injective <| by
    rw [Matrix.toLpLin_mul_same 2, Matrix.toEuclideanLin.apply_symm_apply,
      Matrix.toEuclideanLin.apply_symm_apply]
    nth_rw 1 [← hmp.comp_comp_self']; simp only [LinearMap.comp_assoc, h2]
    exact hmp.comp_comp_self'
  have hP_tr : P_mat.transpose = P_mat := by
    simpa [Matrix.IsHermitian] using Matrix.isSymmetric_toEuclideanLin_iff.mp
      (by simpa [P_mat] using hP_sym : P_mat.toEuclideanLin.IsSymmetric)
  rw [hQP_mat, Matrix.mul_assoc (Q_pinv * S) P_mat,
    show P_mat * Q_pinv.transpose = Q_pinv.transpose by
      rw [← hP_tr, ← Matrix.transpose_mul, hQP_mat]]

/-- Polyak–Juditsky backward state-transition operator `Φ(m, k) = ∏_{r=m}^{k-1} (I - β_r A)`. -/
noncomputable def pjPhi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (β : ℕ → ℝ) (m : ℕ) : ℕ → (E →L[ℝ] E)
  | 0 => if m = 0 then ContinuousLinearMap.id ℝ E else 0
  | k + 1 => if m = k + 1 then ContinuousLinearMap.id ℝ E
      else (ContinuousLinearMap.id ℝ E - β k • A).comp (pjPhi A β m k)

/-- Unapplied definitional characterization of `pjPhi`. -/
theorem pjPhi_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (β : ℕ → ℝ) (m : ℕ) :
    pjPhi A β m = fun k ↦ Nat.rec
      (if m = 0 then ContinuousLinearMap.id ℝ E else 0)
      (fun k' prev ↦ if m = k' + 1 then ContinuousLinearMap.id ℝ E
        else (ContinuousLinearMap.id ℝ E - β k' • A).comp prev) k := by
  funext k; induction k with
  | zero => rfl
  | succ k ih =>
    change (if m = k + 1 then ContinuousLinearMap.id ℝ E
      else (ContinuousLinearMap.id ℝ E - β k • A).comp (pjPhi A β m k)) = _
    rw [ih]

/-- Base evaluation `pjPhi A β m 0`. -/
@[local simp] theorem pjPhi_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (β : ℕ → ℝ) (m : ℕ) :
    pjPhi A β m 0 = if m = 0 then ContinuousLinearMap.id ℝ E else 0 := by
  rfl

/-- Inductive step evaluation `pjPhi A β m (k + 1)`. -/
@[local simp] theorem pjPhi_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (β : ℕ → ℝ) (m k : ℕ) :
    pjPhi A β m (k + 1) = if m = k + 1 then ContinuousLinearMap.id ℝ E
      else (ContinuousLinearMap.id ℝ E - β k • A).comp (pjPhi A β m k) := by
  rfl

/-- Diagonal evaluation `pjPhi A β m m = id`. -/
theorem pjPhi_diag {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (β : ℕ → ℝ) (m : ℕ) : pjPhi A β m m = ContinuousLinearMap.id ℝ E := by
  cases m <;> simp

/-- Step recurrence `pjPhi A β m (k + 1) = (I - β k • A) ∘ pjPhi A β m k` for `m ≤ k`. -/
theorem pjPhi_succ_of_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (β : ℕ → ℝ) {m k : ℕ} (hmk : m ≤ k) :
    pjPhi A β m (k + 1) = (ContinuousLinearMap.id ℝ E - β k • A).comp (pjPhi A β m k) := by
  simp [show m ≠ k + 1 by omega]

/-- Unrolling identity for the partial sums of a linear stochastic approximation recursion. -/
theorem pj_unroll_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (β : ℕ → ℝ) (y r : ℕ → E)
    (hrec : ∀ k, y (k + 1) = y k - β k • A (y k) + r k) (n : ℕ) :
    ∑ k ∈ Finset.range n, y k = (∑ k ∈ Finset.range n, pjPhi A β 0 k) (y 0) +
      ∑ j ∈ Finset.range n, (∑ k ∈ Finset.Ico (j + 1) n, pjPhi A β (j + 1) k) (r j) := by
  have hunroll (k : ℕ) :
      y k = pjPhi A β 0 k (y 0) + ∑ j ∈ Finset.range k, pjPhi A β (j + 1) k (r j) := by
    induction k with
    | zero => simp [pjPhi_diag]
    | succ k ih =>
      rw [hrec k, show y k - β k • A (y k) = (ContinuousLinearMap.id ℝ E - β k • A) (y k) by simp,
        ih, map_add, map_sum, Finset.sum_range_succ, pjPhi_diag, ContinuousLinearMap.id_apply,
        ← ContinuousLinearMap.comp_apply, ← pjPhi_succ_of_le A β (Nat.zero_le k), add_assoc]
      congr 2; exact Finset.sum_congr rfl fun j hj ↦ by
        rw [← ContinuousLinearMap.comp_apply,
          ← pjPhi_succ_of_le A β (Nat.succ_le_of_lt (Finset.mem_range.mp hj))]
  have hswap (m : ℕ) : ∑ k ∈ Finset.range m, ∑ j ∈ Finset.range k, pjPhi A β (j + 1) k (r j) =
      ∑ j ∈ Finset.range m, ∑ k ∈ Finset.Ico (j + 1) m, pjPhi A β (j + 1) k (r j) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ m, Finset.Ico_self,
        Finset.sum_empty, add_zero, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j hj ↦
        (Finset.sum_Ico_succ_top (Nat.succ_le_of_lt (Finset.mem_range.mp hj)) _).symm
  rw [Finset.sum_congr rfl fun k _ ↦ hunroll k, Finset.sum_add_distrib, hswap n]
  simp only [FunLike.coe_sum, Finset.sum_apply]

private lemma pj_abel_identity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A A_inv : E →L[ℝ] E) (h_inv : A_inv.comp A = ContinuousLinearMap.id ℝ E)
    (β : ℕ → ℝ) (hβ_pos : ∀ k, 0 < β k) {j d : ℕ} (hjd : j + 1 ≤ d) :
    β j • (∑ k ∈ Finset.Ico (j + 1) (d + 1), pjPhi A β (j + 1) k) - A_inv =
      A_inv.comp ((β j / β (j + 1) - 1) • ContinuousLinearMap.id ℝ E -
        (β j / β d) • pjPhi A β (j + 1) (d + 1) + ∑ k ∈ Finset.Ico (j + 1) d,
          (β j * (β k / β (k + 1) - 1) * (β k)⁻¹) • pjPhi A β (j + 1) (k + 1)) := by
  let Φ := pjPhi A β (j + 1)
  let compL : (E →L[ℝ] E) →ₗ[ℝ] (E →L[ℝ] E) :=
    { toFun := A_inv.comp, map_add' := fun _ _ ↦ by ext w; simp,
      map_smul' := fun _ _ ↦ by ext w; simp }
  have hterm (k : ℕ) (hk : j + 1 ≤ k) : Φ k = compL ((β k)⁻¹ • (Φ k - Φ (k + 1))) := by
    have hs : Φ k - Φ (k + 1) = β k • A.comp (Φ k) := by
      dsimp only [Φ]; rw [pjPhi_succ_of_le A β hk]; ext w; simp [sub_eq_add_neg]
    rw [hs, smul_smul, inv_mul_cancel₀ (hβ_pos k).ne', one_smul]
    change Φ k = (A_inv.comp A).comp (Φ k); rw [h_inv]; rfl
  have hab : ∑ k ∈ Finset.Ico (j + 1) (d + 1), (β k)⁻¹ • (Φ k - Φ (k + 1)) =
      (β (j + 1))⁻¹ • ContinuousLinearMap.id ℝ E - (β d)⁻¹ • Φ (d + 1) +
      ∑ k ∈ Finset.Ico (j + 1) d, ((β (k + 1))⁻¹ - (β k)⁻¹) • Φ (k + 1) := by
    induction d, hjd using Nat.le_induction with
    | base => simp [Φ, smul_sub]
    | succ m hjm ih =>
      rw [Finset.sum_Ico_succ_top (Nat.le_succ_of_le hjm), ih, Finset.sum_Ico_succ_top hjm]
      simp only [smul_sub, sub_smul]; abel
  have hsum : ∑ k ∈ Finset.Ico (j + 1) (d + 1), Φ k =
      compL (∑ k ∈ Finset.Ico (j + 1) (d + 1), (β k)⁻¹ • (Φ k - Φ (k + 1))) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun k hk ↦ hterm k (Finset.mem_Ico.mp hk).1
  rw [hsum, hab, ← map_smul]; nth_rw 1 [show A_inv = compL (.id ℝ E) by ext w; simp [compL]]
  rw [← map_sub]; change compL _ = compL _; congr 1
  rw [smul_add, smul_sub, smul_smul, smul_smul, Finset.smul_sum, sub_smul, one_smul,
    Finset.sum_congr rfl fun x _ ↦ show β j • ((β (x + 1))⁻¹ - (β x)⁻¹) • Φ (x + 1) =
      (β j * (β x / β (x + 1) - 1) * (β x)⁻¹) • Φ (x + 1) by
        rw [smul_smul]; congr 1; field_simp [(hβ_pos x).ne', (hβ_pos (x + 1)).ne']]
  simp only [div_eq_mul_inv]; abel

/-- Uniform operator bound and Cesàro $L^2$ convergence for the Polyak–Juditsky error weights
`W j n = β j • ∑_{k ∈ [j + 1, n)} pjPhi A β (j + 1) k - A_inv`. -/
theorem pj_weights_bound_and_cesaro {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A A_inv : E →L[ℝ] E) (h_inv : A_inv.comp A = ContinuousLinearMap.id ℝ E)
    {c α γ : ℝ} (hc : 0 < c) (hcoerc : ∀ w : E, c * ‖w‖ ^ 2 ≤ ⟪w, A w⟫)
    (hα : 0 < α) (hγ₁ : 1 / 2 < γ) (hγ₂ : γ < 1) :
    let β := ProbabilityTheory.polyStepSize α 1 γ
    let W := fun j n ↦ β j • (∑ k ∈ Finset.Ico (j + 1) n, pjPhi A β (j + 1) k) - A_inv
    (∃ M ≥ 0, ∀ j n, j < n → ‖W j n‖ ≤ M) ∧
    (∀ m : ℕ, ∃ B ≥ 0, ∀ n : ℕ, ‖∑ k ∈ Finset.Ico m n, pjPhi A β m k‖ ≤ B) ∧
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, ‖W j n‖ ^ 2) atTop (𝓝 0) := by
  intro β W; have hβ_pos : ∀ k, 0 < β k := ProbabilityTheory.polyStepSize_pos hα zero_lt_one
  have hβ_zero : Tendsto β atTop (𝓝 0) :=
    ((ProbabilityTheory.isRobbinsMonroStepSize_polyStepSize_iff hα zero_lt_one).mpr
      ⟨hγ₁, hγ₂.le⟩).tendsto_zero
  let s (k : ℕ) := 1 / ((k : ℝ) + 1)
  have hs_pos (k : ℕ) : 0 < s k := by dsimp only [s]; positivity
  have hs_nhds : Tendsto s atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall hs_pos⟩
  have hratio_eq (k : ℕ) : β k / β (k + 1) = (1 + s k) ^ γ := by
    have h1 : 0 < (k : ℝ) + 1 := by positivity
    dsimp only [β, s]; rw [ProbabilityTheory.polyStepSize_apply,
      ProbabilityTheory.polyStepSize_apply, show ((k + 1 : ℕ) : ℝ) + 1 =
        ((k : ℝ) + 1) * (1 + 1 / ((k : ℝ) + 1)) by push_cast; field_simp [h1.ne'],
      Real.mul_rpow h1.le (by positivity)]
    field_simp [hα.ne', (Real.rpow_pos_of_pos h1 γ).ne',
      (Real.rpow_pos_of_pos (by positivity : 0 < 1 + 1 / ((k : ℝ) + 1)) γ).ne']
  have hr_one : Tendsto (fun k ↦ β k / β (k + 1)) atTop (𝓝 1) :=
    ((by simpa using (((continuousAt_const.add continuousAt_id).rpow continuousAt_const
        (Or.inl (by norm_num : (1 : ℝ) + 0 ≠ 0))).tendsto.mono_left nhdsWithin_le_nhds).comp hs_nhds
      : Tendsto ((fun t : ℝ ↦ (1 + t) ^ γ) ∘ s) atTop (𝓝 1))).congr fun k ↦ (hratio_eq k).symm
  have hsa_zero : Tendsto (fun k ↦ s k / β k) atTop (𝓝 0) :=
    (by simpa using ((tendsto_rpow_neg_atTop (sub_pos.mpr hγ₂)).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul α⁻¹ :
      Tendsto (fun k : ℕ ↦ α⁻¹ * ((k : ℝ) + 1) ^ (-(1 - γ))) atTop (𝓝 0)).congr fun k ↦ by
        have h1 : 0 < (k : ℝ) + 1 := by positivity
        rw [show -(1 - γ) = γ - 1 by ring, Real.rpow_sub h1, Real.rpow_one]
        dsimp only [s, β]; rw [ProbabilityTheory.polyStepSize_apply]
        field_simp [hα.ne', h1.ne', (Real.rpow_pos_of_pos h1 γ).ne']
  have hq_zero : Tendsto (fun k ↦ (β k / β (k + 1) - 1) / β k) atTop (𝓝 0) := by
    have hderiv : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ γ) γ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).rpow_const (p := γ) (Or.inl (by norm_num))
    have hslope : Tendsto (fun k ↦ ((1 + s k) ^ γ - 1) / s k) atTop (𝓝 γ) :=
      (hderiv.tendsto_slope_zero_right.comp hs_nhds).congr fun k ↦ by
        simp [smul_eq_mul, div_eq_inv_mul]
    exact (by simpa using hslope.mul hsa_zero :
      Tendsto (fun k ↦ ((1 + s k) ^ γ - 1) / s k * (s k / β k)) atTop (𝓝 0)).congr fun k ↦ by
        rw [hratio_eq k]; field_simp [(hs_pos k).ne', (hβ_pos k).ne']
  have hq_rec : ∀ᶠ k in atTop,
      (β k / β (k + 1)) * (1 - (c / 2) * β (k + 1)) ≤ 1 - (c / 4) * β (k + 1) := by
    have hqs : Tendsto (fun k ↦ (β k / β (k + 1) - 1) / β (k + 1)) atTop (𝓝 0) :=
      (by simpa using hq_zero.mul hr_one : Tendsto (fun k ↦
        (β k / β (k + 1) - 1) / β k * (β k / β (k + 1))) atTop (𝓝 0)).congr fun k ↦ by
          field_simp [(hβ_pos k).ne', (hβ_pos (k + 1)).ne']
    have hlim : Tendsto (fun k ↦
        (1 - (β k / β (k + 1)) * (1 - (c / 2) * β (k + 1))) / β (k + 1)) atTop (𝓝 (c / 2)) :=
      (by simpa using (hr_one.const_mul (c / 2)).sub hqs : Tendsto (fun k ↦
        c / 2 * (β k / β (k + 1)) - (β k / β (k + 1) - 1) / β (k + 1)) atTop (𝓝 (c / 2))).congr
        fun k ↦ by field_simp [(hβ_pos (k + 1)).ne']; ring
    filter_upwards [hlim.eventually (lt_mem_nhds (by linarith : c / 4 < c / 2))] with k hk
    have hm := mul_lt_mul_of_pos_right hk (hβ_pos (k + 1))
    rw [div_mul_cancel₀ _ (hβ_pos (k + 1)).ne'] at hm; linarith
  have hnβ_zero : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ) * β n)⁻¹) atTop (𝓝 0) :=
    (hsa_zero.congr fun n ↦ by dsimp only [s]; field_simp [(hβ_pos n).ne', (by positivity :
      (0 : ℝ) < (n : ℝ) + 1).ne'])
  have hev_step : ∀ᶠ k in atTop, ‖ContinuousLinearMap.id ℝ E - β k • A‖ ≤ 1 - (c / 2) * β k := by
    refine (hβ_zero.eventually (gt_mem_nhds (lt_min (by positivity : 0 < c / (2 * (‖A‖ ^ 2 + 1)))
      (by positivity : 0 < 2 / c)))).mono fun k hk ↦ ?_
    have hβ₁ := (le_div_iff₀ (by positivity : 0 < 2 * (‖A‖ ^ 2 + 1))).mp
      (hk.le.trans (min_le_left _ _))
    have hβ₂ := (le_div_iff₀ hc).mp (hk.le.trans (min_le_right _ _))
    refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun w ↦ le_of_sq_le_sq ?_
      (mul_nonneg (by linarith) (norm_nonneg w))
    have hAw : ‖A w‖ ^ 2 ≤ (‖A‖ ^ 2 + 1) * ‖w‖ ^ 2 := by
      nlinarith [A.le_opNorm w, norm_nonneg (A w), norm_nonneg w, sq_nonneg ‖w‖]
    have hnorm : ‖(ContinuousLinearMap.id ℝ E - β k • A) w‖ ^ 2 =
        ‖w‖ ^ 2 - 2 * β k * ⟪w, A w⟫ + β k ^ 2 * ‖A w‖ ^ 2 := by
      change ‖w - β k • A w‖ ^ 2 = _
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg (hβ_pos k).le,
        mul_pow]; ring
    have hβ_quad : β k ^ 2 * (‖A‖ ^ 2 + 1) ≤ (c / 2) * β k := by
      nlinarith [hβ₁, (hβ_pos k).le]
    have hAw_mul : β k ^ 2 * ‖A w‖ ^ 2 ≤ ((c / 2) * β k) * ‖w‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left hAw (sq_nonneg _)).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hβ_quad (sq_nonneg _))
    have hco_mul : (2 * β k) * (c * ‖w‖ ^ 2) ≤ (2 * β k) * ⟪w, A w⟫ :=
      mul_le_mul_of_nonneg_left (hcoerc w) (by linarith [(hβ_pos k).le])
    rw [hnorm, mul_pow]
    nlinarith [hAw_mul, hco_mul, sq_nonneg ((c / 2) * β k * ‖w‖)]
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hev_step.and (hq_rec.and
    ((hr_one.eventually (gt_mem_nhds one_lt_two)).mono fun _ h ↦ h.le)))
  have htel_q (m a b : ℕ) (hma : max m K ≤ a) (hab : a ≤ b) :
      (c / 8) * ∑ k ∈ Finset.Ico a b, ‖pjPhi A β m (k + 1)‖ ≤
        (β a)⁻¹ * ‖pjPhi A β m (a + 1)‖ - (β b)⁻¹ * ‖pjPhi A β m (b + 1)‖ := by
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ r har ih =>
      rw [Finset.sum_Ico_succ_top har, mul_add]
      have hrK : K ≤ r := (le_max_right m K).trans (hma.trans har)
      have hnorm : ‖pjPhi A β m (r + 2)‖ ≤ (1 - (c / 2) * β (r + 1)) * ‖pjPhi A β m (r + 1)‖ := by
        rw [pjPhi_succ_of_le A β (by omega)]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right (hK (r + 1) (by omega)).1 (norm_nonneg _))
      have hqr : (β (r + 1))⁻¹ * ‖pjPhi A β m (r + 2)‖ ≤
          (1 - (c / 4) * β (r + 1)) * ((β r)⁻¹ * ‖pjPhi A β m (r + 1)‖) := by
        have h1 := mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr (hβ_pos (r + 1)).le)
        rw [show (β (r + 1))⁻¹ * ((1 - (c / 2) * β (r + 1)) * ‖pjPhi A β m (r + 1)‖) =
          ((β r / β (r + 1)) * (1 - (c / 2) * β (r + 1))) * ((β r)⁻¹ * ‖pjPhi A β m (r + 1)‖) by
            field_simp [(hβ_pos r).ne', (hβ_pos (r + 1)).ne']] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right (hK r hrK).2.1
          (mul_nonneg (inv_nonneg.mpr (hβ_pos r).le) (norm_nonneg _)))
      have hrat := (div_le_iff₀ (hβ_pos (r + 1))).mp (hK r hrK).2.2
      have hinv : (1 / 2 : ℝ) ≤ β (r + 1) * (β r)⁻¹ := by
        rw [← div_eq_mul_inv, div_le_div_iff₀ zero_lt_two (hβ_pos r)]; linarith
      have h1 : (1 / 2 : ℝ) * ‖pjPhi A β m (r + 1)‖ ≤
          β (r + 1) * ((β r)⁻¹ * ‖pjPhi A β m (r + 1)‖) := by
        simpa [mul_assoc] using mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
      nlinarith
  have hsum_phi (m : ℕ) : ∃ B ≥ 0, ∀ n : ℕ, ‖∑ k ∈ Finset.Ico m n, pjPhi A β m k‖ ≤ B := by
    let N₀ := max m K
    have htn : 0 ≤ (8 / c) * ((β N₀)⁻¹ * ‖pjPhi A β m (N₀ + 1)‖) :=
      mul_nonneg (div_nonneg (by norm_num) hc.le)
        (mul_nonneg (inv_nonneg.mpr (hβ_pos N₀).le) (norm_nonneg _))
    refine ⟨(∑ k ∈ Finset.Ico m (N₀ + 1), ‖pjPhi A β m k‖) +
      (8 / c) * ((β N₀)⁻¹ * ‖pjPhi A β m (N₀ + 1)‖),
      add_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) htn,
      fun n ↦ (norm_sum_le _ _).trans ?_⟩
    by_cases hn : n ≤ N₀ + 1
    · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hn)
        fun _ _ _ ↦ norm_nonneg _).trans (le_add_of_nonneg_right htn)
    · rw [← Finset.sum_Ico_consecutive _ (by omega : m ≤ N₀ + 1) (by omega : N₀ + 1 ≤ n)]
      refine add_le_add le_rfl ?_
      have hsh : ∑ k ∈ Finset.Ico (N₀ + 1) n, ‖pjPhi A β m k‖ =
          ∑ k ∈ Finset.Ico N₀ (n - 1), ‖pjPhi A β m (k + 1)‖ := by
        simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using
          (Finset.sum_Ico_add' (fun k ↦ ‖pjPhi A β m k‖) N₀ (n - 1) 1).symm
      rw [hsh, show ∑ k ∈ Finset.Ico N₀ (n - 1), ‖pjPhi A β m (k + 1)‖ =
        (8 / c) * ((c / 8) * ∑ k ∈ Finset.Ico N₀ (n - 1), ‖pjPhi A β m (k + 1)‖) by
          field_simp [hc.ne']]
      have htel_n := htel_q m N₀ (n - 1) le_rfl (by omega)
      have htail_nn : 0 ≤ (β (n - 1))⁻¹ * ‖pjPhi A β m (n - 1 + 1)‖ :=
        mul_nonneg (inv_nonneg.mpr (hβ_pos (n - 1)).le) (norm_nonneg _)
      exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (by norm_num) hc.le)
  let ρ (k : ℕ) := |β k / β (k + 1) - 1|; let δ (k : ℕ) := ρ k / β k
  have hρ_lim : Tendsto ρ atTop (𝓝 0) := by
    simpa [ρ] using (hr_one.sub tendsto_const_nhds (b := (1 : ℝ))).abs
  have hδ_lim : Tendsto δ atTop (𝓝 0) :=
    (by simpa using hq_zero.abs : Tendsto (fun k ↦ |(β k / β (k + 1) - 1) / β k|)
      atTop (𝓝 0)).congr fun k ↦ by dsimp only [δ, ρ]; rw [abs_div, abs_of_pos (hβ_pos k)]
  have hW_step (j d : ℕ) (hjd : j + 1 ≤ d) :
      ‖W j (d + 1)‖ ≤ ‖A_inv‖ * (ρ j + (β j / β d) * ‖pjPhi A β (j + 1) (d + 1)‖ +
        ∑ k ∈ Finset.Ico (j + 1) d, β j * δ k * ‖pjPhi A β (j + 1) (k + 1)‖) := by
    rw [show W j (d + 1) = _ from pj_abel_identity A A_inv h_inv β hβ_pos hjd]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
      ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_))
      (norm_nonneg A_inv))
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le
    · rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hβ_pos j).le (hβ_pos d).le)]
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (hβ_pos j),
        abs_of_pos (inv_pos.mpr (hβ_pos k))]; dsimp only [δ, ρ, div_eq_mul_inv]
      exact le_of_eq (by ring)
  have hq0_le2 (j : ℕ) (hjK : K ≤ j) :
      β j * ((β (j + 1))⁻¹ * ‖pjPhi A β (j + 1) (j + 2)‖) ≤ 2 := by
    have hnorm : ‖pjPhi A β (j + 1) (j + 2)‖ ≤ 1 := by
      rw [pjPhi_succ_of_le A β le_rfl, pjPhi_diag, ContinuousLinearMap.comp_id]
      linarith [(hK (j + 1) (by omega)).1, mul_pos (half_pos hc) (hβ_pos (j + 1))]
    rw [← mul_assoc, ← div_eq_mul_inv]
    exact (mul_le_mul (hK j hjK).2.2 hnorm (norm_nonneg _) zero_le_two).trans_eq (mul_one 2)
  obtain ⟨D, hD_nn, hD_le⟩ : ∃ D ≥ 0, ∀ k, δ k ≤ D := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hδ_lim.eventually (gt_mem_nhds zero_lt_one))
    refine ⟨max 1 (∑ k ∈ Finset.range N, δ k), zero_le_one.trans (le_max_left _ _), fun k ↦ ?_⟩
    by_cases hk : N ≤ k
    · exact (hN k hk).le.trans (le_max_left _ _)
    · exact (Finset.single_le_sum (fun i _ ↦ div_nonneg (abs_nonneg _) (hβ_pos i).le)
        (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
  obtain ⟨M, hM_nn, hM⟩ : ∃ M ≥ 0, ∀ j n, j < n → ‖W j n‖ ≤ M := by
    choose B hB_nn hB using hsum_phi
    let M₀ := (∑ j ∈ Finset.range K, (β j * B (j + 1) + ‖A_inv‖)) + ‖A_inv‖
    refine ⟨max M₀ (‖A_inv‖ * (5 + (16 / c) * D)),
      (add_nonneg (Finset.sum_nonneg fun j _ ↦ add_nonneg (mul_nonneg (hβ_pos j).le (hB_nn _))
        (norm_nonneg _)) (norm_nonneg _)).trans (le_max_left _ _), fun j n hjn ↦ ?_⟩
    by_cases hjK : K ≤ j
    · by_cases hjd : j + 1 = n
      · subst hjd; rw [show W j (j + 1) = -A_inv by simp [W], norm_neg]
        exact (le_add_of_nonneg_left (Finset.sum_nonneg fun i _ ↦ add_nonneg
          (mul_nonneg (hβ_pos i).le (hB_nn _)) (norm_nonneg _))).trans (le_max_left _ _)
      · have hne : n = (n - 1) + 1 := by omega
        rw [hne]
        refine (hW_step j (n - 1) (by omega)).trans
          ((mul_le_mul_of_nonneg_left ?_ (norm_nonneg A_inv)).trans (le_max_right _ _))
        have hdiv_nn : 0 ≤ β j / β (j + 1) := div_nonneg (hβ_pos j).le (hβ_pos (j + 1)).le
        have hρj : ρ j ≤ 3 := abs_le.mpr ⟨by linarith, by linarith [(hK j hjK).2.2]⟩
        have ht := htel_q (j + 1) (j + 1) (n - 1) (by omega) (by omega)
        have hsum_nn : 0 ≤ ∑ k ∈ Finset.Ico (j + 1) (n - 1), ‖pjPhi A β (j + 1) (k + 1)‖ :=
          Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
        have hqm : (β (n - 1))⁻¹ * ‖pjPhi A β (j + 1) (n - 1 + 1)‖ ≤
            (β (j + 1))⁻¹ * ‖pjPhi A β (j + 1) (j + 2)‖ := by
          linarith [mul_nonneg (div_nonneg hc.le (by norm_num : (0 : ℝ) ≤ 8)) hsum_nn]
        have ht2 : (β j / β (n - 1)) * ‖pjPhi A β (j + 1) (n - 1 + 1)‖ ≤ 2 :=
          (by ring : (β j / β (n - 1)) * ‖pjPhi A β (j + 1) (n - 1 + 1)‖ =
            β j * ((β (n - 1))⁻¹ * ‖pjPhi A β (j + 1) (n - 1 + 1)‖)) ▸
            (mul_le_mul_of_nonneg_left hqm (hβ_pos j).le).trans (hq0_le2 j hjK)
        have ht3 : ∑ k ∈ Finset.Ico (j + 1) (n - 1), β j * δ k * ‖pjPhi A β (j + 1) (k + 1)‖ ≤
            (16 / c) * D := by
          have hle1 : (c / 8) * ∑ k ∈ Finset.Ico (j + 1) (n - 1), ‖pjPhi A β (j + 1) (k + 1)‖ ≤
              (β (j + 1))⁻¹ * ‖pjPhi A β (j + 1) (j + 2)‖ := by
            linarith [mul_nonneg (inv_nonneg.mpr (hβ_pos (n - 1)).le)
              (norm_nonneg (pjPhi A β (j + 1) (n - 1 + 1)))]
          calc ∑ k ∈ Finset.Ico (j + 1) (n - 1), β j * δ k * ‖pjPhi A β (j + 1) (k + 1)‖
              ≤ ∑ k ∈ Finset.Ico (j + 1) (n - 1), (β j * D) * ‖pjPhi A β (j + 1) (k + 1)‖ :=
                Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (hD_le k) (hβ_pos j).le) (norm_nonneg _)
            _ = (β j * D * (8 / c)) *
                ((c / 8) * ∑ k ∈ Finset.Ico (j + 1) (n - 1), ‖pjPhi A β (j + 1) (k + 1)‖) := by
                rw [← Finset.mul_sum]; field_simp [hc.ne']
            _ ≤ ((8 / c) * D) * 2 := by
                have h1 := mul_le_mul_of_nonneg_left hle1
                  (show 0 ≤ β j * D * (8 / c) from
                    mul_nonneg (mul_nonneg (hβ_pos j).le hD_nn) (div_nonneg (by norm_num) hc.le))
                have h2 := mul_le_mul_of_nonneg_left (hq0_le2 j hjK)
                  (show 0 ≤ (8 / c) * D from mul_nonneg (div_nonneg (by norm_num) hc.le) hD_nn)
                linarith [show (β j * D * (8 / c)) *
                  ((β (j + 1))⁻¹ * ‖pjPhi A β (j + 1) (j + 2)‖) =
                  ((8 / c) * D) * (β j * ((β (j + 1))⁻¹ * ‖pjPhi A β (j + 1) (j + 2)‖)) by ring]
            _ = (16 / c) * D := by ring
        linarith
    · exact ((norm_sub_le _ _).trans (add_le_add (by
        rw [norm_smul, Real.norm_of_nonneg (hβ_pos j).le]
        exact mul_le_mul_of_nonneg_left (hB (j + 1) n) (hβ_pos j).le) le_rfl)).trans
        (((Finset.single_le_sum (f := fun i ↦ β i * B (i + 1) + ‖A_inv‖)
          (fun i _ ↦ add_nonneg (mul_nonneg (hβ_pos i).le (hB_nn _)) (norm_nonneg _))
          (Finset.mem_range.mpr (by omega))).trans (le_add_of_nonneg_right (norm_nonneg _))).trans
          (le_max_left _ _))
  have hPhi_le (m n : ℕ) (hmK : K ≤ m) (hmn : m ≤ n) :
      ‖pjPhi A β m n‖ ≤ ∏ r ∈ Finset.Ico m n, (1 - (c / 2) * β r) := by
    induction n, hmn using Nat.le_induction with
    | base => simp [pjPhi_diag, ContinuousLinearMap.norm_id_le]
    | succ r hmr ih =>
      rw [pjPhi_succ_of_le A β hmr, Finset.prod_Ico_succ_top hmr]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul (hK r (hmK.trans hmr)).1 ih (norm_nonneg _)
          (by linarith [(hK r (hmK.trans hmr)).1,
            norm_nonneg (ContinuousLinearMap.id ℝ E - β r • A)])).trans_eq (mul_comm _ _))
  have hback_sum (n : ℕ) (hn : K ≤ n) :
      ∑ j ∈ Finset.Ico K n, β j * ‖pjPhi A β (j + 1) n‖ ≤ 4 / c := by
    let P_prod (m : ℕ) := ∏ r ∈ Finset.Ico m n, (1 - (c / 2) * β r)
    have htel_P : (c / 2) * ∑ j ∈ Finset.Ico K n, β j * P_prod (j + 1) ≤ 1 := by
      rw [Finset.mul_sum, show ∑ j ∈ Finset.Ico K n, (c / 2) * (β j * P_prod (j + 1)) =
          P_prod n - P_prod K by
        rw [← Finset.sum_Ico_sub P_prod hn]; refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hmul : P_prod j = (1 - (c / 2) * β j) * P_prod (j + 1) := by
          dsimp only [P_prod]; rw [show Finset.Ico j n = insert j (Finset.Ico (j + 1) n) by
            ext r; simp; have := (Finset.mem_Ico.mp hj).2; omega, Finset.prod_insert (by simp)]
        linarith, show P_prod n = 1 by simp [P_prod]]
      linarith [show 0 ≤ P_prod K from Finset.prod_nonneg fun r hr ↦ by
        linarith [(hK r (Finset.mem_Ico.mp hr).1).1,
          norm_nonneg (ContinuousLinearMap.id ℝ E - β r • A)]]
    calc ∑ j ∈ Finset.Ico K n, β j * ‖pjPhi A β (j + 1) n‖
        ≤ ∑ j ∈ Finset.Ico K n, β j * P_prod (j + 1) := Finset.sum_le_sum fun j hj ↦
          mul_le_mul_of_nonneg_left (hPhi_le (j + 1) n (by have := (Finset.mem_Ico.mp hj).1; omega)
            (Nat.succ_le_of_lt (Finset.mem_Ico.mp hj).2)) (hβ_pos j).le
      _ = (2 / c) * ((c / 2) * ∑ j ∈ Finset.Ico K n, β j * P_prod (j + 1)) := by field_simp [hc.ne']
      _ ≤ 4 / c := (mul_le_mul_of_nonneg_left htel_P (by positivity)).trans
          (by rw [mul_one]; exact div_le_div_of_nonneg_right (by norm_num) hc.le)
  have hmean_lin : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, ‖W j n‖) atTop (𝓝 0) := by
    let ψ (k : ℕ) := ρ k + (4 / c) * δ k
    have : Filter.IsRegularMatrix Filter.cesaroKernel := Filter.isRegularMatrix_cesaroKernel
    have hces : Tendsto (Filter.toeplitzTransform Filter.cesaroKernel ψ) atTop (𝓝 0) :=
      Filter.IsRegularMatrix.tendsto_toeplitzTransform (W := Filter.cesaroKernel)
        (by simpa [ψ] using hρ_lim.add (hδ_lim.const_mul (4 / c)))
    have hψ_ces : Tendsto (fun d : ℕ ↦ ((d + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (d + 1), ψ k)
        atTop (𝓝 0) :=
      (hces.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
        simpa [smul_eq_mul] using Filter.toeplitzTransform_cesaroKernel ψ (n + 1)
    have hmaj : Tendsto (fun d : ℕ ↦ ((K : ℝ) * M + ‖A_inv‖) * ((d + 1 : ℕ) : ℝ)⁻¹ +
        ‖A_inv‖ * (((d + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (d + 1), ψ k) +
        ‖A_inv‖ * (4 / c) * (((d : ℝ) + 1) * β d)⁻¹) atTop (𝓝 0) := by
      have h1 : Tendsto (fun d : ℕ ↦ ((K : ℝ) * M + ‖A_inv‖) * ((d + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
        by simpa using ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp
          (tendsto_add_atTop_nat 1)).const_mul ((K : ℝ) * M + ‖A_inv‖)
      simpa using (h1.add (hψ_ces.const_mul ‖A_inv‖)).add
        (hnβ_zero.const_mul (‖A_inv‖ * (4 / c)))
    refine (tendsto_add_atTop_iff_nat 1).mp (squeeze_zero'
      (.of_forall fun d ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
      ((eventually_ge_atTop K).mono fun d hdK ↦ ?_) hmaj)
    have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
    have hsplit : ∑ j ∈ Finset.range (d + 1), ‖W j (d + 1)‖ =
        (∑ j ∈ Finset.range K, ‖W j (d + 1)‖) +
        (∑ j ∈ Finset.Ico K d, ‖W j (d + 1)‖) + ‖W d (d + 1)‖ := by
      rw [Finset.sum_range_succ, ← Finset.sum_range_add_sum_Ico _ hdK]
    have hhead : ∑ j ∈ Finset.range K, ‖W j (d + 1)‖ ≤ (K : ℝ) * M :=
      (Finset.sum_le_sum fun j hj ↦ hM j (d + 1) (by have := Finset.mem_range.mp hj; omega))
        |>.trans_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    have hlast : ‖W d (d + 1)‖ = ‖A_inv‖ := by simp [W]
    have hfub : ∀ m, K ≤ m →
        ∑ j ∈ Finset.Ico K m, ∑ k ∈ Finset.Ico (j + 1) m,
          β j * δ k * ‖pjPhi A β (j + 1) (k + 1)‖ =
        ∑ k ∈ Finset.Ico (K + 1) m, δ k * ∑ j ∈ Finset.Ico K k,
          β j * ‖pjPhi A β (j + 1) (k + 1)‖ := fun m hm ↦ by
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ r hKr ih =>
        by_cases hr : r = K
        · subst hr; simp
        · have hKr1 : K + 1 ≤ r := by omega
          rw [Finset.sum_Ico_succ_top hKr, Finset.Ico_self, Finset.sum_empty, add_zero,
            Finset.sum_Ico_succ_top hKr1, ← ih, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.sum_Ico_succ_top (Nat.succ_le_of_lt (Finset.mem_Ico.mp hj).2)]; ring
    have hmid : ∑ j ∈ Finset.Ico K d, ‖W j (d + 1)‖ ≤
        ‖A_inv‖ * (∑ k ∈ Finset.range (d + 1), ψ k) + ‖A_inv‖ * (4 / c) * (β d)⁻¹ := by
      have h1 : ∑ j ∈ Finset.Ico K d, ‖W j (d + 1)‖ ≤ ‖A_inv‖ * ((∑ j ∈ Finset.Ico K d, ρ j) +
          (β d)⁻¹ * (∑ j ∈ Finset.Ico K (d + 1), β j * ‖pjPhi A β (j + 1) (d + 1)‖) +
          ∑ k ∈ Finset.Ico (K + 1) d, δ k *
            ∑ j ∈ Finset.Ico K k, β j * ‖pjPhi A β (j + 1) (k + 1)‖) := by
        calc ∑ j ∈ Finset.Ico K d, ‖W j (d + 1)‖
            ≤ ∑ j ∈ Finset.Ico K d, ‖A_inv‖ * (ρ j + (β j / β d) * ‖pjPhi A β (j + 1) (d + 1)‖ +
                ∑ k ∈ Finset.Ico (j + 1) d, β j * δ k * ‖pjPhi A β (j + 1) (k + 1)‖) :=
              Finset.sum_le_sum fun j hj ↦ hW_step j d (Finset.mem_Ico.mp hj).2
          _ = ‖A_inv‖ * ((∑ j ∈ Finset.Ico K d, ρ j) +
              (β d)⁻¹ * (∑ j ∈ Finset.Ico K d, β j * ‖pjPhi A β (j + 1) (d + 1)‖) +
              ∑ k ∈ Finset.Ico (K + 1) d, δ k *
                ∑ j ∈ Finset.Ico K k, β j * ‖pjPhi A β (j + 1) (k + 1)‖) := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, hfub d hdK,
                Finset.mul_sum]
              congr 3; exact Finset.sum_congr rfl fun j _ ↦ by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl
              (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.Ico_subset_Ico_right (Nat.le_succ d)) fun j _ _ ↦
                  mul_nonneg (hβ_pos j).le (norm_nonneg _)) (inv_nonneg.mpr (hβ_pos d).le)))
              le_rfl) (norm_nonneg A_inv)
      have hρ_sub : ∑ j ∈ Finset.Ico K d, ρ j ≤ ∑ k ∈ Finset.range (d + 1), ρ k :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ Finset.mem_range.mpr
          (Nat.lt_succ_of_lt (Finset.mem_Ico.mp hj).2)) fun _ _ _ ↦ abs_nonneg _
      have hδ_sub : ∑ k ∈ Finset.Ico (K + 1) d, δ k *
            (∑ j ∈ Finset.Ico K k, β j * ‖pjPhi A β (j + 1) (k + 1)‖) ≤
          ∑ k ∈ Finset.range (d + 1), (4 / c) * δ k :=
        (Finset.sum_le_sum fun k hk ↦ by
          have hkK : K ≤ k + 1 := by have := (Finset.mem_Ico.mp hk).1; omega
          have hsub := (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.Ico_subset_Ico_right (Nat.le_succ k)) fun j _ _ ↦
              mul_nonneg (hβ_pos j).le (norm_nonneg _)).trans (hback_sum (k + 1) hkK)
          exact (mul_le_mul_of_nonneg_left hsub
            (div_nonneg (abs_nonneg _) (hβ_pos k).le)).trans_eq (mul_comm _ _)).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ Finset.mem_range.mpr
            (Nat.lt_succ_of_lt (Finset.mem_Ico.mp hk).2)) fun k _ _ ↦
              mul_nonneg (by positivity) (div_nonneg (abs_nonneg _) (hβ_pos k).le))
      have hb_d := mul_le_mul_of_nonneg_left (hback_sum (d + 1) (by omega))
        (inv_nonneg.mpr (hβ_pos d).le)
      have hψ_split : ∑ k ∈ Finset.range (d + 1), ψ k =
          (∑ k ∈ Finset.range (d + 1), ρ k) + ∑ k ∈ Finset.range (d + 1), (4 / c) * δ k :=
        Finset.sum_add_distrib
      have hcomb := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hρ_sub hb_d) hδ_sub)
        (norm_nonneg A_inv)
      exact (h1.trans hcomb).trans_eq (by rw [hψ_split]; ring)
    rw [hsplit]
    exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hhead hmid) hlast.le)
      (inv_nonneg.mpr hd1_pos.le)).trans_eq (by
        have hcast : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by push_cast; ring
        rw [hcast]; field_simp [(by positivity : (0 : ℝ) < (d : ℝ) + 1).ne', (hβ_pos d).ne']; ring)
  refine ⟨⟨M, hM_nn, hM⟩, hsum_phi, squeeze_zero
    (fun _ ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (fun n ↦ ?_)
    (by simpa using hmean_lin.const_mul M)⟩
  calc (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, ‖W j n‖ ^ 2
      ≤ (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, M * ‖W j n‖ := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun j hj ↦ by
          rw [sq]; exact mul_le_mul_of_nonneg_right (hM j n (Finset.mem_range.mp hj))
            (norm_nonneg _)) (by positivity)
    _ = M * ((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, ‖W j n‖) := by rw [← Finset.mul_sum]; ring

/-- If `‖R₁ n‖ → 0` and `‖R₂ n‖ → 0` in probability, then `‖R₁ n + R₂ n‖ → 0` in probability. -/
theorem tendsto_measureReal_norm_add_zero {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E] {R₁ R₂ : ℕ → Ω → E}
    (h1 : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε ≤ ‖R₁ n ω‖}) atTop (𝓝 0))
    (h2 : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε ≤ ‖R₂ n ω‖}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε ≤ ‖R₁ n ω + R₂ n ω‖}) atTop (𝓝 0) := by
  intro ε hε; refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
    (by simpa using (h1 (ε / 2) (half_pos hε)).add (h2 (ε / 2) (half_pos hε)))
  exact (measureReal_mono fun ω hω ↦ by
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
    by_contra! h; linarith [norm_add_le (R₁ n ω) (R₂ n ω)]).trans (measureReal_union_le _ _)

end Papers.arxiv_2504_03560
