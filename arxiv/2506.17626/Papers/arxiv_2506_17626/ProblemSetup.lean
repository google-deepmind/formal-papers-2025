module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Willem van Beek, Victorita Dolean, Ben
   Moseley, "Local Feature Filtering for Scalable and Well-Conditioned Domain-Decomposed Random
   Feature Methods", arXiv:2506.17626 (v2), https://arxiv.org/abs/2506.17626. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.AdditiveSchwarz
public import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.NumericalAnalysis.LinearAlgebra.ObliviousSketch.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Logic.Equiv.Fin.Basic

import PaperLib.NumericalAnalysis.LinearAlgebra.RankReduction.CPQR
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.UnitaryGroup
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.Rank

/-! # Problem Setup: ELM-FBPINN Least Squares, Domain Decomposition, and σ-RRQR
Formalization of §§2.1–2.3 and §4.1 of van Beek, Dolean, and Moseley ("Local Feature Filtering for
Scalable and Well-Conditioned Domain-Decomposed Random Feature Methods", arXiv:2506.17626v2) under
standard Lean axioms: ansatz & depth-`h` FCN, loss/least-squares equivalence, domain decomposition,
normal equations & AS conditioning, $\sigma$-RRQR, §4.1 PDE benchmarks & windows, and witness. -/

public section

namespace Papers.arxiv_2506_17626

open scoped Matrix Matrix.Norms.L2Operator

/-! ### 1. ELM-FBPINN Ansatz and Depth-h FCN Features -/

section AnsatzAndFCN
variable {J K : ℕ} {V : Type*} [AddCommMonoid V] [Module ℝ V] (ψ : Fin J → Fin K → V)
/-- Abstract linear combination `∑ j, ∑ k, a j k • ψ j k` of localized features. -/
def elmFeatureCombination (a : Fin J → Fin K → ℝ) : V := ∑ j : Fin J, ∑ k : Fin K, a j k • ψ j k
theorem elmFeatureCombination_def (a : Fin J → Fin K → ℝ) :
    elmFeatureCombination ψ a = ∑ j : Fin J, ∑ k : Fin K, a j k • ψ j k := by rfl
@[simp, grind =] theorem elmFeatureCombination_zero : elmFeatureCombination ψ 0 = 0 := by
  simp [elmFeatureCombination_def]
theorem elmFeatureCombination_add (a b : Fin J → Fin K → ℝ) :
    elmFeatureCombination ψ (a + b) = elmFeatureCombination ψ a + elmFeatureCombination ψ b := by
  simp [elmFeatureCombination_def, add_smul, Finset.sum_add_distrib]
theorem elmFeatureCombination_smul (c : ℝ) (a : Fin J → Fin K → ℝ) :
    elmFeatureCombination ψ (c • a) = c • elmFeatureCombination ψ a := by
  simp [elmFeatureCombination_def, mul_smul, Finset.smul_sum]
theorem map_elmFeatureCombination {W : Type*} [AddCommMonoid W] [Module ℝ W] (T : V →ₗ[ℝ] W)
    (a : Fin J → Fin K → ℝ) :
    T (elmFeatureCombination ψ a) = ∑ j : Fin J, ∑ k : Fin K, a j k • T (ψ j k) := by
  simp [elmFeatureCombination_def, map_sum, map_smul]
variable {d : ℕ} (ω : Fin J → EuclideanSpace ℝ (Fin d) → ℝ)
  (φ : Fin J → Fin K → EuclideanSpace ℝ (Fin d) → ℝ) (a : Fin J → Fin K → ℝ)
  (x : EuclideanSpace ℝ (Fin d))
/-- The ELM-FBPINN solution ansatz `û(x, a) = ∑ j, ω j x * ∑ k, a j k * φ j k x`. -/
noncomputable def elmAnsatz : ℝ := ∑ j : Fin J, ω j x * ∑ k : Fin K, a j k * φ j k x
@[simp, grind =] theorem elmAnsatz_apply :
    elmAnsatz ω φ a x = ∑ j : Fin J, ω j x * ∑ k : Fin K, a j k * φ j k x := by rfl
theorem elmAnsatz_eq_elmFeatureCombination :
    elmAnsatz ω φ a x = elmFeatureCombination (fun j k y ↦ ω j y * φ j k y) a x := by
  simp only [elmAnsatz_apply, elmFeatureCombination_def, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
/-- Layer widths of a depth-`h` FCN: input width `d` at layer `0` and `hidden l` at `l + 1`. -/
@[expose] def fcnLayerDim (d : ℕ) (hidden : ℕ → ℕ) : ℕ → ℕ | 0 => d | l + 1 => hidden l
@[simp, grind =] theorem fcnLayerDim_zero (d : ℕ) (h : ℕ → ℕ) : fcnLayerDim d h 0 = d := rfl
@[simp, grind =] theorem fcnLayerDim_succ (d : ℕ) (h : ℕ → ℕ) (l : ℕ) :
    fcnLayerDim d h (l + 1) = h l := rfl
variable (Ξ : ℝ → ℝ) (d : ℕ) (hidden : ℕ → ℕ)
  (W : ∀ l : ℕ, Matrix (Fin (fcnLayerDim d hidden (l + 1))) (Fin (fcnLayerDim d hidden l)) ℝ)
  (b : ∀ l : ℕ, Fin (fcnLayerDim d hidden (l + 1)) → ℝ)
/-- Hidden-layer state `z^(l)` of a fully connected network with elementwise activation `Ξ`. -/
noncomputable def fcnHiddenState :
    (l : ℕ) → EuclideanSpace ℝ (Fin d) → (Fin (fcnLayerDim d hidden l) → ℝ)
  | 0, x => x.ofLp | l + 1, x => fun i ↦ Ξ ((W l *ᵥ fcnHiddenState l x + b l) i)
@[simp, grind =] theorem fcnHiddenState_zero (x : EuclideanSpace ℝ (Fin d)) :
    fcnHiddenState Ξ d hidden W b 0 x = x.ofLp := by rfl
@[simp, grind =] theorem fcnHiddenState_succ (l : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    fcnHiddenState Ξ d hidden W b (l + 1) x =
      fun i ↦ Ξ ((W l *ᵥ fcnHiddenState Ξ d hidden W b l x + b l) i) := by rfl
/-- Scalar basis feature `φ_{jk}(x) = Ξ(w_{jk}^T z_j^(h-1))` of a depth-`h` FCN (`h ≥ 1`). -/
noncomputable def fcnDepthH (h : ℕ) (w : Fin (fcnLayerDim d hidden (h - 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := Ξ (w ⬝ᵥ fcnHiddenState Ξ d hidden W b (h - 1) x)
@[simp, grind =] theorem fcnDepthH_one (w : Fin (fcnLayerDim d hidden 0) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : fcnDepthH Ξ d hidden W b 1 w x = Ξ (w ⬝ᵥ x.ofLp) := by rfl
end AnsatzAndFCN

/-! ### 2. Global Indexing, Loss Functional, and Least-Squares Equivalence -/

section LossAndLeastSquares
/-- Global neuron index equivalence `(j, k) ↔ K * j + k` on `Fin J × Fin K ≃ Fin (J * K)`. -/
def globalNeuronEquiv (J K : ℕ) : Fin J × Fin K ≃ Fin (J * K) := finProdFinEquiv
@[simp, grind =] theorem globalNeuronEquiv_val (J K : ℕ) (j : Fin J) (k : Fin K) :
    (globalNeuronEquiv J K (j, k) : ℕ) = K * j.1 + k.1 := by
  simp [globalNeuronEquiv, finProdFinEquiv]; ring
/-- Flattened parameter vector `a_ℓ = a_{j, k}` in `EuclideanSpace ℝ (Fin (J * K))`. -/
noncomputable def paramVec {J K : ℕ} (a : Fin J → Fin K → ℝ) : EuclideanSpace ℝ (Fin (J * K)) :=
  WithLp.toLp 2 fun ℓ ↦ let jk := (globalNeuronEquiv J K).symm ℓ; a jk.1 jk.2
/-- Inverse unflattening from `EuclideanSpace ℝ (Fin (J * K))` to `Fin J → Fin K → ℝ`. -/
noncomputable def unparamVec {J K : ℕ} (v : EuclideanSpace ℝ (Fin (J * K))) : Fin J → Fin K → ℝ :=
  fun j k ↦ v.ofLp (globalNeuronEquiv J K (j, k))
@[simp, grind =] theorem paramVec_apply {J K : ℕ} (a : Fin J → Fin K → ℝ) (ℓ : Fin (J * K)) :
    (paramVec a).ofLp ℓ =
      a ((globalNeuronEquiv J K).symm ℓ).1 ((globalNeuronEquiv J K).symm ℓ).2 := by rfl
@[simp, grind =] theorem unparamVec_apply {J K : ℕ} (v : EuclideanSpace ℝ (Fin (J * K)))
    (j : Fin J) (k : Fin K) : unparamVec v j k = v.ofLp (globalNeuronEquiv J K (j, k)) := by rfl
@[grind =] theorem paramVec_apply_equiv {J K : ℕ} (a : Fin J → Fin K → ℝ) (j : Fin J)
    (k : Fin K) : (paramVec a).ofLp (globalNeuronEquiv J K (j, k)) = a j k := by simp
@[simp, grind =] theorem paramVec_unparamVec {J K : ℕ} (v : EuclideanSpace ℝ (Fin (J * K))) :
    paramVec (unparamVec v) = v := by apply WithLp.ofLp_injective 2; funext ℓ; simp
@[simp, grind =] theorem unparamVec_paramVec {J K : ℕ} (a : Fin J → Fin K → ℝ) :
    unparamVec (paramVec a) = a := by funext j k; simp
/-- Global boundary index equivalence `(l, i) ↔ ∑_{m < l} NB m + i`. -/
def globalBoundaryEquiv {L : ℕ} (NB : Fin L → ℕ) :
    (Σ l : Fin L, Fin (NB l)) ≃ Fin (∑ l : Fin L, NB l) := finSigmaFinEquiv
theorem globalBoundaryEquiv_val {L : ℕ} (NB : Fin L → ℕ) (l : Fin L) (i : Fin (NB l)) :
    (globalBoundaryEquiv NB ⟨l, i⟩ : ℕ) = (∑ m : Fin l.1, NB (Fin.castLE l.2.le m)) + i.1 := by
  simp [globalBoundaryEquiv]
section CollocationDefs
variable {d J K L NI : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
  (ψ : Fin J → Fin K → V) (N_op : V →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ))
  (B_op : Fin L → V →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ)) (f : EuclideanSpace ℝ (Fin d) → ℝ)
  (g : Fin L → EuclideanSpace ℝ (Fin d) → ℝ) (NB : Fin L → ℕ)
  (xI : Fin NI → EuclideanSpace ℝ (Fin d))
  (xB : ∀ l : Fin L, Fin (NB l) → EuclideanSpace ℝ (Fin d)) (lam : Fin L → ℝ)
/-- Weighted interior and boundary collocation loss functional `ℒ(a)`. -/
noncomputable def elmLoss (a : Fin J → Fin K → ℝ) : ℝ :=
  (1 / (NI : ℝ)) * ∑ n : Fin NI, (N_op (elmFeatureCombination ψ a) (xI n) - f (xI n)) ^ 2 +
    ∑ l : Fin L, (lam l / (NB l : ℝ)) *
      ∑ i : Fin (NB l), (B_op l (elmFeatureCombination ψ a) (xB l i) - g l (xB l i)) ^ 2
theorem elmLoss_def (a : Fin J → Fin K → ℝ) : elmLoss ψ N_op B_op f g NB xI xB lam a =
    (1 / (NI : ℝ)) * ∑ n : Fin NI, (N_op (elmFeatureCombination ψ a) (xI n) - f (xI n)) ^ 2 +
      ∑ l : Fin L, (lam l / (NB l : ℝ)) *
        ∑ i : Fin (NB l), (B_op l (elmFeatureCombination ψ a) (xB l i) - g l (xB l i)) ^ 2 := by rfl
/-- Interior PDE residual matrix `N` with entries `(1 / √N_I) N_op[ψ_{jk}](x_n)`. -/
noncomputable def interiorMatrix : Matrix (Fin NI) (Fin (J * K)) ℝ := Matrix.of fun n ℓ ↦
  let jk := (globalNeuronEquiv J K).symm ℓ; (1 / Real.sqrt (NI : ℝ)) * N_op (ψ jk.1 jk.2) (xI n)
@[simp, grind =] theorem interiorMatrix_apply (n : Fin NI) (ℓ : Fin (J * K)) :
    interiorMatrix ψ N_op xI n ℓ = let jk := (globalNeuronEquiv J K).symm ℓ
      (1 / Real.sqrt (NI : ℝ)) * N_op (ψ jk.1 jk.2) (xI n) := by rfl
/-- Boundary residual matrix `B` with entries `√(λ_l / N_B^(l)) B_l[ψ_{jk}](x_i^(l))`. -/
noncomputable def boundaryMatrix : Matrix (Fin (∑ l : Fin L, NB l)) (Fin (J * K)) ℝ :=
  Matrix.of fun p ℓ ↦ let li := (globalBoundaryEquiv NB).symm p
    let jk := (globalNeuronEquiv J K).symm ℓ
    Real.sqrt (lam li.1 / (NB li.1 : ℝ)) * B_op li.1 (ψ jk.1 jk.2) (xB li.1 li.2)
@[simp, grind =] theorem boundaryMatrix_apply (p : Fin (∑ l : Fin L, NB l)) (ℓ : Fin (J * K)) :
    boundaryMatrix ψ B_op NB xB lam p ℓ = let li := (globalBoundaryEquiv NB).symm p
      let jk := (globalNeuronEquiv J K).symm ℓ
      Real.sqrt (lam li.1 / (NB li.1 : ℝ)) * B_op li.1 (ψ jk.1 jk.2) (xB li.1 li.2) := by rfl
/-- Stacked global system matrix `M = [N; B]`. -/
noncomputable def globalSystemMatrix : Matrix (Fin NI ⊕ Fin (∑ l : Fin L, NB l)) (Fin (J * K)) ℝ :=
  Matrix.fromRows (interiorMatrix ψ N_op xI) (boundaryMatrix ψ B_op NB xB lam)
theorem globalSystemMatrix_def : globalSystemMatrix ψ N_op B_op NB xI xB lam =
    Matrix.fromRows (interiorMatrix ψ N_op xI) (boundaryMatrix ψ B_op NB xB lam) := by rfl
/-- Weighted interior right-hand side vector `f_vec`. -/
noncomputable def interiorRhs : EuclideanSpace ℝ (Fin NI) :=
  WithLp.toLp 2 fun n ↦ (1 / Real.sqrt (NI : ℝ)) * f (xI n)
@[simp, grind =] theorem interiorRhs_apply (n : Fin NI) :
    (interiorRhs f xI).ofLp n = (1 / Real.sqrt (NI : ℝ)) * f (xI n) := by rfl
/-- Weighted boundary right-hand side vector `g_vec`. -/
noncomputable def boundaryRhs : EuclideanSpace ℝ (Fin (∑ l : Fin L, NB l)) :=
  WithLp.toLp 2 fun p ↦ let li := (globalBoundaryEquiv NB).symm p
    Real.sqrt (lam li.1 / (NB li.1 : ℝ)) * g li.1 (xB li.1 li.2)
@[simp, grind =] theorem boundaryRhs_apply (p : Fin (∑ l : Fin L, NB l)) :
    (boundaryRhs g NB xB lam).ofLp p = let li := (globalBoundaryEquiv NB).symm p
      Real.sqrt (lam li.1 / (NB li.1 : ℝ)) * g li.1 (xB li.1 li.2) := by rfl
/-- Stacked global right-hand side vector `h = [f_vec; g_vec]`. -/
noncomputable def globalRhs : EuclideanSpace ℝ (Fin NI ⊕ Fin (∑ l : Fin L, NB l)) :=
  WithLp.toLp 2 (Sum.elim (interiorRhs f xI).ofLp (boundaryRhs g NB xB lam).ofLp)
theorem globalRhs_def : globalRhs f g NB xI xB lam =
    WithLp.toLp 2 (Sum.elim (interiorRhs f xI).ofLp (boundaryRhs g NB xB lam).ofLp) := by rfl
private lemma toEuclideanLin_paramVec_apply {m : ℕ} (A : Matrix (Fin m) (Fin (J * K)) ℝ)
    (a : Fin J → Fin K → ℝ) (i : Fin m) : (A.toEuclideanLin (paramVec a)).ofLp i =
      ∑ j : Fin J, ∑ k : Fin K, a j k * A i (globalNeuronEquiv J K (j, k)) := by
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [← (globalNeuronEquiv J K).sum_comp, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
    rw [paramVec_apply_equiv, mul_comm]
/-- Split least-squares equivalence: `ℒ(a) = ‖N a - f‖² + ‖B a - g‖²`. -/
theorem elmLoss_eq_split_ls (hlam : ∀ l : Fin L, 0 ≤ lam l) (a : Fin J → Fin K → ℝ) :
    elmLoss ψ N_op B_op f g NB xI xB lam a =
      ‖(interiorMatrix ψ N_op xI).toEuclideanLin (paramVec a) - interiorRhs f xI‖ ^ 2 +
        ‖(boundaryMatrix ψ B_op NB xB lam).toEuclideanLin (paramVec a) -
          boundaryRhs g NB xB lam‖ ^ 2 := by
  rw [elmLoss_def, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← (globalBoundaryEquiv NB).sum_comp, Fintype.sum_sigma]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun l _ ↦ ?_)
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hlin : ((interiorMatrix ψ N_op xI).toEuclideanLin (paramVec a)).ofLp n =
        (1 / Real.sqrt (NI : ℝ)) * N_op (elmFeatureCombination ψ a) (xI n) := by
      rw [toEuclideanLin_paramVec_apply]
      simp [map_elmFeatureCombination, Finset.mul_sum, mul_left_comm]
    rw [PiLp.sub_apply, hlin, interiorRhs_apply, Real.norm_eq_abs, sq_abs, ← mul_sub, mul_pow,
      div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg NI)]
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hlin : ((boundaryMatrix ψ B_op NB xB lam).toEuclideanLin (paramVec a)).ofLp
          (globalBoundaryEquiv NB ⟨l, i⟩) =
        Real.sqrt (lam l / (NB l : ℝ)) * B_op l (elmFeatureCombination ψ a) (xB l i) := by
      rw [toEuclideanLin_paramVec_apply]; simp only [boundaryMatrix_apply]
      rw [Equiv.symm_apply_apply]; simp only [Equiv.symm_apply_apply, map_elmFeatureCombination,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [PiLp.sub_apply, hlin, boundaryRhs_apply, Equiv.symm_apply_apply, Real.norm_eq_abs, sq_abs,
      ← mul_sub, mul_pow, Real.sq_sqrt (div_nonneg (hlam l) (Nat.cast_nonneg (NB l)))]
/-- Global least-squares identity: `ℒ(a) = ‖M a - h‖²`. -/
theorem elmLoss_eq_global_ls (hlam : ∀ l : Fin L, 0 ≤ lam l) (a : Fin J → Fin K → ℝ) :
    elmLoss ψ N_op B_op f g NB xI xB lam a =
      ‖(globalSystemMatrix ψ N_op B_op NB xI xB lam).toEuclideanLin (paramVec a) -
        globalRhs f g NB xI xB lam‖ ^ 2 := by
  rw [elmLoss_eq_split_ls ψ N_op B_op f g NB xI xB lam hlam a, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun n _ ↦ ?_)
    (Finset.sum_congr rfl fun p _ ↦ ?_) <;>
    simp [globalSystemMatrix_def, globalRhs_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct]
/-- Variational equivalence between minimizing `elmLoss` and `Matrix.IsLeastSquaresSol`. -/
theorem isLeastSquaresSol_iff_elmLoss_min (hlam : ∀ l : Fin L, 0 ≤ lam l)
    (a : Fin J → Fin K → ℝ) : (globalSystemMatrix ψ N_op B_op NB xI xB lam).IsLeastSquaresSol
        (globalRhs f g NB xI xB lam) (paramVec a) ↔ ∀ b : Fin J → Fin K → ℝ,
      elmLoss ψ N_op B_op f g NB xI xB lam a ≤ elmLoss ψ N_op B_op f g NB xI xB lam b := by
  have hsq := elmLoss_eq_global_ls ψ N_op B_op f g NB xI xB lam hlam
  rw [Matrix.isLeastSquaresSol_iff]; refine ⟨fun h b ↦ ?_, fun h y ↦ ?_⟩
  · rw [hsq a, hsq b]; exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (h _)
  · have hy := h (unparamVec y); rw [hsq a, hsq (unparamVec y), paramVec_unparamVec] at hy
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hy
end CollocationDefs
end LossAndLeastSquares

/-! ### 3. Domain Decomposition of the Global System Matrix -/

section DomainDecomp
/-- Subdomain column-block restriction matrix `W_j ∈ ℝ^{K × JK}` selecting block `j`. -/
noncomputable def colBlockRestrict (J K : ℕ) (j : Fin J) : Matrix (Fin K) (Fin (J * K)) ℝ :=
  Matrix.of fun k ℓ ↦ if ℓ = globalNeuronEquiv J K (j, k) then 1 else 0
@[simp, grind =] theorem colBlockRestrict_apply (J K : ℕ) (j : Fin J) (k : Fin K)
    (ℓ : Fin (J * K)) :
    colBlockRestrict J K j k ℓ = if ℓ = globalNeuronEquiv J K (j, k) then 1 else 0 := by rfl
/-- Column-block restrictions satisfy `W_j * W_iᵀ = δ_{j,i} I_K`. -/
theorem colBlockRestrict_mul_transpose (J K : ℕ) (j i : Fin J) :
    colBlockRestrict J K j * (colBlockRestrict J K i)ᵀ = if j = i then 1 else 0 := by
  ext k₁ k₂; rcases eq_or_ne j i with rfl | hji <;>
    simp [Matrix.mul_apply, colBlockRestrict_apply, Matrix.one_apply, *,
      (globalNeuronEquiv J K).apply_eq_iff_eq, eq_comm]
private lemma colBlockRestrict_transpose_mul_apply (J K : ℕ) (j : Fin J) (ℓ₁ ℓ₂ : Fin (J * K)) :
    ((colBlockRestrict J K j)ᵀ * colBlockRestrict J K j) ℓ₁ ℓ₂ =
      if ℓ₁ = ℓ₂ ∧ ((globalNeuronEquiv J K).symm ℓ₁).1 = j then 1 else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ((globalNeuronEquiv J K).symm ℓ₁).2]
  · simp only [Matrix.transpose_apply, colBlockRestrict_apply, ite_mul, one_mul, zero_mul]
    by_cases h1 : ℓ₁ = globalNeuronEquiv J K (j, ((globalNeuronEquiv J K).symm ℓ₁).2)
    · by_cases h12 : ℓ₁ = ℓ₂
      · subst h12; have hj : ((globalNeuronEquiv J K).symm ℓ₁).1 = j := by
          simpa using congrArg (fun x ↦ ((globalNeuronEquiv J K).symm x).1) h1
        simp only [hj, and_self, ↓reduceIte]; split_ifs; rfl
      · have h2 : ¬ℓ₂ = globalNeuronEquiv J K (j, ((globalNeuronEquiv J K).symm ℓ₁).2) :=
          fun h ↦ h12 (h1.trans h.symm)
        simp only [h12, false_and, ↓reduceIte]; split_ifs; rfl
    · have hj : ((globalNeuronEquiv J K).symm ℓ₁).1 ≠ j := fun h ↦
        h1 (by rw [← h]; exact ((globalNeuronEquiv J K).apply_symm_apply ℓ₁).symm)
      simp only [hj, and_false, ↓reduceIte]; split_ifs; rfl
  · intro k _ hk; simp [show ℓ₁ ≠ globalNeuronEquiv J K (j, k) from fun h ↦ hk <| by
      simpa using (congrArg (fun x ↦ ((globalNeuronEquiv J K).symm x).2) h).symm]
  · exact fun hm ↦ absurd (Finset.mem_univ _) hm
/-- Column-block projectors partition the identity: `∑ j, W_jᵀ * W_j = I_{JK}`. -/
theorem sum_transpose_mul_colBlockRestrict (J K : ℕ) :
    ∑ j : Fin J, (colBlockRestrict J K j)ᵀ * colBlockRestrict J K j = 1 := by
  ext ℓ₁ ℓ₂; simp only [Matrix.sum_apply, colBlockRestrict_transpose_mul_apply, Matrix.one_apply]
  by_cases h12 : ℓ₁ = ℓ₂ <;> simp [h12]
/-- Row-subset restriction matrix `V_j ∈ ℝ^{|I_j| × |row|}` selecting rows `r ∈ I_j`. -/
noncomputable def rowSubsetRestrict {row : Type*} [DecidableEq row] (I_j : Finset row) :
    Matrix I_j row ℝ := Matrix.of fun i r ↦ if i.1 = r then 1 else 0
@[simp, grind =] theorem rowSubsetRestrict_apply {row : Type*} [DecidableEq row]
    (I_j : Finset row) (i : I_j) (r : row) :
    rowSubsetRestrict I_j i r = if i.1 = r then 1 else 0 := by rfl
section RowOps
variable {row : Type*} [Fintype row] [DecidableEq row]
/-- Row-subset restriction satisfies `V_j * V_jᵀ = I_{|I_j|}`. -/
theorem rowSubsetRestrict_mul_transpose (I_j : Finset row) :
    rowSubsetRestrict I_j * (rowSubsetRestrict I_j)ᵀ = 1 := by
  ext i₁ i₂; rw [Matrix.mul_apply, Matrix.one_apply]; by_cases h : i₁ = i₂
  · subst h; simp [rowSubsetRestrict_apply]
  · simp only [h, ↓reduceIte]; exact Finset.sum_eq_zero fun r _ ↦ by
      by_cases hr : i₁.1 = r
      · simp [rowSubsetRestrict_apply, hr,
          show i₂.1 ≠ r from fun h2 ↦ h (Subtype.ext (hr.trans h2.symm))]
      · simp [rowSubsetRestrict_apply, hr]
/-- Subdomain block `M_j = V_j * M * W_jᵀ`. -/
noncomputable def localSubdomainMatrix {J K : ℕ} (I : Fin J → Finset row)
    (M : Matrix row (Fin (J * K)) ℝ) (j : Fin J) : Matrix (I j) (Fin K) ℝ :=
  rowSubsetRestrict (I j) * M * (colBlockRestrict J K j)ᵀ
theorem localSubdomainMatrix_def {J K : ℕ} (I : Fin J → Finset row)
    (M : Matrix row (Fin (J * K)) ℝ) (j : Fin J) :
    localSubdomainMatrix I M j = rowSubsetRestrict (I j) * M * (colBlockRestrict J K j)ᵀ := by rfl
omit [Fintype row] in
private lemma rowSubsetRestrict_transpose_mul_apply (I_j : Finset row) (r r' : row) :
    ((rowSubsetRestrict I_j)ᵀ * rowSubsetRestrict I_j) r r' =
      if r = r' ∧ r ∈ I_j then 1 else 0 := by
  rw [Matrix.mul_apply]; by_cases hr : r ∈ I_j
  · rw [Finset.sum_eq_single ⟨r, hr⟩]
    · by_cases hrr : r = r'
      · subst hrr; simp [hr]
      · simp [hrr]
    · intro i _ hi; simp [show i.1 ≠ r from fun h ↦ hi (Subtype.ext h)]
    · exact fun hm ↦ absurd (Finset.mem_univ _) hm
  · simp [hr, fun i : I_j ↦ show i.1 ≠ r from fun h ↦ hr (h ▸ i.2)]
/-- Domain decomposition identity (`DomainDecomp`): if `M` vanishes outside `I j` on each
column block `j`, then `M = ∑ j, V_jᵀ * M_j * W_j`. -/
theorem domainDecomp_eq {J K : ℕ} (I : Fin J → Finset row) (M : Matrix row (Fin (J * K)) ℝ)
    (hSupport : ∀ (j : Fin J) (r : row) (k : Fin K),
      r ∉ I j → M r (globalNeuronEquiv J K (j, k)) = 0) : M = ∑ j : Fin J,
      (rowSubsetRestrict (I j))ᵀ * localSubdomainMatrix I M j * colBlockRestrict J K j := by
  ext r ℓ; rw [Matrix.sum_apply]; have hterm (j : Fin J) :
      ((rowSubsetRestrict (I j))ᵀ * localSubdomainMatrix I M j * colBlockRestrict J K j) r ℓ =
        if ((globalNeuronEquiv J K).symm ℓ).1 = j ∧ r ∈ I j then M r ℓ else 0 := by
    have hmul (A : Matrix row row ℝ) (B : Matrix row (Fin (J * K)) ℝ)
        (C : Matrix (Fin (J * K)) (Fin (J * K)) ℝ) :
        (A * (B * C)) r ℓ = ∑ b, A r b * ∑ c, B b c * C c ℓ := by simp [Matrix.mul_apply]
    rw [show (rowSubsetRestrict (I j))ᵀ * localSubdomainMatrix I M j * colBlockRestrict J K j =
        ((rowSubsetRestrict (I j))ᵀ * rowSubsetRestrict (I j)) *
          (M * ((colBlockRestrict J K j)ᵀ * colBlockRestrict J K j)) by
      simp only [localSubdomainMatrix_def, Matrix.mul_assoc], hmul]
    simp_rw [rowSubsetRestrict_transpose_mul_apply, colBlockRestrict_transpose_mul_apply]
    by_cases hr : r ∈ I j
    · simp only [hr, and_true, ↓reduceIte, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ]
      by_cases hj : ((globalNeuronEquiv J K).symm ℓ).1 = j
      · simp only [hj, ↓reduceIte]; rw [Finset.sum_eq_single ℓ]
        · simp [hj]
        · intro b _ hb; simp [hb]
        · exact fun hm ↦ absurd (Finset.mem_univ _) hm
      · simp only [hj, ↓reduceIte]
        exact Finset.sum_eq_zero fun c _ ↦ by by_cases hc : c = ℓ <;> simp [hc, hj]
    · simp [hr]
  simp_rw [hterm]; let j₀ := ((globalNeuronEquiv J K).symm ℓ).1
  rw [Finset.sum_eq_single j₀ _ (fun hm ↦ absurd (Finset.mem_univ _) hm)]
  · by_cases hr : r ∈ I j₀
    · simp [j₀, hr]
    · simp only [j₀, hr, and_false, ↓reduceIte]
      have h0 := hSupport j₀ r ((globalNeuronEquiv J K).symm ℓ).2 hr
      rwa [(globalNeuronEquiv J K).apply_symm_apply ℓ] at h0
  · intro j _ hj; simp [j₀, Ne.symm hj]
end RowOps
/-- Support-induced domain decomposition of `globalSystemMatrix` from local window support. -/
theorem domainDecomp_eq_globalSystemMatrix {d J K L NI : ℕ}
    (ω : Fin J → EuclideanSpace ℝ (Fin d) → ℝ) (φ : Fin J → Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
    (N_op : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ))
    (B_op : Fin L → (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ))
    (NB : Fin L → ℕ) (xI : Fin NI → EuclideanSpace ℝ (Fin d))
    (xB : ∀ l : Fin L, Fin (NB l) → EuclideanSpace ℝ (Fin d)) (lam : Fin L → ℝ)
    (I : Fin J → Finset (Fin NI ⊕ Fin (∑ l : Fin L, NB l)))
    (hN_loc : ∀ j k n, Sum.inl n ∉ I j → N_op (fun x ↦ ω j x * φ j k x) (xI n) = 0)
    (hB_loc : ∀ j k p, Sum.inr p ∉ I j → let li := (globalBoundaryEquiv NB).symm p
      B_op li.1 (fun x ↦ ω j x * φ j k x) (xB li.1 li.2) = 0) :
    let M := globalSystemMatrix (fun j k x ↦ ω j x * φ j k x) N_op B_op NB xI xB lam
    M = ∑ j : Fin J,
      (rowSubsetRestrict (I j))ᵀ * localSubdomainMatrix I M j * colBlockRestrict J K j := by
  intro M; refine domainDecomp_eq I M fun j r k hr ↦ ?_; cases r with
  | inl n => simp [M, globalSystemMatrix_def, hN_loc j k n hr]
  | inr p => simp [M, globalSystemMatrix_def, hB_loc j k p hr]
end DomainDecomp

/-! ### 4. Normal Equations, Additive Schwarz, and Condition Number Squaring -/

section NormalEquationsAndAS
/-- The normal-equation Gram matrix `A = Mᵀ * M`. -/
noncomputable def normalMatrix {m n : Type*} [Fintype m] (M : Matrix m n ℝ) : Matrix n n ℝ := Mᵀ * M
theorem normalMatrix_def {m n : Type*} [Fintype m] (M : Matrix m n ℝ) :
    normalMatrix M = Mᵀ * M := by rfl
/-- Local diagonal Gram block `A_j = W_j * (Mᵀ * M) * W_jᵀ`. -/
noncomputable def localGramBlock {ι m n : Type*} {k : ι → Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (W : ∀ j : ι, Matrix (k j) n ℝ) (j : ι) : Matrix (k j) (k j) ℝ :=
  W j * normalMatrix M * (W j)ᵀ
theorem localGramBlock_def {ι m n : Type*} {k : ι → Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (W : ∀ j : ι, Matrix (k j) n ℝ) (j : ι) :
    localGramBlock M W j = W j * normalMatrix M * (W j)ᵀ := by rfl
/-- Subdomain Gram identity: `W_j * (Mᵀ * M) * W_jᵀ = M_jᵀ * M_j`. -/
theorem localGramBlock_eq_local_transpose_mul {ι m n : Type*} [Fintype ι] [Fintype m]
    [Fintype n] {r k : ι → Type*} [∀ j, Fintype (r j)] [∀ j, DecidableEq (r j)]
    [∀ j, Fintype (k j)] [∀ j, DecidableEq (k j)] (M : Matrix m n ℝ)
    (V : ∀ j : ι, Matrix (r j) m ℝ) (W : ∀ j : ι, Matrix (k j) n ℝ)
    (M_loc : ∀ j : ι, Matrix (r j) (k j) ℝ) (hDecomp : M = ∑ i : ι, (V i)ᵀ * M_loc i * W i)
    (hW_diag : ∀ i : ι, W i * (W i)ᵀ = 1) (hW_off : ∀ i₁ i₂ : ι, i₁ ≠ i₂ → W i₁ * (W i₂)ᵀ = 0)
    (hV : ∀ i : ι, V i * (V i)ᵀ = 1) (j : ι) : localGramBlock M W j = (M_loc j)ᵀ * M_loc j := by
  classical
  have hMW : M * (W j)ᵀ = (V j)ᵀ * M_loc j := by
    rw [hDecomp, Matrix.sum_mul, Finset.sum_eq_single j]
    · simp only [Matrix.mul_assoc, hW_diag j, Matrix.mul_one]
    · intro i _ hij; simp only [Matrix.mul_assoc, hW_off i j hij, Matrix.mul_zero]
    · exact fun hm ↦ absurd (Finset.mem_univ _) hm
  calc localGramBlock M W j = (M * (W j)ᵀ)ᵀ * (M * (W j)ᵀ) := by
        simp only [localGramBlock_def, normalMatrix_def, Matrix.transpose_mul,
          Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = (M_loc j)ᵀ * (V j * (V j)ᵀ) * M_loc j := by
        rw [hMW]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = (M_loc j)ᵀ * M_loc j := by rw [hV j, Matrix.mul_one]
/-- Specialization of `localGramBlock_eq_local_transpose_mul` to `DomainDecomp`. -/
theorem localGramBlock_domainDecomp {row : Type*} [Fintype row] [DecidableEq row]
    {J K : ℕ} (I : Fin J → Finset row) (M : Matrix row (Fin (J * K)) ℝ)
    (hSupport : ∀ (j : Fin J) (r : row) (k : Fin K),
      r ∉ I j → M r (globalNeuronEquiv J K (j, k)) = 0) (j : Fin J) :
    localGramBlock M (colBlockRestrict J K) j =
      (localSubdomainMatrix I M j)ᵀ * localSubdomainMatrix I M j :=
  localGramBlock_eq_local_transpose_mul M (fun i ↦ rowSubsetRestrict (I i))
    (colBlockRestrict J K) (localSubdomainMatrix I M) (domainDecomp_eq I M hSupport)
    (fun i ↦ by simpa using colBlockRestrict_mul_transpose J K i i)
    (fun i₁ i₂ h ↦ by simpa [h] using colBlockRestrict_mul_transpose J K i₁ i₂)
    (fun i ↦ rowSubsetRestrict_mul_transpose (I i)) j
variable {ι n : Type*} [Fintype ι] {k : ι → Type*} [∀ j, Fintype (k j)] [∀ j, DecidableEq (k j)]
  (W : ∀ j : ι, Matrix (k j) n ℝ) (A : ∀ j : ι, Matrix (k j) (k j) ℝ)
/-- Conformable additive Schwarz preconditioner inverse `A_AS⁻¹ = ∑ j, W_jᵀ * A_j⁻¹ * W_j`
(correcting the transpose placement on `W_j` in §2.2). -/
noncomputable def asNormalPrecondInv : Matrix n n ℝ := ∑ j : ι, (W j)ᵀ * (A j)⁻¹ * W j
theorem asNormalPrecondInv_def : asNormalPrecondInv W A = ∑ j : ι, (W j)ᵀ * (A j)⁻¹ * W j := by rfl
/-- `asNormalPrecondInv` coincides with `Matrix.additiveSchwarzPrecondInv`. -/
theorem asNormalPrecondInv_eq_additiveSchwarzPrecondInv :
    asNormalPrecondInv W A = Matrix.additiveSchwarzPrecondInv W A := by
  rw [asNormalPrecondInv_def, Matrix.additiveSchwarzPrecondInv_def]
/-- The singular values of `Mᵀ * M` are the squares of the singular values of `M`. -/
theorem singularValues_transpose_mul_self {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (i : ℕ) :
    (Mᵀ * M).toEuclideanLin.singularValues i = (M.toEuclideanLin.singularValues i) ^ 2 := by
  classical
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ n) = Fintype.card n := finrank_euclideanSpace
  by_cases hi : Fintype.card n ≤ i
  · simp [LinearMap.singularValues_of_finrank_le _ (hdim ▸ hi)]
  · let G := Mᵀ * M; let b := M.toEuclideanLin.rightSingularBasis
    have hG_eq : G.toEuclideanLin = LinearMap.adjoint M.toEuclideanLin ∘ₗ M.toEuclideanLin := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        Matrix.conjTranspose_eq_transpose_of_trivial]
      simp [G, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    have heig (k : Fin (Module.finrank ℝ (EuclideanSpace ℝ n))) :
        (LinearMap.adjoint G.toEuclideanLin ∘ₗ G.toEuclideanLin) (b k) =
          (M.toEuclideanLin.singularValues k ^ 2) ^ 2 • b k := by
      have hadj : LinearMap.adjoint G.toEuclideanLin = G.toEuclideanLin := by
        rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
          Matrix.conjTranspose_eq_transpose_of_trivial,
          (show G.IsSymm by simp [G, Matrix.IsSymm, Matrix.transpose_mul]).eq]
      have hGk : G.toEuclideanLin (b k) = (M.toEuclideanLin.singularValues k ^ 2) • b k := by
        simpa [hG_eq, b] using M.toEuclideanLin.adjoint_comp_self_rightSingularBasis k
      rw [LinearMap.comp_apply, hadj, hGk, map_smul, hGk, smul_smul, ← sq]
    exact (sq_eq_sq₀ (G.toEuclideanLin.singularValues_nonneg i) (sq_nonneg _)).mp <| by
      simpa using G.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis b
        (fun _ _ h ↦ pow_le_pow_left₀ (sq_nonneg _)
          (M.toEuclideanLin.sq_singularValues_antitone h) 2) heig ⟨i, hdim ▸ lt_of_not_ge hi⟩
/-- Rank-relative condition number squaring under normal equations: `κ_r(Mᵀ M) = κ_r(M)²`. -/
theorem rankCondNumber_normalEq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) : (normalMatrix M).rankCondNumber = M.rankCondNumber ^ 2 := by
  have hrank : (Mᵀ * M).rank = M.rank := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.rank_conjTranspose_mul_self M
  rw [normalMatrix_def, Matrix.rankCondNumber_eq_div_singularValues,
    Matrix.rankCondNumber_eq_div_singularValues, hrank, singularValues_transpose_mul_self M 0,
    singularValues_transpose_mul_self M (M.rank - 1), div_pow]
/-- Square `ℓ₂` condition number squaring under normal equations: `κ₂(Mᵀ M) = κ₂(M)²`. -/
theorem l2CondNumber_normalEq {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) :
    (normalMatrix M).l2CondNumber = M.l2CondNumber ^ 2 := by
  by_cases hM : IsUnit M
  · have hMtM : IsUnit (Mᵀ * M) := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, Matrix.det_transpose]
      exact (M.isUnit_iff_isUnit_det.mp hM).mul (M.isUnit_iff_isUnit_det.mp hM)
    rw [normalMatrix_def, ← Matrix.rankCondNumber_eq_l2CondNumber_of_isUnit hMtM,
      ← Matrix.rankCondNumber_eq_l2CondNumber_of_isUnit hM]; exact rankCondNumber_normalEq M
  · have h0 : M.det = 0 := by_contra fun h ↦ hM (M.isUnit_iff_isUnit_det.mpr (Ne.isUnit h))
    simp [Matrix.l2CondNumber_eq_zero_of_det_eq_zero, normalMatrix_def, Matrix.det_mul, h0]
end NormalEquationsAndAS

/-! ### 5. σ-Rank-Revealing QR Factorization -/

section SigmaRRQR
/-- Splitting equivalence `(Fin r ⊕ Fin (n - r)) ≃ Fin n` for `r ≤ n`. -/
def rrqrSplitEquiv {n r : ℕ} (hr : r ≤ n) : Fin r ⊕ Fin (n - r) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr))
@[simp, grind =] theorem rrqrSplitEquiv_inl_val {n r : ℕ} (hr : r ≤ n) (i : Fin r) :
    (rrqrSplitEquiv hr (Sum.inl i) : ℕ) = i.1 := by simp [rrqrSplitEquiv]
@[simp, grind =] theorem rrqrSplitEquiv_inr_val {n r : ℕ} (hr : r ≤ n) (j : Fin (n - r)) :
    (rrqrSplitEquiv hr (Sum.inr j) : ℕ) = r + j.1 := by simp [rrqrSplitEquiv]
variable {m n r : ℕ} (hr : r ≤ n) (P : Matrix (Fin m) (Fin n) ℝ) (σ : ℝ)
  (π : Equiv.Perm (Fin n)) (Q : Matrix (Fin m) (Fin n) ℝ)
  (R₁₁ : Matrix (Fin r) (Fin r) ℝ) (R₁₂ : Matrix (Fin r) (Fin (n - r)) ℝ)
  (R₂₂ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ)
/-- Block upper-triangular matrix `[R₁₁  R₁₂; 0  R₂₂]` reindexed onto `Fin n`. -/
noncomputable def rrqrUpperBlock : Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.fromBlocks R₁₁ R₁₂ 0 R₂₂).submatrix (rrqrSplitEquiv hr).symm (rrqrSplitEquiv hr).symm
theorem rrqrUpperBlock_def : rrqrUpperBlock hr R₁₁ R₁₂ R₂₂ =
    (Matrix.fromBlocks R₁₁ R₁₂ 0 R₂₂).submatrix
      (rrqrSplitEquiv hr).symm (rrqrSplitEquiv hr).symm := by rfl
/-- `σ`-rank-revealing QR factorization predicate: `P Π = Q [R₁₁  R₁₂; 0  R₂₂]` with
`Q.IsUnitaryCols`, `R₁₁` upper triangular & invertible, `R₂₂` upper triangular, `‖R₂₂‖ ≤ σ`. -/
def IsSigmaRRQR : Prop := Q.IsUnitaryCols ∧ R₁₁.IsUpperTriangular ∧ IsUnit R₁₁ ∧
  R₂₂.IsUpperTriangular ∧ ‖R₂₂‖ ≤ σ ∧ P * π.permMatrix ℝ = Q * rrqrUpperBlock hr R₁₁ R₁₂ R₂₂
@[simp, grind =] theorem isSigmaRRQR_iff : IsSigmaRRQR hr P σ π Q R₁₁ R₁₂ R₂₂ ↔
    Q.IsUnitaryCols ∧ R₁₁.IsUpperTriangular ∧ IsUnit R₁₁ ∧ R₂₂.IsUpperTriangular ∧
      ‖R₂₂‖ ≤ σ ∧ P * π.permMatrix ℝ = Q * rrqrUpperBlock hr R₁₁ R₁₂ R₂₂ := Iff.rfl
/-- Constructive existence of a `σ`-RRQR factorization for any `m × n` real matrix (`n ≤ m`)
and threshold `σ ≥ 0` (at rank `r = P.rank`, with `R₂₂ = 0`). -/
theorem exists_sigmaRRQR {m n : ℕ} (hnm : n ≤ m) (P : Matrix (Fin m) (Fin n) ℝ)
    {σ : ℝ} (hσ : 0 ≤ σ) : ∃ (π : Equiv.Perm (Fin n)) (Q : Matrix (Fin m) (Fin n) ℝ)
      (R₁₁ : Matrix (Fin P.rank) (Fin P.rank) ℝ) (R₁₂ : Matrix (Fin P.rank) (Fin (n - P.rank)) ℝ)
      (R₂₂ : Matrix (Fin (n - P.rank)) (Fin (n - P.rank)) ℝ),
      IsSigmaRRQR (P.rank_le_card_width.trans_eq (Fintype.card_fin n)) P σ π Q R₁₁ R₁₂ R₂₂ := by
  classical
  obtain ⟨Q₀, hQ₀, R₀, π, hR₀_trap, hR₀_zero, _, hR₁₁_unit₀, hP_eq⟩ :=
    Matrix.exists_cpqr_factorization P
  have htrap := Matrix.isUpperTrapezoidal_iff.mp hR₀_trap
  let r := P.rank; have hr : r ≤ n := P.rank_le_card_width.trans_eq (Fintype.card_fin n)
  let e := rrqrSplitEquiv hr
  let Q := Q₀.submatrix id (Fin.castLE hnm); let R := R₀.submatrix (Fin.castLE hnm) id
  let R₁₁ := R.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)
  let R₁₂ := R.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr)
  let R₂₂ := R.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)
  have hQ_orth : Qᵀ * Q = 1 := by
    ext a b; simpa [Q, Matrix.mul_apply, Matrix.one_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using
      congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hQ₀)
        (Fin.castLE hnm a)) (Fin.castLE hnm b)
  have hQ : Q.IsUnitaryCols := by
    rwa [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hQR_eq : Q * R = Q₀ * R₀ := by
    ext i j; simp only [Matrix.mul_apply, Q, R, Matrix.submatrix_apply, id_eq]
    rw [(Finset.sum_image (s := Finset.univ) (f := fun t ↦ Q₀ i t * R₀ t j)
      fun _ _ _ _ hxy ↦ Fin.castLE_injective hnm hxy).symm]
    exact Finset.sum_subset (Finset.subset_univ _) fun t _ ht ↦ by
      have hnt : n ≤ t.1 := by_contra fun hlt ↦
        ht (Finset.mem_image.mpr ⟨⟨t.1, Nat.lt_of_not_ge hlt⟩, Finset.mem_univ _, rfl⟩)
      rw [htrap t j (lt_of_lt_of_le j.2 hnt), mul_zero]
  have hR_upper : R.IsUpperTriangular := fun i j hij ↦ htrap (Fin.castLE hnm i) j hij
  have hR_block : R = rrqrUpperBlock hr R₁₁ R₁₂ R₂₂ := by
    ext a b; simp only [rrqrUpperBlock_def, Matrix.submatrix_apply]
    rcases hx : e.symm a with i | i <;> rcases hy : e.symm b with j | j
    · simp [R₁₁, e.symm_apply_eq.mp hx, e.symm_apply_eq.mp hy]
    · simp [R₁₂, e.symm_apply_eq.mp hx, e.symm_apply_eq.mp hy]
    · rw [e.symm_apply_eq.mp hx, e.symm_apply_eq.mp hy]
      simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      exact hR_upper (by change (e (Sum.inl j) : ℕ) < _; simp [e]; omega)
    · simp [R₂₂, e.symm_apply_eq.mp hx, e.symm_apply_eq.mp hy]
  have hR₁₁_tri : R₁₁.IsUpperTriangular :=
    fun i j hij ↦ hR_upper (by change (e (Sum.inl j) : ℕ) < _; simpa [e] using hij)
  have hR₂₂_zero : R₂₂ = 0 := by
    ext a b; exact hR₀_zero (Fin.castLE hnm (e (Sum.inr a))) (by simp [e, r]) (e (Sum.inr b))
  have hR₁₁_eq : R₁₁ = R₀.submatrix (Fin.castLE P.rank_le_height) (Fin.castLE P.rank_le_width) := by
    ext a b; rfl
  refine ⟨π, Q, R₁₁, R₁₂, R₂₂, hQ, hR₁₁_tri, hR₁₁_eq ▸ hR₁₁_unit₀,
    hR₂₂_zero ▸ fun _ _ _ ↦ rfl, by simpa [hR₂₂_zero] using hσ, ?_⟩
  calc P * π.permMatrix ℝ = Q₀ * R₀ * ((π.permMatrix ℝ)ᴴ * π.permMatrix ℝ) := by
        rw [hP_eq, Matrix.mul_assoc]
    _ = Q * rrqrUpperBlock hr R₁₁ R₁₂ R₂₂ := by
        rw [Matrix.conjTranspose_permMatrix_mul, Matrix.mul_one, ← hQR_eq, hR_block]
end SigmaRRQR

/-! ### 6. Section 4.1 PDE Exact Solutions, Hard Constraints, and Window Partitions -/

section Section4Examples
variable {d J K : ℕ} (ψMult : EuclideanSpace ℝ (Fin d) → ℝ)
  (ω : Fin J → EuclideanSpace ℝ (Fin d) → ℝ) (φ : Fin J → Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
  (a : Fin J → Fin K → ℝ) (x : EuclideanSpace ℝ (Fin d))
/-- Hard-constraint ansatz `ũ(x, a) = ψ_mult(x) * û(x, a)`. -/
noncomputable def constrainedAnsatz : ℝ := ψMult x * elmAnsatz ω φ a x
theorem constrainedAnsatz_eq_elmFeatureCombination : constrainedAnsatz ψMult ω φ a x =
    elmFeatureCombination (fun j k y ↦ ψMult y * (ω j y * φ j k y)) a x := by
  simp only [constrainedAnsatz, elmAnsatz_eq_elmFeatureCombination, elmFeatureCombination_def,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
@[simp, grind =] theorem constrainedAnsatz_eq_zero_of_multiplier_eq_zero
    {x : EuclideanSpace ℝ (Fin d)} (hx : ψMult x = 0) :
    constrainedAnsatz ψMult ω φ a x = 0 := by simp [constrainedAnsatz, hx]
/-- Hard-constraint multiplier for `[0, 1]²`. -/
noncomputable def laplacianBoundaryMultiplier (ωn : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.tanh (ωn * x 0) * Real.tanh (ωn * (1 - x 0)) *
    Real.tanh (ωn * x 1) * Real.tanh (ωn * (1 - x 1))
theorem laplacianBoundaryMultiplier_eq_zero_on_boundary (ωn : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x 0 = 0 ∨ x 0 = 1 ∨ x 1 = 0 ∨ x 1 = 1) :
    laplacianBoundaryMultiplier ωn x = 0 := by
  rcases hx with h | h | h | h <;> simp [laplacianBoundaryMultiplier, h]
private lemma hasDerivAt_dampedCos (δ ω A φ s : ℝ) :
    HasDerivAt (fun r ↦ Real.exp (-δ * r) * (2 * A * Real.cos (φ + ω * r)))
      (Real.exp (-δ * s) * (-δ * (2 * A * Real.cos (φ + ω * s)) -
        ω * (2 * A * Real.sin (φ + ω * s)))) s := by
  have h1 : HasDerivAt (fun r ↦ Real.exp (-δ * r)) (Real.exp (-δ * s) * (-δ)) s := by
    simpa using ((hasDerivAt_id s).const_mul (-δ)).exp
  have h2 : HasDerivAt (fun r ↦ 2 * A * Real.cos (φ + ω * r))
      (2 * A * (-Real.sin (φ + ω * s) * ω)) s := by
    simpa using (((hasDerivAt_const s φ).fun_add ((hasDerivAt_id s).const_mul ω)).cos).const_mul _
  convert h1.mul h2 using 1; ring
/-- Under-damped 1D harmonic oscillator ODE: `m u''(t) + μ u'(t) + k u(t) = 0`. -/
theorem harmonicOscillator_ode {m μ k A φ : ℝ} (hm : m ≠ 0) (t : ℝ) :
    let δ := μ / (2 * m); let ω := Real.sqrt (k / m - δ ^ 2); δ ^ 2 ≤ k / m →
    let u : ℝ → ℝ := fun s ↦ Real.exp (-δ * s) * (2 * A * Real.cos (φ + ω * s))
    m * deriv (deriv u) t + μ * deriv u t + k * u t = 0 := by
  intro δ ω hle u
  have hd2 : HasDerivAt (deriv u) (Real.exp (-δ * t) * ((δ ^ 2 - ω ^ 2) *
      (2 * A * Real.cos (φ + ω * t)) + 2 * δ * ω * (2 * A * Real.sin (φ + ω * t)))) t := by
    rw [show deriv u = _ from funext fun r ↦ (hasDerivAt_dampedCos δ ω A φ r).deriv]
    have h1 : HasDerivAt (fun r ↦ Real.exp (-δ * r)) (Real.exp (-δ * t) * (-δ)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-δ)).exp
    have hl := (hasDerivAt_const t φ).fun_add ((hasDerivAt_id t).const_mul ω)
    have h2 : HasDerivAt (fun r ↦ -δ * (2 * A * Real.cos (φ + ω * r)) -
        ω * (2 * A * Real.sin (φ + ω * r))) (-δ * (2 * A * (-Real.sin (φ + ω * t) * ω)) -
          ω * (2 * A * (Real.cos (φ + ω * t) * ω))) t := by
      simpa using ((hl.cos.const_mul (2 * A)).const_mul (-δ)).fun_sub
        ((hl.sin.const_mul (2 * A)).const_mul ω)
    convert h1.mul h2 using 1; ring
  rw [hd2.deriv, (hasDerivAt_dampedCos δ ω A φ t).deriv,
    show ω ^ 2 = k / m - δ ^ 2 from Real.sq_sqrt (sub_nonneg.mpr hle)]
  simp only [u, δ]; field_simp; ring
/-- Exact initial-value solution for the under-damped 1D harmonic oscillator. -/
theorem harmonicOscillator_exact_sol {m μ k : ℝ} (hm : 0 < m) (hμ : 0 ≤ μ) (hk : 0 ≤ k)
    (hunder : μ / (2 * m) < Real.sqrt (k / m)) :
    let δ := μ / (2 * m); let ω := Real.sqrt ((Real.sqrt (k / m)) ^ 2 - δ ^ 2); ∃ A φ : ℝ,
      let u : ℝ → ℝ := fun t ↦ Real.exp (-δ * t) * (2 * A * Real.cos (φ + ω * t))
      u 0 = 1 ∧ deriv u 0 = 0 ∧ ∀ t : ℝ, m * deriv (deriv u) t + μ * deriv u t + k * u t = 0 := by
  intro δ ω; have hkm : (Real.sqrt (k / m)) ^ 2 = k / m := Real.sq_sqrt (div_nonneg hk hm.le)
  have hδ : δ ^ 2 < (Real.sqrt (k / m)) ^ 2 :=
    sq_lt_sq' (by linarith [div_nonneg hμ (by positivity : (0 : ℝ) ≤ 2 * m)]) hunder
  have hω : 0 < ω := Real.sqrt_pos.mpr (sub_pos.mpr hδ)
  let φ := -Real.arctan (δ / ω); let A := (2 * Real.cos φ)⁻¹
  have hc : 0 < Real.cos φ := by simpa [φ, Real.cos_neg] using Real.cos_arctan_pos (δ / ω)
  have h1 : 2 * A * Real.cos φ = 1 := by dsimp [A]; field_simp [hc.ne']
  have h2 : 2 * A * Real.sin φ = -(δ / ω) := by
    have hs : Real.sqrt (1 + (δ / ω) ^ 2) ≠ 0 := by positivity
    simp [A, φ, Real.sin_neg, Real.cos_neg, Real.sin_arctan, Real.cos_arctan]; field_simp [hs]
  refine ⟨A, φ, by simpa using h1, ?_, fun t ↦ by
    simpa [ω, hkm] using harmonicOscillator_ode hm.ne' t (hkm ▸ hδ.le)⟩
  rw [(hasDerivAt_dampedCos δ ω A φ 0).deriv]
  simp only [mul_zero, Real.exp_zero, one_mul, add_zero, h1, h2]; field_simp [hω.ne']; ring
/-- Exact solution of the 2D multi-scale Laplacian problem (`-Δu = f` on `[0,1]²`). -/
noncomputable def multiscaleLaplacianSol (n : ℕ) (ω : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, Real.sin (ω i * Real.pi * x 0) * Real.sin (ω i * Real.pi * x 1)
/-- Multi-scale source term `f(x₁, x₂)` for the 2D Laplacian benchmark. -/
noncomputable def multiscaleLaplacianRhs (n : ℕ) (ω : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ := (2 / (n : ℝ)) * ∑ i : Fin n,
  (ω i * Real.pi) ^ 2 * Real.sin (ω i * Real.pi * x 0) * Real.sin (ω i * Real.pi * x 1)
private lemma deriv_deriv_sum_sin (n : ℕ) (c a : Fin n → ℝ) (y : ℝ) :
    deriv (fun s ↦ deriv (fun t ↦ (1 / (n : ℝ)) * ∑ i : Fin n, c i * Real.sin (a i * t)) s) y =
      -(1 / (n : ℝ)) * ∑ i : Fin n, a i ^ 2 * c i * Real.sin (a i * y) := by
  have h1 (s : ℝ) : HasDerivAt (fun t ↦ (1 / (n : ℝ)) * ∑ i : Fin n, c i * Real.sin (a i * t))
      ((1 / (n : ℝ)) * ∑ i : Fin n, c i * (a i * Real.cos (a i * s))) s :=
    (HasDerivAt.fun_sum fun i _ ↦ by
      simpa [mul_comm] using (((hasDerivAt_id s).const_mul (a i)).sin).const_mul _).const_mul _
  have h2 : HasDerivAt (fun s ↦ (1 / (n : ℝ)) * ∑ i : Fin n, c i * (a i * Real.cos (a i * s)))
      ((1 / (n : ℝ)) * ∑ i : Fin n, c i * -(a i * (Real.sin (a i * y) * a i))) y :=
    (HasDerivAt.fun_sum fun i _ ↦ by
      simpa using ((((hasDerivAt_id y).const_mul (a i)).cos).const_mul _).const_mul _).const_mul _
  rw [show deriv (fun t ↦ (1 / (n : ℝ)) * ∑ i : Fin n, c i * Real.sin (a i * t)) = _ from
    funext fun s ↦ (h1 s).deriv, h2.deriv]
  simp only [Finset.mul_sum, neg_mul, mul_neg, Finset.sum_neg_distrib]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
/-- The 2D multi-scale function satisfies `-Δ u = f`. -/
theorem multiscaleLaplacian_pde (n : ℕ) (ω : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    -(deriv (fun s ↦ deriv (fun t ↦ multiscaleLaplacianSol n ω (WithLp.toLp 2 ![t, x 1])) s)
        (x 0) +
      deriv (fun s ↦ deriv (fun t ↦ multiscaleLaplacianSol n ω (WithLp.toLp 2 ![x 0, t])) s)
        (x 1)) = multiscaleLaplacianRhs n ω x := by
  rw [show (fun t ↦ multiscaleLaplacianSol n ω (WithLp.toLp 2 ![t, x 1])) =
      fun t ↦ (1 / (n : ℝ)) * ∑ i : Fin n,
        Real.sin (ω i * Real.pi * x 1) * Real.sin (ω i * Real.pi * t) from
      funext fun t ↦ by simp [multiscaleLaplacianSol, mul_comm], deriv_deriv_sum_sin,
    show (fun t ↦ multiscaleLaplacianSol n ω (WithLp.toLp 2 ![x 0, t])) =
      fun t ↦ (1 / (n : ℝ)) * ∑ i : Fin n,
        Real.sin (ω i * Real.pi * x 0) * Real.sin (ω i * Real.pi * t) from
      funext fun t ↦ by simp [multiscaleLaplacianSol], deriv_deriv_sum_sin, multiscaleLaplacianRhs]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring
/-- The 2D multi-scale solution vanishes on `∂([0, 1]²)` for integer frequencies. -/
theorem multiscaleLaplacian_boundary_zero (n : ℕ) {ω : Fin n → ℝ}
    (hω : ∀ i : Fin n, ∃ k : ℕ, ω i = (k : ℝ)) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x 0 = 0 ∨ x 0 = 1 ∨ x 1 = 0 ∨ x 1 = 1) : multiscaleLaplacianSol n ω x = 0 := by
  simp only [multiscaleLaplacianSol, mul_eq_zero]; right; refine Finset.sum_eq_zero fun i _ ↦ ?_
  obtain ⟨k, hk⟩ := hω i; rcases hx with h | h | h | h <;> simp [h, hk, Real.sin_nat_mul_pi]
/-- Partition-of-unity normalization `ω_j = ω̂_j / ∑_i ω̂_i` (`eq:used_window_function_nd`). -/
noncomputable def normalizeWindowFunctions {J : ℕ} {α : Type*} (ωHat : Fin J → α → ℝ)
    (j : Fin J) (x : α) : ℝ := ωHat j x / ∑ i : Fin J, ωHat i x
theorem sum_normalizeWindowFunctions {J : ℕ} {α : Type*} (ωHat : Fin J → α → ℝ) {x : α}
    (hx : ∑ i : Fin J, ωHat i x ≠ 0) : ∑ j : Fin J, normalizeWindowFunctions ωHat j x = 1 := by
  simp only [normalizeWindowFunctions, ← Finset.sum_div, div_self hx]
theorem normalizeWindowFunctions_mem_Icc {J : ℕ} {α : Type*} (ωHat : Fin J → α → ℝ) {x : α}
    (hnonneg : ∀ j, 0 ≤ ωHat j x) (hpos : 0 < ∑ i : Fin J, ωHat i x) (j : Fin J) :
    0 ≤ normalizeWindowFunctions ωHat j x ∧ normalizeWindowFunctions ωHat j x ≤ 1 :=
  ⟨div_nonneg (hnonneg j) hpos.le,
    (div_le_one hpos).mpr (Finset.single_le_sum (fun i _ ↦ hnonneg i) (Finset.mem_univ j))⟩
end Section4Examples

/-! ### 7. Concrete Non-Vacuity Domain-Decomposition and RRQR Witness -/

section NonVacuityWitness
/-- Concrete `J = 2, K = 1, N_I = 2, N_B = 1` domain-decomposed ELM & `σ`-RRQR witness. -/
theorem domainDecomp_elm_nonvacuity_witness :
    let d := 1; let J := 2; let K := 1; let L := 1; let NI := 2
    let NB : Fin L → ℕ := fun _ ↦ 1; let lam : Fin L → ℝ := fun _ ↦ 1
    let ω : Fin J → EuclideanSpace ℝ (Fin d) → ℝ := fun j x ↦ if j.1 = 0 then 1 - x 0 else x 0
    let φ : Fin J → Fin K → EuclideanSpace ℝ (Fin d) → ℝ := fun _ _ _ ↦ 1
    let ψ : Fin J → Fin K → (EuclideanSpace ℝ (Fin d) → ℝ) := fun j k x ↦ ω j x * φ j k x
    let N_op := (LinearMap.id : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] _)
    let B_op : Fin L → (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] _ := fun _ ↦ LinearMap.id
    let xI : Fin NI → EuclideanSpace ℝ (Fin d) := fun n ↦ WithLp.toLp 2 ![if n.1 = 0 then 0 else 1]
    let xB : ∀ l : Fin L, Fin (NB l) → EuclideanSpace ℝ (Fin d) := fun _ _ ↦ WithLp.toLp 2 ![0]
    let f : EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ 1; let g : Fin L → _ → ℝ := fun _ _ ↦ 1
    let M := globalSystemMatrix ψ N_op B_op NB xI xB lam; let h := globalRhs f g NB xI xB lam
    let a : Fin J → Fin K → ℝ := fun _ _ ↦ 1
    let I : Fin J → Finset (Fin NI ⊕ Fin (∑ l : Fin L, NB l)) := fun j ↦
      if j.1 = 0 then {Sum.inl 0, Sum.inr (globalBoundaryEquiv NB ⟨0, 0⟩)} else {Sum.inl 1}
    let rowEquiv : Fin (NI + ∑ l : Fin L, NB l) ≃ Fin NI ⊕ Fin (∑ l : Fin L, NB l) :=
      finSumFinEquiv.symm
    let P := M.submatrix rowEquiv id
    elmLoss ψ N_op B_op f g NB xI xB lam a = ‖M.toEuclideanLin (paramVec a) - h‖ ^ 2 ∧
    M.IsLeastSquaresSol h (paramVec a) ∧ (M = ∑ j : Fin J,
      (rowSubsetRestrict (I j))ᵀ * localSubdomainMatrix I M j * colBlockRestrict J K j) ∧
    (∀ j : Fin J, localGramBlock M (colBlockRestrict J K) j =
      (localSubdomainMatrix I M j)ᵀ * localSubdomainMatrix I M j) ∧
    ((normalMatrix M).rankCondNumber = M.rankCondNumber ^ 2) ∧
    (∃ (π : Equiv.Perm (Fin (J * K))) (Q : Matrix (Fin (NI + ∑ l : Fin L, NB l)) (Fin (J * K)) ℝ)
        (R₁₁ : Matrix (Fin P.rank) (Fin P.rank) ℝ)
        (R₁₂ : Matrix (Fin P.rank) (Fin (J * K - P.rank)) ℝ)
        (R₂₂ : Matrix (Fin (J * K - P.rank)) (Fin (J * K - P.rank)) ℝ),
      IsSigmaRRQR (P.rank_le_card_width.trans_eq (Fintype.card_fin _)) P 0 π Q R₁₁ R₁₂ R₂₂) := by
  intro d J K L NI NB lam ω φ ψ N_op B_op xI xB f g M h a I rowEquiv P
  have hlam : ∀ l : Fin L, 0 ≤ lam l := fun _ ↦ zero_le_one
  have hSupp : ∀ j r k, r ∉ I j → M r (globalNeuronEquiv J K (j, k)) = 0 := by
    intro j r k hr; dsimp only [J, K] at j k; fin_cases k; rcases r with n | p
    · dsimp only [NI] at n; fin_cases j <;> fin_cases n
      · exact False.elim (hr (by simp [I]))
      · simp [M, globalSystemMatrix_def, interiorMatrix_apply, ψ, ω, φ, xI, N_op]
      · simp [M, globalSystemMatrix_def, interiorMatrix_apply, ψ, ω, φ, xI, N_op]
      · exact False.elim (hr (by simp [I]))
    · obtain ⟨⟨l, i⟩, rfl⟩ := (globalBoundaryEquiv NB).surjective p
      dsimp only [L] at l; fin_cases l; dsimp only [NB] at i; fin_cases i; fin_cases j
      · exact False.elim (hr (by simp [I]))
      · simp [M, globalSystemMatrix_def, boundaryMatrix_apply, ψ, ω, φ, xB, B_op]
  have hLS : M.IsLeastSquaresSol h (paramVec a) := by
    rw [isLeastSquaresSol_iff_elmLoss_min ψ N_op B_op f g NB xI xB lam hlam a]; intro b
    rw [show elmLoss ψ N_op B_op f g NB xI xB lam a = 0 by
      dsimp only [J, K, L, NI]; simp [elmLoss_def, elmFeatureCombination_def, Fin.sum_univ_two,
        ψ, ω, φ, xI, xB, N_op, B_op, f, g, a, NB]]
    exact add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (Finset.sum_nonneg fun l _ ↦ mul_nonneg (div_nonneg (hlam l) (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  exact ⟨elmLoss_eq_global_ls ψ N_op B_op f g NB xI xB lam hlam a, hLS,
    domainDecomp_eq I M hSupp, localGramBlock_domainDecomp I M hSupp, rankCondNumber_normalEq M,
    exists_sigmaRRQR (by decide) P le_rfl⟩
end NonVacuityWitness

end Papers.arxiv_2506_17626
