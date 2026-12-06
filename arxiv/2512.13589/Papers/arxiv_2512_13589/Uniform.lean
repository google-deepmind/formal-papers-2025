module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ignacio Huerta, Pablo Monzón, "Reciprocal
   relationship between detectability and observability in a non-uniform setting",
   arXiv:2512.13589v1, https://arxiv.org/abs/2512.13589. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_13589.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Instances.Matrix

/-!
# Uniform Controllability, Uniform Observability, and Kalman Gramians

Formalization of Section 2 of Ignacio Huerta and Pablo Monzón, *"Reciprocal relationship between
detectability and observability in a non-uniform setting"* (`arXiv:2512.13589v1`,
`JDE-observability.tex`), proved under standard Lean axioms:
Kalman Gramian characterizations of controllability and observability, the uniform bounded growth
equivalence (`[HMR, Lemma 6]`), the uniform complete controllability triad,
adjoint/dual identities and uniform duality theorems, the uniform complete observability triad,
and the
`Fin 1` counterexample separating Kalman's complete observability from total observability
(`JDE-observability.tex:243, 256, 637`).

## Main declarations

* `posDef_controllabilityGramianK_iff_W`, `isControllableAt_iff_exists_posDef_W`,
  `isControllableAt_iff_exists_posDef_K`, `isCompletelyControllable_iff_forall_exists_posDef_W`,
  `isCompletelyControllable_iff_forall_exists_posDef_K`: controllability characterizations.
* `posDef_observabilityGramianN_iff_M`, `isObservableOn_iff_posDef_M`,
  `isObservableOn_iff_posDef_N`, `isCompletelyObservable_iff_forall_exists_posDef_M`,
  `isCompletelyObservable_iff_forall_exists_posDef_N`,
  `isTotallyObservable_iff_forall_lt_posDef_M`, `isTotallyObservable_iff_forall_lt_posDef_N`:
  observability Gramian characterizations.
* `isTotallyObservable_implies_isCompletelyObservable`, `isUCO_implies_isCompletelyObservable`,
  `halfSineOutput`, `halfSineOutput_def`, `halfSineOutput_apply`, `continuous_halfSineOutput`,
  `isUCO_zero_halfSineOutput`, `isCompletelyObservable_zero_halfSineOutput`,
  `not_isTotallyObservable_zero_halfSineOutput`: complete vs. total observability separation.
* `hasKalmanCondition_iff_hasUniformBoundedGrowth`,
  `hasKalmanCondition_of_hasUCCBoundW_of_hasUCCBoundK`,
  `hasUCCBoundK_of_hasUCCBoundW_of_hasKalmanCondition`,
  `hasUCCBoundW_of_hasUCCBoundK_of_hasKalmanCondition`, `prop2_ucc_kalman_triad`:
  Kalman condition, uniform bounded growth, and uniform complete controllability triad.
* `prop_adjuntoydual`, `hasKalmanCondition_adjoint`, `hasKalmanCondition_dual`,
  `hasUCOBoundM_iff_adjoint_hasUCCBoundW`, `hasUCOBoundN_iff_adjoint_hasUCCBoundK`,
  `isUCO_iff_adjoint_isUCC`, `hasUCOBoundM_iff_dual_hasUCCBoundK`,
  `hasUCOBoundN_iff_dual_hasUCCBoundW`, `isUCO_iff_dual_isUCC`,
  `hasKalmanCondition_of_hasUCOBoundM_of_hasUCOBoundN`,
  `hasUCOBoundN_of_hasUCOBoundM_of_hasKalmanCondition`,
  `hasUCOBoundM_of_hasUCOBoundN_of_hasKalmanCondition`, `thm_p2l3obs`:
  adjoint/dual identities, uniform duality, and uniform complete observability triad.
-/

public section
namespace Papers.arxiv_2512_13589
open Set MeasureTheory intervalIntegral Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder Real RealInnerProductSpace

local notation "Mat[" m "," n "]" => Matrix m n ℝ
local notation "EucS[" n "]" => EuclideanSpace ℝ n
local notation "Iₙ" => (1 : Matrix _ _ ℝ)
local notation "Euc[" M "]" => Matrix.toEuclideanCLM (𝕜 := ℝ) M
local notation "Loew[" lo "," G "," hi "]" => ((lo) • Iₙ ≤ (G) ∧ (G) ≤ (hi) • Iₙ)
local notation "Φ[" A "," t "," s "]" => transitionMatrix A t s
local notation "W[" A "," B "," a "," b "]" => controllabilityGramianW A B a b
local notation "K[" A "," B "," a "," b "]" => controllabilityGramianK A B a b
local notation "M[" A "," C "," a "," b "]" => observabilityGramianM A C a b
local notation "N[" A "," C "," a "," b "]" => observabilityGramianN A C a b
local notation "sol[" A "," B "," t "," t₀ "," x "," u "]" => stateSolution A B t t₀ x u

section Helpers
private noncomputable def evalLeftRightCLM {n : Type*} [Fintype n] (P Q : Mat[n,n])
    (x : EucS[n]) : Mat[n,n] →L[ℝ] EucS[n] :=
  LinearMap.toContinuousLinearMap
    ⟨⟨fun X ↦ eucApply (P * X * Q) x, fun _ _ ↦ by simp [Matrix.mul_add, Matrix.add_mul]⟩,
      fun _ _ ↦ by simp only [Matrix.mul_smul, Matrix.smul_mul, eucApply_smul_left]; rfl⟩
private theorem gramianW_int {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    {A : ℝ → Mat[n,n]} (hA : Continuous A) {B : ℝ → Mat[n,p]} (hB : Continuous B) (c a b : ℝ) :
    IntervalIntegrable (fun s ↦ Φ[A,c,s] * B s * (B s)ᵀ * Φ[A,c,s]ᵀ) volume a b :=
  have hΦ : Continuous (fun s ↦ Φ[A,c,s]) :=
    (continuous_transitionMatrix hA).comp (continuous_const.prodMk continuous_id)
  (((hΦ.matrix_mul hB).matrix_mul hB.matrix_transpose).matrix_mul
    hΦ.matrix_transpose).intervalIntegrable a b
private theorem vecMul_injective_of_mul_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {P Q : Mat[n,n]} (hPQ : P * Q = 1) : Function.Injective P.vecMul := fun x y hxy ↦ by
  dsimp only at hxy
  calc x = x ᵥ* P ᵥ* Q := by rw [Matrix.vecMul_vecMul, hPQ, Matrix.vecMul_one]
    _ = y ᵥ* P ᵥ* Q := by rw [hxy]
    _ = y := by rw [Matrix.vecMul_vecMul, hPQ, Matrix.vecMul_one]
private theorem mulVec_injective_of_mul_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {P Q : Mat[n,n]} (hQP : Q * P = 1) : Function.Injective P.mulVec := fun x y hxy ↦ by
  calc x = Q *ᵥ (P *ᵥ x) := by rw [Matrix.mulVec_mulVec, hQP, Matrix.one_mulVec]
    _ = Q *ᵥ (P *ᵥ y) := by rw [hxy]
    _ = y := by rw [Matrix.mulVec_mulVec, hQP, Matrix.one_mulVec]
private theorem posDef_mul_conj_iff {n : Type*} [Fintype n] [DecidableEq n]
    {P Q M : Mat[n,n]} (hPQ : P * Q = 1) (hQP : Q * P = 1) : (P * M * Pᵀ).PosDef ↔ M.PosDef := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.mul_mul_conjTranspose_same h (vecMul_injective_of_mul_eq_one hPQ)⟩
  have hQ := Matrix.PosDef.mul_mul_conjTranspose_same h (vecMul_injective_of_mul_eq_one hQP)
  have heq : Q * (P * M * Pᵀ) * Qᴴ = M := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, show Q * (P * M * Pᵀ) * Qᵀ =
      (Q * P) * M * (Q * P)ᵀ by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc],
      hQP, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  exact heq ▸ hQ
private theorem posDef_transpose_mul_iff {n : Type*} [Fintype n] [DecidableEq n]
    {P Q M : Mat[n,n]} (hPQ : P * Q = 1) (hQP : Q * P = 1) : (Pᵀ * M * P).PosDef ↔ M.PosDef := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.conjTranspose_mul_mul_same h (mulVec_injective_of_mul_eq_one hQP)⟩
  have hQ := Matrix.PosDef.conjTranspose_mul_mul_same h (mulVec_injective_of_mul_eq_one hPQ)
  have heq : Qᴴ * (Pᵀ * M * P) * Q = M := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, show Qᵀ * (Pᵀ * M * P) * Q =
      (P * Q)ᵀ * M * (P * Q) by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc],
      hPQ, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  exact heq ▸ hQ
private theorem isSymm_conj_mul {n : Type*} [Fintype n] {P M : Mat[n,n]} (hM : M.IsSymm) :
    (P * M * Pᵀ).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hM.eq, Matrix.mul_assoc]
private theorem inner_conj_mul {n : Type*} [Fintype n] [DecidableEq n] (P M : Mat[n,n])
    (v : EucS[n]) : ⟪v, Euc[P * M * Pᵀ] v⟫ = ⟪eucApply Pᵀ v, Euc[M] (eucApply Pᵀ v)⟫ := by
  rw [toEuclideanCLM_apply_eq_eucApply, Matrix.mul_assoc, eucApply_mul, real_inner_comm,
    inner_eucApply_transpose, real_inner_comm, eucApply_mul, toEuclideanCLM_apply_eq_eucApply]
private theorem inner_nonneg_of_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {M : Mat[n,n]} (hM : M.IsSymm) (hpsd : 0 ≤ M) (v : EucS[n]) : 0 ≤ ⟪v, Euc[M] v⟫ := by
  simpa using (smul_one_le_iff_forall_inner hM 0).mp (by simpa using hpsd) v
private theorem smul_one_le_conj_of_bound {n : Type*} [Fintype n] [DecidableEq n]
    {P Q M : Mat[n,n]} (hM : M.IsSymm) {c K₀ : ℝ} (hc : 0 ≤ c) (hK : 0 < K₀)
    (hlo : c • Iₙ ≤ M) (hPQ : P * Q = 1) (hQn : ‖Q‖ ≤ K₀) : (c / K₀ ^ 2) • Iₙ ≤ P * M * Pᵀ := by
  rw [smul_one_le_iff_forall_inner (isSymm_conj_mul hM)]; intro v
  have hv_le : ‖v‖ ≤ K₀ * ‖eucApply Pᵀ v‖ := by
    calc ‖v‖ = ‖eucApply Qᵀ (eucApply Pᵀ v)‖ := by
          rw [← eucApply_mul, ← Matrix.transpose_mul, hPQ, Matrix.transpose_one, eucApply_one]
      _ ≤ ‖Q‖ * ‖eucApply Pᵀ v‖ := (norm_eucApply_le Qᵀ _).trans_eq (by rw [norm_transpose])
      _ ≤ K₀ * ‖eucApply Pᵀ v‖ := mul_le_mul_of_nonneg_right hQn (norm_nonneg _)
  have hdiv : ‖v‖ ^ 2 / K₀ ^ 2 ≤ ‖eucApply Pᵀ v‖ ^ 2 := (div_le_iff₀' (pow_pos hK 2)).mpr <|
    (pow_le_pow_left₀ (norm_nonneg _) hv_le 2).trans_eq (mul_pow _ _ _)
  rw [inner_conj_mul]
  calc c / K₀ ^ 2 * ‖v‖ ^ 2 = c * (‖v‖ ^ 2 / K₀ ^ 2) := by ring
    _ ≤ c * ‖eucApply Pᵀ v‖ ^ 2 := mul_le_mul_of_nonneg_left hdiv hc
    _ ≤ ⟪eucApply Pᵀ v, Euc[M] (eucApply Pᵀ v)⟫ :=
        (smul_one_le_iff_forall_inner hM c).mp hlo (eucApply Pᵀ v)
private theorem conj_le_smul_one_of_bound {n : Type*} [Fintype n] [DecidableEq n]
    {P M : Mat[n,n]} (hM : M.IsSymm) {d K₀ : ℝ} (hd : 0 ≤ d) (hhi : M ≤ d • Iₙ)
    (hPn : ‖P‖ ≤ K₀) : P * M * Pᵀ ≤ (d * K₀ ^ 2) • Iₙ := by
  rw [le_smul_one_iff_forall_inner (isSymm_conj_mul hM)]; intro v
  have hPT : ‖eucApply Pᵀ v‖ ≤ K₀ * ‖v‖ := (norm_eucApply_le Pᵀ v).trans
    ((norm_transpose P).symm ▸ mul_le_mul_of_nonneg_right hPn (norm_nonneg _))
  have hsq : ‖eucApply Pᵀ v‖ ^ 2 ≤ K₀ ^ 2 * ‖v‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) hPT 2).trans_eq (mul_pow _ _ _)
  rw [inner_conj_mul]
  calc ⟪eucApply Pᵀ v, Euc[M] (eucApply Pᵀ v)⟫ ≤ d * ‖eucApply Pᵀ v‖ ^ 2 :=
        (le_smul_one_iff_forall_inner hM d).mp hhi (eucApply Pᵀ v)
    _ ≤ d * K₀ ^ 2 * ‖v‖ ^ 2 := (mul_le_mul_of_nonneg_left hsq hd).trans_eq (by ring)
private theorem norm_le_sqrt_div_of_conj_loewner {n : Type*} [Fintype n] [DecidableEq n]
    {P M N : Mat[n,n]} (hM : M.IsSymm) (hN : N.IsSymm) {c d : ℝ} (hc : 0 < c) (hd : 0 ≤ d)
    (hconj : P * M * Pᵀ = N) (hlo : c • Iₙ ≤ M) (hhi : N ≤ d • Iₙ) : ‖P‖ ≤ Real.sqrt (d / c) := by
  rw [← norm_transpose P, ← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ ?_
  have h1 := (smul_one_le_iff_forall_inner hM c).mp hlo (eucApply Pᵀ v)
  have h2 := (le_smul_one_iff_forall_inner hN d).mp hhi v
  rw [← inner_conj_mul, hconj] at h1
  have hsq : ‖eucApply Pᵀ v‖ ^ 2 ≤ (d / c) * ‖v‖ ^ 2 :=
    ((le_div_iff₀' hc).mpr (h1.trans h2)).trans_eq (by ring)
  have hrt : ‖eucApply Pᵀ v‖ ≤ Real.sqrt (d / c) * ‖v‖ :=
    (Real.sqrt_sq (norm_nonneg _)).symm.trans_le <| (Real.sqrt_le_sqrt hsq).trans_eq <| by
      rw [Real.sqrt_mul (div_nonneg hd hc.le), Real.sqrt_sq (norm_nonneg _)]
  simpa [toEuclideanCLM_apply_eq_eucApply] using hrt
private theorem forall_eq_zero_of_intervalIntegral_sq_eq_zero {m : Type*} [Fintype m]
    {a b : ℝ} (hab : a < b) {f : ℝ → EucS[m]} (hf : ContinuousOn f (Icc a b))
    (hint : ∫ s in a..b, ‖f s‖ ^ 2 = 0) : ∀ s ∈ Icc a b, f s = 0 := fun s hs ↦ by
  by_contra hfs
  have hpos : 0 < ∫ r in a..b, ‖f r‖ ^ 2 := intervalIntegral.integral_pos hab
    (hf.norm.pow 2) (fun _ _ ↦ sq_nonneg _) ⟨s, hs, sq_pos_of_pos (norm_pos_iff.mpr hfs)⟩
  linarith
end Helpers

section KalmanControllability
variable {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
variable {A : ℝ → Mat[n,n]} (hA : Continuous A) {B : ℝ → Mat[n,p]} (hB : Continuous B)
include hA hB

/-- Positive definiteness equivalence between $K(a, b)$ and $W(a, b)$. -/
theorem posDef_controllabilityGramianK_iff_W (a b : ℝ) :
    (K[A,B,a,b]).PosDef ↔ (W[A,B,a,b]).PosDef := by
  rw [controllabilityGramianK_eq_mul_W hA hB a b]
  exact posDef_mul_conj_iff (transitionMatrix_mul_swap hA b a) (transitionMatrix_mul_swap hA a b)

/-- Controllability at $t_0$ holds iff $W(t_0, t_f)$ is positive definite for some $t_f > t_0$. -/
theorem isControllableAt_iff_exists_posDef_W (t₀ : ℝ) :
    IsControllableAt A B t₀ ↔ ∃ t_f > t₀, (W[A,B,t₀,t_f]).PosDef := by
  rw [isControllableAt_iff]
  refine ⟨fun hCtrl ↦ ?_, fun ⟨t_f, htf, hW⟩ x₀ ↦ ?_⟩
  · by_contra hno
    by_cases hn : IsEmpty n
    · refine hno ⟨t₀ + 1, by linarith, ?_⟩
      rw [posDef_iff_forall_inner_pos (isSymm_controllabilityGramianW hA hB t₀ (t₀ + 1))]
      exact fun v hv ↦ absurd (Subsingleton.eq_zero v) hv
    · have : Nonempty n := not_isEmpty_iff.mp hn
      let t_k : ℕ → ℝ := fun k ↦ t₀ + (k + 1 : ℝ)
      let S : ℕ → Set EucS[n] := fun k ↦
        Metric.sphere (0 : EucS[n]) 1 ∩ {v | ⟪v, Euc[W[A,B,t₀,t_k k]] v⟫ = 0}
      have hS_anti : ∀ k, S (k + 1) ⊆ S k := fun k v ⟨hv1, hv0⟩ ↦ ⟨hv1, by
        have hk0 : t₀ ≤ t_k k := by dsimp [t_k]; linarith
        have hk1 : t_k k ≤ t_k (k + 1) := by dsimp [t_k]; push_cast; linarith
        have hlo := inner_nonneg_of_posSemidef (isSymm_controllabilityGramianW hA hB t₀ (t_k k))
          (posSemidef_controllabilityGramianW hA hB hk0) v
        have hsub := (smul_one_le_iff_forall_inner
          ((isSymm_controllabilityGramianW hA hB t₀ (t_k (k + 1))).sub
            (isSymm_controllabilityGramianW hA hB t₀ (t_k k))) 0).mp
          (by simpa [Matrix.le_iff] using controllabilityGramianW_mono_right hA hB t₀ hk1) v
        simp only [zero_mul, map_sub, sub_apply, inner_sub_right, sub_nonneg] at hsub
        change ⟪v, Euc[W[A,B,t₀,t_k (k + 1)]] v⟫ = 0 at hv0
        change ⟪v, Euc[W[A,B,t₀,t_k k]] v⟫ = 0; linarith⟩
      have hS_ne : ∀ k, (S k).Nonempty := fun k ↦ by
        have hnot : ¬ (W[A,B,t₀,t_k k]).PosDef := fun hpos ↦
          hno ⟨t_k k, by dsimp [t_k]; linarith, hpos⟩
        rw [posDef_iff_forall_inner_pos (isSymm_controllabilityGramianW hA hB t₀ (t_k k))] at hnot
        push Not at hnot; obtain ⟨w, hw0, hwle⟩ := hnot
        have hwge := inner_nonneg_of_posSemidef (isSymm_controllabilityGramianW hA hB t₀ (t_k k))
          (posSemidef_controllabilityGramianW hA hB (by dsimp [t_k]; linarith)) w
        refine ⟨‖w‖⁻¹ • w, mem_sphere_zero_iff_norm.mpr
          (by simp [norm_smul, inv_mul_cancel₀ (norm_pos_iff.mpr hw0).ne']),
          by simp [map_smul, inner_smul_left, inner_smul_right, le_antisymm hwle hwge]⟩
      have hS_closed : ∀ k, IsClosed (S k) := fun k ↦ (Metric.isClosed_sphere).inter
        (isClosed_eq (Continuous.inner continuous_id (ContinuousLinearMap.continuous _))
          continuous_const)
      have hS_compact : IsCompact (S 0) :=
        (isCompact_sphere (0 : EucS[n]) 1).of_isClosed_subset (hS_closed 0) inter_subset_left
      obtain ⟨v, hv⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
        S hS_anti hS_ne hS_compact hS_closed
      have hv1 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp (mem_iInter.mp hv 0).1
      obtain ⟨s, hs, u, hu_cont, hsol⟩ := (isStateControllableAt_iff _ _ _ _).mp (hCtrl v)
      rw [stateSolution_def] at hsol
      have hΦs : Continuous (fun τ ↦ Φ[A,s,τ]) :=
        (continuous_transitionMatrix hA).comp (continuous_const.prodMk continuous_id)
      have hf_cont : ContinuousOn (fun τ ↦ eucApply (Φ[A,s,τ] * B τ) (u τ)) (Icc t₀ s) :=
        continuous_eucApply.comp_continuousOn ((hΦs.matrix_mul hB).continuousOn.prodMk hu_cont)
      have hf_int : IntervalIntegrable (fun τ ↦ eucApply (Φ[A,s,τ] * B τ) (u τ)) volume t₀ s :=
        hf_cont.intervalIntegrable_of_Icc hs.le
      have hL : Euc[Φ[A,t₀,s]] (eucApply Φ[A,s,t₀] v +
          ∫ τ in t₀..s, eucApply (Φ[A,s,τ] * B τ) (u τ)) = 0 := by rw [hsol, map_zero]
      rw [map_add, ← (Euc[Φ[A,t₀,s]]).intervalIntegral_comp_comm hf_int,
        toEuclideanCLM_apply_eq_eucApply, ← eucApply_mul, transitionMatrix_mul_swap hA t₀ s,
        eucApply_one] at hL
      have hinner_eq : ⟪v, v + ∫ τ in t₀..s, Euc[Φ[A,t₀,s]]
          (eucApply (Φ[A,s,τ] * B τ) (u τ))⟫ = 0 := by rw [hL, inner_zero_right]
      have hg_int : IntervalIntegrable
          (fun τ ↦ Euc[Φ[A,t₀,s]] (eucApply (Φ[A,s,τ] * B τ) (u τ))) volume t₀ s :=
        ((Euc[Φ[A,t₀,s]]).continuous.comp_continuousOn hf_cont).intervalIntegrable_of_Icc hs.le
      have hcomm := (innerSL ℝ v).intervalIntegral_comp_comm hg_int
      simp only [innerSL_apply_apply] at hcomm
      rw [inner_add_right, real_inner_self_eq_norm_sq, ← hcomm] at hinner_eq
      obtain ⟨k, hk⟩ := exists_nat_ge (s - t₀)
      have hv_gram : ∫ τ in t₀..(t_k k), ‖eucApply ((B τ)ᵀ * Φ[A,t₀,τ]ᵀ) v‖ ^ 2 = 0 := by
        rw [← inner_controllabilityGramianW hA hB t₀ (t_k k) v]; exact (mem_iInter.mp hv k).2
      have hΦt₀ : Continuous (fun τ ↦ Φ[A,t₀,τ]) :=
        (continuous_transitionMatrix hA).comp (continuous_const.prodMk continuous_id)
      have hker_zero : ∀ τ ∈ Icc t₀ (t_k k), eucApply ((B τ)ᵀ * Φ[A,t₀,τ]ᵀ) v = 0 :=
        forall_eq_zero_of_intervalIntegral_sq_eq_zero (by dsimp [t_k]; linarith : t₀ < t_k k)
          (continuous_eucApply.comp (((hB.matrix_transpose).matrix_mul
            (hΦt₀.matrix_transpose)).prodMk continuous_const)).continuousOn hv_gram
      have hint_zero : ∫ τ in t₀..s,
          ⟪v, Euc[Φ[A,t₀,s]] (eucApply (Φ[A,s,τ] * B τ) (u τ))⟫ = 0 := by
        refine (integral_congr fun τ hτ ↦ ?_).trans intervalIntegral.integral_zero
        rw [uIcc_of_le hs.le] at hτ
        simp only [toEuclideanCLM_apply_eq_eucApply, ← eucApply_mul, ← Matrix.mul_assoc,
          transitionMatrix_mul_transitionMatrix hA t₀ s τ]
        rw [real_inner_comm, inner_eucApply_transpose, Matrix.transpose_mul,
          hker_zero τ ⟨hτ.1, hτ.2.trans (by dsimp [t_k]; linarith)⟩, inner_zero_right]
      rw [hint_zero, add_zero, hv1, one_pow] at hinner_eq; exact one_ne_zero hinner_eq
  · rw [isStateControllableAt_iff]
    let W := W[A,B,t₀,t_f]
    let u : ℝ → EucS[p] := fun s ↦ -eucApply ((B s)ᵀ * Φ[A,t₀,s]ᵀ * W⁻¹) x₀
    have hΦ : Continuous (fun s ↦ Φ[A,t₀,s]) :=
      (continuous_transitionMatrix hA).comp (continuous_const.prodMk continuous_id)
    have hu_cont : Continuous u := (continuous_eucApply.comp
      ((((hB.matrix_transpose).matrix_mul (hΦ.matrix_transpose)).matrix_mul
        continuous_const).prodMk continuous_const)).neg
    refine ⟨t_f, htf, u, hu_cont.continuousOn, ?_⟩
    rw [stateSolution_def]
    let L := evalLeftRightCLM Φ[A,t_f,t₀] W⁻¹ x₀
    have hint_eq : ∫ τ in t₀..t_f, eucApply (Φ[A,t_f,τ] * B τ) (u τ) =
        -eucApply (Φ[A,t_f,t₀] * W * W⁻¹) x₀ := by
      calc ∫ τ in t₀..t_f, eucApply (Φ[A,t_f,τ] * B τ) (u τ)
          = ∫ τ in t₀..t_f, -(L (Φ[A,t₀,τ] * B τ * (B τ)ᵀ * Φ[A,t₀,τ]ᵀ)) := by
              refine integral_congr fun τ _ ↦ ?_
              dsimp only [u, L, evalLeftRightCLM, ContinuousLinearMap.coe_mk',
                LinearMap.coe_mk, AddHom.coe_mk]
              rw [eucApply_neg_right, ← eucApply_mul,
                ← transitionMatrix_mul_transitionMatrix hA t_f t₀ τ]
              congr 1; congr 1; simp only [Matrix.mul_assoc]
        _ = -(L (∫ τ in t₀..t_f, Φ[A,t₀,τ] * B τ * (B τ)ᵀ * Φ[A,t₀,τ]ᵀ)) := by
              rw [intervalIntegral.integral_neg,
                L.intervalIntegral_comp_comm (gramianW_int hA hB t₀ t₀ t_f)]
        _ = -eucApply (Φ[A,t_f,t₀] * W * W⁻¹) x₀ := by
              simp [L, evalLeftRightCLM, W, controllabilityGramianW_def]
    have hW_inv : W * W⁻¹ = 1 := Matrix.mul_nonsing_inv W hW.det_pos.ne'.isUnit
    rw [hint_eq, Matrix.mul_assoc, hW_inv, Matrix.mul_one, add_neg_cancel]

/-- Controllability at $t_0$ holds iff $K(t_0, t_f)$ is positive definite for some $t_f > t_0$. -/
theorem isControllableAt_iff_exists_posDef_K (t₀ : ℝ) :
    IsControllableAt A B t₀ ↔ ∃ t_f > t₀, (K[A,B,t₀,t_f]).PosDef :=
  (isControllableAt_iff_exists_posDef_W hA hB t₀).trans <| exists_congr fun t_f ↦
    and_congr_right fun _ ↦ (posDef_controllabilityGramianK_iff_W hA hB t₀ t_f).symm

/-- Complete controllability holds iff $W(t_0, t_f) > 0$ for some $t_f > t_0$ at every $t_0$. -/
theorem isCompletelyControllable_iff_forall_exists_posDef_W :
    IsCompletelyControllable A B ↔ ∀ t₀, ∃ t_f > t₀, (W[A,B,t₀,t_f]).PosDef :=
  (isCompletelyControllable_iff _ _).trans <|
    forall_congr' fun t₀ ↦ isControllableAt_iff_exists_posDef_W hA hB t₀

/-- Complete controllability holds iff $K(t_0, t_f) > 0$ for some $t_f > t_0$ at every $t_0$. -/
theorem isCompletelyControllable_iff_forall_exists_posDef_K :
    IsCompletelyControllable A B ↔ ∀ t₀, ∃ t_f > t₀, (K[A,B,t₀,t_f]).PosDef :=
  (isCompletelyControllable_iff _ _).trans <|
    forall_congr' fun t₀ ↦ isControllableAt_iff_exists_posDef_K hA hB t₀
end KalmanControllability

section KalmanObservability
variable {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]

/-- Total observability implies complete observability. -/
theorem isTotallyObservable_implies_isCompletelyObservable {m : Type*}
    (A : ℝ → Mat[n,n]) (B : ℝ → Mat[n,p]) (C : ℝ → Mat[m,n]) :
    IsTotallyObservable A B C → IsCompletelyObservable A B C := by
  rw [isTotallyObservable_iff, isCompletelyObservable_iff]
  exact fun h t₀ ↦ ⟨t₀ + 1, by linarith, h t₀ (t₀ + 1) (by linarith)⟩

section WithContAC
variable {m : Type*} [Fintype m]
variable {A : ℝ → Mat[n,n]} (hA : Continuous A) (B : ℝ → Mat[n,p])
variable {C : ℝ → Mat[m,n]} (hC : Continuous C)
include hA hC

/-- Positive definiteness equivalence between $N(a, b)$ and $M(a, b)$. -/
theorem posDef_observabilityGramianN_iff_M (a b : ℝ) :
    (N[A,C,a,b]).PosDef ↔ (M[A,C,a,b]).PosDef := by
  rw [observabilityGramianN_eq_mul_M hA hC a b]
  exact posDef_transpose_mul_iff
    (transitionMatrix_mul_swap hA a b) (transitionMatrix_mul_swap hA b a)

/-- Observability on $[t_0, t_f]$ ($t_0 < t_f$) holds iff $M(t_0, t_f)$ is positive definite. -/
theorem isObservableOn_iff_posDef_M {t₀ t_f : ℝ} (ht : t₀ < t_f) :
    IsObservableOn A B C t₀ t_f ↔ (M[A,C,t₀,t_f]).PosDef := by
  rw [isObservableOn_iff_forall_Icc_eq_zero,
    posDef_iff_forall_inner_pos (isSymm_observabilityGramianM hA hC t₀ t_f)]
  have hΦ : Continuous (fun r ↦ Φ[A,r,t₀]) :=
    (continuous_transitionMatrix hA).comp (continuous_id.prodMk continuous_const)
  refine ⟨fun h v hv ↦ ?_, fun h v hv ↦ ?_⟩
  · by_contra hle
    have hge : 0 ≤ ⟪v, Euc[M[A,C,t₀,t_f]] v⟫ := by
      rw [inner_observabilityGramianM hA hC t₀ t_f v]
      exact intervalIntegral.integral_nonneg ht.le fun _ _ ↦ sq_nonneg _
    have heq : ∫ r in t₀..t_f, ‖eucApply (C r * Φ[A,r,t₀]) v‖ ^ 2 = 0 := by
      rw [← inner_observabilityGramianM hA hC t₀ t_f v]; exact le_antisymm (not_lt.mp hle) hge
    exact hv (h v (forall_eq_zero_of_intervalIntegral_sq_eq_zero ht
      (continuous_eucApply.comp ((hC.matrix_mul hΦ).prodMk continuous_const)).continuousOn heq))
  · by_contra hv0
    have hpos := h v hv0
    rw [inner_observabilityGramianM hA hC t₀ t_f v] at hpos
    have hzero : ∫ r in t₀..t_f, ‖eucApply (C r * Φ[A,r,t₀]) v‖ ^ 2 = 0 :=
      (integral_congr fun r hr ↦ by
        rw [uIcc_of_le ht.le] at hr; simp [hv r hr]).trans intervalIntegral.integral_zero
    linarith

/-- Observability on $[t_0, t_f]$ ($t_0 < t_f$) holds iff $N(t_0, t_f)$ is positive definite. -/
theorem isObservableOn_iff_posDef_N {t₀ t_f : ℝ} (ht : t₀ < t_f) :
    IsObservableOn A B C t₀ t_f ↔ (N[A,C,t₀,t_f]).PosDef :=
  (isObservableOn_iff_posDef_M hA B hC ht).trans
    (posDef_observabilityGramianN_iff_M hA hC t₀ t_f).symm
/-- Complete observability holds iff $M(t_0, t_f) > 0$ for some $t_f > t_0$ at every $t_0$. -/
theorem isCompletelyObservable_iff_forall_exists_posDef_M :
    IsCompletelyObservable A B C ↔ ∀ t₀, ∃ t_f > t₀, (M[A,C,t₀,t_f]).PosDef :=
  (isCompletelyObservable_iff _ _ _).trans <| forall_congr' fun _ ↦ exists_congr fun _ ↦
    ⟨fun ⟨ht, h⟩ ↦ ⟨ht, (isObservableOn_iff_posDef_M hA B hC ht).mp h⟩,
     fun ⟨ht, h⟩ ↦ ⟨ht, (isObservableOn_iff_posDef_M hA B hC ht).mpr h⟩⟩
/-- Complete observability holds iff $N(t_0, t_f) > 0$ for some $t_f > t_0$ at every $t_0$. -/
theorem isCompletelyObservable_iff_forall_exists_posDef_N :
    IsCompletelyObservable A B C ↔ ∀ t₀, ∃ t_f > t₀, (N[A,C,t₀,t_f]).PosDef :=
  (isCompletelyObservable_iff _ _ _).trans <| forall_congr' fun _ ↦ exists_congr fun _ ↦
    ⟨fun ⟨ht, h⟩ ↦ ⟨ht, (isObservableOn_iff_posDef_N hA B hC ht).mp h⟩,
     fun ⟨ht, h⟩ ↦ ⟨ht, (isObservableOn_iff_posDef_N hA B hC ht).mpr h⟩⟩
/-- Total observability holds iff $M(t_0, t_f)$ is positive definite for all $t_0 < t_f$. -/
theorem isTotallyObservable_iff_forall_lt_posDef_M :
    IsTotallyObservable A B C ↔ ∀ t₀ t_f, t₀ < t_f → (M[A,C,t₀,t_f]).PosDef :=
  (isTotallyObservable_iff _ _ _).trans <|
    forall₃_congr fun _ _ ht ↦ isObservableOn_iff_posDef_M hA B hC ht
/-- Total observability holds iff $N(t_0, t_f)$ is positive definite for all $t_0 < t_f$. -/
theorem isTotallyObservable_iff_forall_lt_posDef_N :
    IsTotallyObservable A B C ↔ ∀ t₀ t_f, t₀ < t_f → (N[A,C,t₀,t_f]).PosDef :=
  (isTotallyObservable_iff _ _ _).trans <|
    forall₃_congr fun _ _ ht ↦ isObservableOn_iff_posDef_N hA B hC ht
/-- Uniform complete observability implies complete observability. -/
theorem isUCO_implies_isCompletelyObservable :
    IsUCO A C → IsCompletelyObservable A B C := by
  rw [isUCO_iff, isCompletelyObservable_iff_forall_exists_posDef_M hA B hC]
  rintro ⟨σ, hσ, hM, _⟩ t₀
  rw [hasUCOBoundM_iff] at hM; obtain ⟨c, d, hc, _, hlo⟩ := hM
  have hsymm := isSymm_observabilityGramianM hA hC t₀ (t₀ + σ)
  refine ⟨t₀ + σ, by linarith, (posDef_iff_forall_inner_pos hsymm).mpr fun v hv ↦ ?_⟩
  exact lt_of_lt_of_le (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hv)))
    ((smul_one_le_iff_forall_inner hsymm c).mp (hlo t₀).1 v)
end WithContAC
end KalmanObservability

section CompleteVsTotalCounterexample
/-- One-dimensional half-rectified sine output matrix $C(t) = [\max(0, \sin t)]$. -/
@[nolint defsWithUnderscore]
noncomputable def halfSineOutput (t : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ max 0 (Real.sin t)
/-- Definitional expansion of `halfSineOutput`. -/
theorem halfSineOutput_def :
    halfSineOutput = fun t ↦ Matrix.of fun _ _ : Fin 1 ↦ max 0 (Real.sin t) := by rfl
/-- Entrywise evaluation of `halfSineOutput`. -/
@[simp] theorem halfSineOutput_apply (t : ℝ) (i j : Fin 1) :
    halfSineOutput t i j = max 0 (Real.sin t) := by rfl
/-- Continuity of `halfSineOutput`. -/
theorem continuous_halfSineOutput : Continuous halfSineOutput := by
  rw [halfSineOutput_def]
  exact continuous_matrix fun _ _ ↦ continuous_const.max Real.continuous_sin
private theorem transitionMatrix_zero (t s : ℝ) :
    Φ[(fun _ : ℝ ↦ (0 : Mat[Fin 1,Fin 1])),t,s] = 1 := by
  have hd : ∀ τ, HasDerivAt (fun _ : ℝ ↦ (1 : Mat[Fin 1,Fin 1]))
      ((0 : Mat[Fin 1,Fin 1]) * 1) τ := fun τ ↦ by
    simpa only [zero_mul] using hasDerivAt_const τ (1 : Mat[Fin 1,Fin 1])
  simpa only [mul_one] using (eq_transitionMatrix_mul continuous_const hd t s).symm
/-- The 1D zero-plant system with output `halfSineOutput` is uniformly completely observable. -/
theorem isUCO_zero_halfSineOutput :
    IsUCO (fun _ : ℝ ↦ (0 : Mat[Fin 1,Fin 1])) halfSineOutput := by
  let A₀ : ℝ → Mat[Fin 1,Fin 1] := fun _ ↦ 0
  have hA₀ : Continuous A₀ := continuous_const
  have hC₀ : Continuous halfSineOutput := continuous_halfSineOutput
  let f : ℝ → ℝ := fun s ↦ (max 0 (Real.sin s)) ^ 2
  have hf_cont : Continuous f := (continuous_const.max Real.continuous_sin).pow 2
  have hf_per : Function.Periodic f (2 * π) := fun s ↦ by simp [f, Real.sin_add_two_pi]
  let c₀ : ℝ := ∫ s in (0 : ℝ)..(2 * π), f s
  have hc₀_pos : 0 < c₀ := intervalIntegral.integral_pos Real.two_pi_pos hf_cont.continuousOn
    (fun _ _ ↦ sq_nonneg _) ⟨π / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩,
      by simp [f, Real.sin_pi_div_two]⟩
  have hf_le : ∀ s, f s ≤ 1 := fun s ↦ by
    have h1 : max 0 (Real.sin s) ≤ 1 := max_le zero_le_one (Real.sin_le_one s)
    simpa [f, sq] using mul_le_mul h1 h1 (le_max_left _ _) zero_le_one
  have hM_eq : ∀ r : ℝ, ∀ v : EucS[Fin 1], ‖v‖ = 1 →
      ⟪v, Euc[M[A₀,halfSineOutput,r,r + 2 * π]] v⟫ = c₀ := fun r v hv ↦ by
    rw [inner_observabilityGramianM hA₀ hC₀ r (r + 2 * π) v]
    have hv0 : (v 0) ^ 2 = 1 := by
      have hsq : ‖v‖ ^ 2 = (v 0) ^ 2 := by simp [EuclideanSpace.norm_sq_eq]
      rw [← hsq, hv, one_pow]
    have hint_eq : ∫ s in r..(r + 2 * π),
        ‖eucApply (halfSineOutput s * Φ[A₀,s,r]) v‖ ^ 2 = ∫ s in r..(r + 2 * π), f s := by
      refine integral_congr fun s _ ↦ ?_
      rw [transitionMatrix_zero s r, Matrix.mul_one]
      have hnorm : ‖eucApply (halfSineOutput s) v‖ ^ 2 = (max 0 (Real.sin s) * v 0) ^ 2 := by
        simp [EuclideanSpace.norm_sq_eq, Matrix.mulVec, dotProduct, mul_pow, sq_abs]
      rw [hnorm, mul_pow, hv0, mul_one]
    rw [hint_eq, hf_per.intervalIntegral_add_eq r 0, zero_add]
  have hM_bound : HasUCOBoundM A₀ halfSineOutput (2 * π) := by
    rw [hasUCOBoundM_iff]; refine ⟨c₀, 2 * π, hc₀_pos, Real.two_pi_pos, fun r ↦ ?_⟩
    have hsymm := isSymm_observabilityGramianM hA₀ hC₀ r (r + 2 * π)
    refine ⟨(smul_one_le_iff_forall_norm_eq_one hsymm c₀).mpr fun v hv ↦ by rw [hM_eq r v hv],
      (le_smul_one_iff_forall_norm_eq_one hsymm (2 * π)).mpr fun v hv ↦ ?_⟩
    rw [hM_eq r v hv]
    simpa using intervalIntegral.integral_mono_on Real.two_pi_pos.le
      (hf_cont.intervalIntegrable (μ := volume) _ _)
      (continuous_const.intervalIntegrable (μ := volume) _ _) fun s _ ↦ hf_le s
  have hN_bound : HasUCOBoundN A₀ halfSineOutput (2 * π) := by
    rw [hasUCOBoundN_iff]; obtain ⟨c, d, hc, hd, hb⟩ := (hasUCOBoundM_iff _ _ _).mp hM_bound
    refine ⟨c, d, hc, hd, fun r ↦ ?_⟩
    have hNM : N[A₀,halfSineOutput,r,r + 2 * π] = M[A₀,halfSineOutput,r,r + 2 * π] := by
      rw [observabilityGramianN_eq_mul_M hA₀ hC₀, transitionMatrix_zero,
        Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    exact hNM ▸ hb r
  rw [isUCO_iff]; exact ⟨2 * π, Real.two_pi_pos, hM_bound, hN_bound⟩
/-- The 1D zero-plant system with output `halfSineOutput` is completely observable. -/
theorem isCompletelyObservable_zero_halfSineOutput {p : Type*} [Fintype p]
    (B : ℝ → Mat[Fin 1,p]) :
    IsCompletelyObservable (fun _ : ℝ ↦ (0 : Mat[Fin 1,Fin 1])) B halfSineOutput :=
  isUCO_implies_isCompletelyObservable (A := fun _ ↦ 0) continuous_const B
    continuous_halfSineOutput isUCO_zero_halfSineOutput
/-- The 1D zero-plant system with output `halfSineOutput` fails total observability on
$[\pi, 2\pi]$. -/
theorem not_isTotallyObservable_zero_halfSineOutput {p : Type*} [Fintype p]
    (B : ℝ → Mat[Fin 1,p]) :
    ¬ IsTotallyObservable (fun _ : ℝ ↦ (0 : Mat[Fin 1,Fin 1])) B halfSineOutput := by
  rw [isTotallyObservable_iff]; push Not
  refine ⟨π, 2 * π, by linarith [Real.pi_pos], ?_⟩
  rw [isObservableOn_iff_forall_Icc_eq_zero]; push Not
  refine ⟨EuclideanSpace.single 0 1, fun r hr ↦ ?_, ?_⟩
  · have hsin : Real.sin r ≤ 0 := by
      have h1 : Real.sin (r - π + π) = -Real.sin (r - π) := Real.sin_add_pi (r - π)
      rw [sub_add_cancel] at h1; rw [h1, neg_nonpos]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hr.1]) (by linarith [hr.2])
    have hC0 : halfSineOutput r = 0 := by ext i j; simp [max_eq_left hsin]
    rw [hC0, Matrix.zero_mul, eucApply_zero_left]
  · intro h0; have h1 := congrFun (congrArg WithLp.ofLp h0) 0; simp at h1
end CompleteVsTotalCounterexample

section KalmanBoundedGrowthAndTriad
variable {n p : Type*} [Fintype n] [DecidableEq n]

private theorem hasUniformBoundedGrowth_of_step_bound {A : ℝ → Mat[n,n]} (hA : Continuous A)
    {σ M₀ : ℝ} (hσ : 0 < σ) (hM : 1 < M₀) (hstep : ∀ t s, |t - s| ≤ σ → ‖Φ[A,t,s]‖ ≤ M₀) :
    HasUniformBoundedGrowth A := by
  have hM_nonneg : 0 ≤ M₀ := by linarith
  have hpow : ∀ k : ℕ, ∀ t s : ℝ, |t - s| ≤ (k + 1 : ℝ) * σ → ‖Φ[A,t,s]‖ ≤ M₀ ^ (k + 1) := by
    intro k; induction k with
    | zero => intro t s hts; simpa using hstep t s (by simpa using hts)
    | succ k ih =>
      intro t s hts
      by_cases h1 : |t - s| ≤ σ
      · exact (hstep t s h1).trans (le_self_pow₀ hM.le (Nat.succ_ne_zero _))
      · have hgt : σ < |t - s| := not_le.mp h1
        let u : ℝ := if s ≤ t then s + σ else s - σ
        have hus : |u - s| ≤ σ := by by_cases hst : s ≤ t <;> simp [u, hst, abs_of_pos hσ]
        have htu : |t - u| ≤ (k + 1 : ℝ) * σ := by
          by_cases hst : s ≤ t
          · have := abs_of_nonneg (sub_nonneg.mpr hst)
            simp only [u, hst, ↓reduceIte, abs_of_pos (by linarith : 0 < t - (s + σ))]
            push_cast at hts ⊢; linarith
          · have := abs_of_neg (sub_neg.mpr (not_le.mp hst))
            simp only [u, hst, ↓reduceIte, abs_of_neg (by linarith : t - (s - σ) < 0)]
            push_cast at hts ⊢; linarith
        calc ‖Φ[A,t,s]‖ = ‖Φ[A,t,u] * Φ[A,u,s]‖ := by
              rw [transitionMatrix_mul_transitionMatrix hA t u s]
          _ ≤ ‖Φ[A,t,u]‖ * ‖Φ[A,u,s]‖ := norm_mul_le _ _
          _ ≤ M₀ ^ (k + 1) * M₀ := mul_le_mul (ih t u htu) (hstep u s hus)
              (norm_nonneg _) (pow_nonneg hM_nonneg _)
          _ = M₀ ^ (k + 1 + 1) := by ring
  let β : ℝ := Real.log M₀ / σ
  have hβ : 0 < β := div_pos (Real.log_pos hM) hσ
  rw [hasUniformBoundedGrowth_iff]; refine ⟨M₀, β, hM, hβ, fun t s ↦ ?_⟩
  let k : ℕ := Nat.floor (|t - s| / σ)
  have hk_le : (k : ℝ) ≤ |t - s| / σ := Nat.floor_le (div_nonneg (abs_nonneg _) hσ.le)
  have hts_le : |t - s| ≤ (k + 1 : ℝ) * σ := ((div_lt_iff₀ hσ).mp (Nat.lt_floor_add_one _)).le
  have hexp_le : M₀ ^ k ≤ Real.exp (β * |t - s|) := by
    rw [← Real.rpow_natCast M₀ k, Real.rpow_def_of_pos (by linarith)]
    refine Real.exp_le_exp.mpr ?_
    calc Real.log M₀ * (k : ℝ) = (Real.log M₀ / σ) * ((k : ℝ) * σ) := by field_simp [hσ.ne']
      _ ≤ β * |t - s| := mul_le_mul_of_nonneg_left ((le_div_iff₀ hσ).mp hk_le) hβ.le
  calc ‖Φ[A,t,s]‖ ≤ M₀ ^ (k + 1) := hpow k t s hts_le
    _ = M₀ * M₀ ^ k := by ring
    _ ≤ M₀ * Real.exp (β * |t - s|) := mul_le_mul_of_nonneg_left hexp_le hM_nonneg

/-- Equivalence between the Kalman condition and uniform bounded growth. -/
theorem hasKalmanCondition_iff_hasUniformBoundedGrowth {A : ℝ → Mat[n,n]} (hA : Continuous A) :
    HasKalmanCondition A ↔ HasUniformBoundedGrowth A := by
  refine ⟨fun hK ↦ ?_, fun hBG ↦ ?_⟩
  · rw [hasKalmanCondition_iff] at hK; obtain ⟨α, _, hMBB, hbound⟩ := hK
    rw [mapsBoundedToBounded_iff] at hMBB; obtain ⟨M₁, hM₁⟩ := hMBB 1 zero_le_one
    refine hasUniformBoundedGrowth_of_step_bound hA zero_lt_one (by linarith [le_max_right M₁ 2])
      fun t s hts ↦ ((hbound t s).trans (le_abs_self _)).trans
        ((hM₁ (|t - s|) ⟨abs_nonneg _, hts⟩).trans (le_max_left M₁ 2))
  · rw [hasUniformBoundedGrowth_iff] at hBG; rw [hasKalmanCondition_iff]
    obtain ⟨K, β, hK, hβ, hbound⟩ := hBG
    refine ⟨fun r ↦ K * Real.exp (β * r), fun r _ ↦ mul_pos (by linarith) (Real.exp_pos _), ?_,
      hbound⟩
    rw [mapsBoundedToBounded_iff]
    refine fun R _ ↦ ⟨K * Real.exp (β * R), fun r hr ↦ ?_⟩
    rw [abs_of_pos (mul_pos (by linarith) (Real.exp_pos _))]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.2 hβ.le)) (by linarith)

section Prop2Triad
variable [Fintype p] {A : ℝ → Mat[n,n]} (hA : Continuous A)
variable {B : ℝ → Mat[n,p]} (hB : Continuous B)
include hA hB

/-- Uniform two-sided Loewner bounds on $W$ and $K$ imply the Kalman condition. -/
theorem hasKalmanCondition_of_hasUCCBoundW_of_hasUCCBoundK {σ : ℝ} (hσ : 0 < σ)
    (hW : HasUCCBoundW A B σ) (hK : HasUCCBoundK A B σ) : HasKalmanCondition A := by
  rw [hasUCCBoundW_iff] at hW; rw [hasUCCBoundK_iff] at hK
  obtain ⟨cW, dW, hcW, hdW, hWb⟩ := hW; obtain ⟨cK, dK, hcK, hdK, hKb⟩ := hK
  let M₁ : ℝ := Real.sqrt ((dK + dW) / cW)
  let M₂ : ℝ := Real.sqrt ((dK + dW) / cK)
  have hsub_K : ∀ t s, t ≤ s → s ≤ t + σ → ‖Φ[A,s,t]‖ ≤ M₁ := fun t s _ hsσ ↦ by
    have hconj : Φ[A,s,t] * W[A,B,t,t+σ] * Φ[A,s,t]ᵀ = K[A,B,t,s] + W[A,B,s,t+σ] := by
      rw [mul_controllabilityGramianW_mul_transpose hA hB s t (t + σ),
        ← integral_add_adjacent_intervals (gramianW_int hA hB s t s)
          (gramianW_int hA hB s s (t + σ)),
        controllabilityGramianK_def, controllabilityGramianW_def]
    have hsum_le : K[A,B,t,s] + W[A,B,s,t+σ] ≤ (dK + dW) • Iₙ := by
      simpa [add_smul] using add_le_add
        ((controllabilityGramianK_mono_left hA hB (by linarith : s - σ ≤ t) s).trans
          (by simpa [sub_add_cancel] using (hKb (s - σ)).2))
        ((controllabilityGramianW_mono_right hA hB s
          (by linarith : t + σ ≤ s + σ)).trans (hWb s).2)
    exact norm_le_sqrt_div_of_conj_loewner (isSymm_controllabilityGramianW hA hB t (t + σ))
      ((isSymm_controllabilityGramianK hA hB t s).add
        (isSymm_controllabilityGramianW hA hB s (t + σ)))
      hcW (by positivity) hconj (hWb t).1 hsum_le
  have hsub_W : ∀ t s, t ≤ s → s ≤ t + σ → ‖Φ[A,t,s]‖ ≤ M₂ := fun t s hts hsσ ↦ by
    have hconj : Φ[A,t,s] * K[A,B,s-σ,s] * Φ[A,t,s]ᵀ = K[A,B,s-σ,t] + W[A,B,t,s] := by
      rw [controllabilityGramianK_eq_mul_W hA hB (s - σ) s]
      have hmul : Φ[A,t,s] * (Φ[A,s,s-σ] * W[A,B,s-σ,s] * Φ[A,s,s-σ]ᵀ) * Φ[A,t,s]ᵀ =
          Φ[A,t,s-σ] * W[A,B,s-σ,s] * Φ[A,t,s-σ]ᵀ := by
        calc Φ[A,t,s] * (Φ[A,s,s-σ] * W[A,B,s-σ,s] * Φ[A,s,s-σ]ᵀ) * Φ[A,t,s]ᵀ
            = (Φ[A,t,s] * Φ[A,s,s-σ]) * W[A,B,s-σ,s] * (Φ[A,t,s] * Φ[A,s,s-σ])ᵀ := by
              rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
          _ = Φ[A,t,s-σ] * W[A,B,s-σ,s] * Φ[A,t,s-σ]ᵀ := by
              rw [transitionMatrix_mul_transitionMatrix hA t s (s - σ)]
      rw [hmul, mul_controllabilityGramianW_mul_transpose hA hB t (s - σ) s,
        ← integral_add_adjacent_intervals (gramianW_int hA hB t (s - σ) t)
          (gramianW_int hA hB t t s),
        controllabilityGramianK_def, controllabilityGramianW_def]
    have hsum_le : K[A,B,s-σ,t] + W[A,B,t,s] ≤ (dK + dW) • Iₙ := by
      simpa [add_smul] using add_le_add
        ((controllabilityGramianK_mono_left hA hB (by linarith : t - σ ≤ s - σ) t).trans
          (by simpa [sub_add_cancel] using (hKb (t - σ)).2))
        ((controllabilityGramianW_mono_right hA hB t hsσ).trans (hWb t).2)
    exact norm_le_sqrt_div_of_conj_loewner (isSymm_controllabilityGramianK hA hB (s - σ) s)
      ((isSymm_controllabilityGramianK hA hB (s - σ) t).add
        (isSymm_controllabilityGramianW hA hB t s))
      hcK (by positivity) hconj (by simpa [sub_add_cancel] using (hKb (s - σ)).1) hsum_le
  have hstep : ∀ t s, |t - s| ≤ σ → ‖Φ[A,t,s]‖ ≤ max 2 (max M₁ M₂) := fun t s hts ↦ by
    by_cases hst : t ≤ s
    · rw [abs_of_nonpos (sub_nonpos.mpr hst), neg_sub] at hts
      exact (hsub_W t s hst (by linarith)).trans ((le_max_right M₁ M₂).trans (le_max_right 2 _))
    · have hst' : s ≤ t := (not_le.mp hst).le
      rw [abs_of_nonneg (sub_nonneg.mpr hst')] at hts
      exact (hsub_K s t hst' (by linarith)).trans ((le_max_left M₁ M₂).trans (le_max_right 2 _))
  exact (hasKalmanCondition_iff_hasUniformBoundedGrowth hA).mpr
    (hasUniformBoundedGrowth_of_step_bound hA hσ (by linarith [le_max_left 2 (max M₁ M₂)]) hstep)

/-- Uniform two-sided Loewner bounds on $W$ and the Kalman condition imply uniform $K$-bounds. -/
theorem hasUCCBoundK_of_hasUCCBoundW_of_hasKalmanCondition {σ : ℝ}
    (hW : HasUCCBoundW A B σ) (hKal : HasKalmanCondition A) : HasUCCBoundK A B σ := by
  rw [hasUCCBoundW_iff] at hW; rw [hasKalmanCondition_iff] at hKal; rw [hasUCCBoundK_iff]
  obtain ⟨cW, dW, hcW, hdW, hWb⟩ := hW; obtain ⟨α, hα_pos, _, hα⟩ := hKal
  refine ⟨cW / (α |σ|) ^ 2, dW * (α |σ|) ^ 2, div_pos hcW (pow_pos (hα_pos |σ| (abs_nonneg σ)) 2),
    mul_pos hdW (pow_pos (hα_pos |σ| (abs_nonneg σ)) 2), fun r ↦ ?_⟩
  rw [controllabilityGramianK_eq_mul_W hA hB r (r + σ)]
  exact ⟨smul_one_le_conj_of_bound (isSymm_controllabilityGramianW hA hB r (r + σ)) hcW.le
      (hα_pos |σ| (abs_nonneg σ)) (hWb r).1 (transitionMatrix_mul_swap hA (r + σ) r)
      (by simpa [sub_add_cancel_left, abs_neg] using hα r (r + σ)),
    conj_le_smul_one_of_bound (isSymm_controllabilityGramianW hA hB r (r + σ)) hdW.le (hWb r).2
      (by simpa [add_sub_cancel_left] using hα (r + σ) r)⟩

/-- Uniform two-sided Loewner bounds on $K$ and the Kalman condition imply uniform $W$-bounds. -/
theorem hasUCCBoundW_of_hasUCCBoundK_of_hasKalmanCondition {σ : ℝ}
    (hK : HasUCCBoundK A B σ) (hKal : HasKalmanCondition A) : HasUCCBoundW A B σ := by
  rw [hasUCCBoundK_iff] at hK; rw [hasKalmanCondition_iff] at hKal; rw [hasUCCBoundW_iff]
  obtain ⟨cK, dK, hcK, hdK, hKb⟩ := hK; obtain ⟨α, hα_pos, _, hα⟩ := hKal
  refine ⟨cK / (α |σ|) ^ 2, dK * (α |σ|) ^ 2, div_pos hcK (pow_pos (hα_pos |σ| (abs_nonneg σ)) 2),
    mul_pos hdK (pow_pos (hα_pos |σ| (abs_nonneg σ)) 2), fun r ↦ ?_⟩
  rw [controllabilityGramianW_eq_mul_K hA hB r (r + σ)]
  exact ⟨smul_one_le_conj_of_bound (isSymm_controllabilityGramianK hA hB r (r + σ)) hcK.le
      (hα_pos |σ| (abs_nonneg σ)) (hKb r).1 (transitionMatrix_mul_swap hA r (r + σ))
      (by simpa [add_sub_cancel_left] using hα (r + σ) r),
    conj_le_smul_one_of_bound (isSymm_controllabilityGramianK hA hB r (r + σ)) hdK.le (hKb r).2
      (by simpa [sub_add_cancel_left, abs_neg] using hα r (r + σ))⟩

/-- Any two of uniform $W$-bounds, uniform $K$-bounds, and the Kalman condition imply the
third. -/
theorem prop2_ucc_kalman_triad {σ : ℝ} (hσ : 0 < σ) :
    (HasUCCBoundW A B σ → HasUCCBoundK A B σ → HasKalmanCondition A) ∧
    (HasUCCBoundW A B σ → HasKalmanCondition A → HasUCCBoundK A B σ) ∧
    (HasUCCBoundK A B σ → HasKalmanCondition A → HasUCCBoundW A B σ) :=
  ⟨hasKalmanCondition_of_hasUCCBoundW_of_hasUCCBoundK hA hB hσ,
   hasUCCBoundK_of_hasUCCBoundW_of_hasKalmanCondition hA hB,
   hasUCCBoundW_of_hasUCCBoundK_of_hasKalmanCondition hA hB⟩
end Prop2Triad
end KalmanBoundedGrowthAndTriad

section AdjointDualAndUCO
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
variable {A : ℝ → Mat[n,n]} (hA : Continuous A) (C : ℝ → Mat[m,n])
include hA

/-- The observability Gramians $M$ and $N$ coincide with the adjoint controllability Gramians
$W^a, K^a$ and time-shifted dual controllability Gramians $K^d, W^d$. -/
theorem prop_adjuntoydual (t σ : ℝ) :
    M[A,C,t,t+σ] = W[adjointMatrix A,adjointMatrix C,t,t+σ] ∧
    M[A,C,t,t+σ] = K[dualMatrix A,dualMatrix C,-t-σ,-t] ∧
    N[A,C,t,t+σ] = K[adjointMatrix A,adjointMatrix C,t,t+σ] ∧
    N[A,C,t,t+σ] = W[dualMatrix A,dualMatrix C,-t-σ,-t] :=
  ⟨observabilityGramianM_eq_adjoint_W hA C t (t + σ), observabilityGramianM_eq_dual_K hA C t σ,
   observabilityGramianN_eq_adjoint_K hA C t (t + σ), observabilityGramianN_eq_dual_W hA C t σ⟩
/-- The Kalman condition is invariant under passing to the adjoint system $-A(t)^T$. -/
theorem hasKalmanCondition_adjoint :
    HasKalmanCondition (adjointMatrix A) ↔ HasKalmanCondition A := by
  simp only [hasKalmanCondition_iff]
  refine ⟨fun ⟨α, hpos, hMBB, hb⟩ ↦ ⟨α, hpos, hMBB, fun r s ↦ ?_⟩,
      fun ⟨α, hpos, hMBB, hb⟩ ↦ ⟨α, hpos, hMBB, fun r s ↦ ?_⟩⟩
  · have h := hb s r
    rwa [transitionMatrix_adjointMatrix hA s r, norm_transpose, abs_sub_comm] at h
  · rw [transitionMatrix_adjointMatrix hA r s, norm_transpose, abs_sub_comm]; exact hb s r
/-- The Kalman condition is invariant under passing to the dual system $A(-t)^T$. -/
theorem hasKalmanCondition_dual :
    HasKalmanCondition (dualMatrix A) ↔ HasKalmanCondition A := by
  simp only [hasKalmanCondition_iff]
  refine ⟨fun ⟨α, hpos, hMBB, hb⟩ ↦ ⟨α, hpos, hMBB, fun r s ↦ ?_⟩,
      fun ⟨α, hpos, hMBB, hb⟩ ↦ ⟨α, hpos, hMBB, fun r s ↦ ?_⟩⟩
  · have h := hb (-s) (-r)
    rwa [transitionMatrix_dualMatrix hA (-s) (-r), neg_neg, neg_neg, norm_transpose,
      show |-s - -r| = |r - s| by rw [show (-s : ℝ) - -r = r - s by ring]] at h
  · rw [transitionMatrix_dualMatrix hA r s, norm_transpose,
      show |r - s| = |-s - -r| by rw [show (-s : ℝ) - -r = r - s by ring]]; exact hb (-s) (-r)
/-- Uniform $M$-observability bounds on $(A, C)$ equal uniform $W$-bounds on $(A^a, C^a)$. -/
theorem hasUCOBoundM_iff_adjoint_hasUCCBoundW (σ : ℝ) :
    HasUCOBoundM A C σ ↔ HasUCCBoundW (adjointMatrix A) (adjointMatrix C) σ := by
  simp only [hasUCOBoundM_iff, hasUCCBoundW_iff]
  exact exists_congr fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ forall_congr' fun r ↦ by
      rw [observabilityGramianM_eq_adjoint_W hA C r (r + σ)]
/-- Uniform $N$-observability bounds on $(A, C)$ equal uniform $K$-bounds on $(A^a, C^a)$. -/
theorem hasUCOBoundN_iff_adjoint_hasUCCBoundK (σ : ℝ) :
    HasUCOBoundN A C σ ↔ HasUCCBoundK (adjointMatrix A) (adjointMatrix C) σ := by
  simp only [hasUCOBoundN_iff, hasUCCBoundK_iff]
  exact exists_congr fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ forall_congr' fun r ↦ by
      rw [observabilityGramianN_eq_adjoint_K hA C r (r + σ)]
/-- Uniform complete observability of $(A, C)$ holds iff $(A^a, C^a)$ is UCC. -/
theorem isUCO_iff_adjoint_isUCC : IsUCO A C ↔ IsUCC (adjointMatrix A) (adjointMatrix C) := by
  simp only [isUCO_iff, isUCC_iff]
  exact exists_congr fun σ ↦ and_congr_right fun _ ↦ and_congr
    (hasUCOBoundM_iff_adjoint_hasUCCBoundW hA C σ) (hasUCOBoundN_iff_adjoint_hasUCCBoundK hA C σ)
/-- Uniform $M$-observability bounds on $(A, C)$ equal uniform $K$-bounds on $(A^d, C^d)$. -/
theorem hasUCOBoundM_iff_dual_hasUCCBoundK (σ : ℝ) :
    HasUCOBoundM A C σ ↔ HasUCCBoundK (dualMatrix A) (dualMatrix C) σ := by
  simp only [hasUCOBoundM_iff, hasUCCBoundK_iff]
  refine exists_congr fun _ ↦ exists_congr fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h r ↦ ?_, fun h t ↦ ?_⟩
  · have ht := h (-r - σ)
    rwa [observabilityGramianM_eq_dual_K hA C (-r - σ) σ,
      show -(-r - σ) - σ = r by ring, show -(-r - σ) = r + σ by ring] at ht
  · have hr := h (-t - σ); rw [show -t - σ + σ = -t by ring] at hr
    rw [observabilityGramianM_eq_dual_K hA C t σ]; exact hr
/-- Uniform $N$-observability bounds on $(A, C)$ equal uniform $W$-bounds on $(A^d, C^d)$. -/
theorem hasUCOBoundN_iff_dual_hasUCCBoundW (σ : ℝ) :
    HasUCOBoundN A C σ ↔ HasUCCBoundW (dualMatrix A) (dualMatrix C) σ := by
  simp only [hasUCOBoundN_iff, hasUCCBoundW_iff]
  refine exists_congr fun _ ↦ exists_congr fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h r ↦ ?_, fun h t ↦ ?_⟩
  · have ht := h (-r - σ)
    rwa [observabilityGramianN_eq_dual_W hA C (-r - σ) σ,
      show -(-r - σ) - σ = r by ring, show -(-r - σ) = r + σ by ring] at ht
  · have hr := h (-t - σ); rw [show -t - σ + σ = -t by ring] at hr
    rw [observabilityGramianN_eq_dual_W hA C t σ]; exact hr
/-- Uniform complete observability of $(A, C)$ holds iff $(A^d, C^d)$ is UCC. -/
theorem isUCO_iff_dual_isUCC : IsUCO A C ↔ IsUCC (dualMatrix A) (dualMatrix C) := by
  simp only [isUCO_iff, isUCC_iff]
  refine exists_congr fun σ ↦ and_congr_right fun _ ↦ ?_
  rw [hasUCOBoundM_iff_dual_hasUCCBoundK hA C σ, hasUCOBoundN_iff_dual_hasUCCBoundW hA C σ,
    and_comm]
variable {C} (hC : Continuous C)
include hC
/-- Uniform $M$-bounds and uniform $N$-bounds imply the Kalman condition. -/
theorem hasKalmanCondition_of_hasUCOBoundM_of_hasUCOBoundN {σ : ℝ} (hσ : 0 < σ)
    (hM : HasUCOBoundM A C σ) (hN : HasUCOBoundN A C σ) : HasKalmanCondition A := by
  rw [← hasKalmanCondition_adjoint hA]
  exact hasKalmanCondition_of_hasUCCBoundW_of_hasUCCBoundK (continuous_adjointMatrix hA)
    (continuous_adjointMatrix hC) hσ ((hasUCOBoundM_iff_adjoint_hasUCCBoundW hA C σ).mp hM)
    ((hasUCOBoundN_iff_adjoint_hasUCCBoundK hA C σ).mp hN)
/-- Uniform $M$-bounds and the Kalman condition imply uniform $N$-bounds. -/
theorem hasUCOBoundN_of_hasUCOBoundM_of_hasKalmanCondition {σ : ℝ}
    (hM : HasUCOBoundM A C σ) (hKal : HasKalmanCondition A) : HasUCOBoundN A C σ := by
  rw [hasUCOBoundN_iff_adjoint_hasUCCBoundK hA C σ]
  exact hasUCCBoundK_of_hasUCCBoundW_of_hasKalmanCondition (continuous_adjointMatrix hA)
    (continuous_adjointMatrix hC) ((hasUCOBoundM_iff_adjoint_hasUCCBoundW hA C σ).mp hM)
    ((hasKalmanCondition_adjoint hA).mpr hKal)
/-- Uniform $N$-bounds and the Kalman condition imply uniform $M$-bounds. -/
theorem hasUCOBoundM_of_hasUCOBoundN_of_hasKalmanCondition {σ : ℝ}
    (hN : HasUCOBoundN A C σ) (hKal : HasKalmanCondition A) : HasUCOBoundM A C σ := by
  rw [hasUCOBoundM_iff_adjoint_hasUCCBoundW hA C σ]
  exact hasUCCBoundW_of_hasUCCBoundK_of_hasKalmanCondition (continuous_adjointMatrix hA)
    (continuous_adjointMatrix hC) ((hasUCOBoundN_iff_adjoint_hasUCCBoundK hA C σ).mp hN)
    ((hasKalmanCondition_adjoint hA).mpr hKal)
/-- Any two of uniform $M$-bounds, uniform $N$-bounds, and the Kalman condition imply the
third. -/
theorem thm_p2l3obs {σ : ℝ} (hσ : 0 < σ) :
    (HasUCOBoundM A C σ → HasUCOBoundN A C σ → HasKalmanCondition A) ∧
    (HasUCOBoundM A C σ → HasKalmanCondition A → HasUCOBoundN A C σ) ∧
    (HasUCOBoundN A C σ → HasKalmanCondition A → HasUCOBoundM A C σ) :=
  ⟨hasKalmanCondition_of_hasUCOBoundM_of_hasUCOBoundN hA hC hσ,
   hasUCOBoundN_of_hasUCOBoundM_of_hasKalmanCondition hA hC,
   hasUCOBoundM_of_hasUCOBoundN_of_hasKalmanCondition hA hC⟩
end AdjointDualAndUCO

end Papers.arxiv_2512_13589
