module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yahya Sattar, Yassir Jedra, Maryam Fazel,
   Sarah Dean, "Finite Sample Identification of Partially Observed Bilinear Dynamical Systems",
   arXiv:2501.07652 (v2), https://arxiv.org/abs/2501.07652. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.JointSpectralRadius
public import TauCeti.Analysis.Matrix.L2OpNorm
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Bilinear State-Space Dynamics and Uniform Stability (`arXiv:2501.07652v2`)

Formalizes the state-space representation, trajectory unrolling, joint spectral radius limit in
the Euclidean `L²` operator norm, and uniform stability theory from `arXiv:2501.07652v2`
(`sec:problem`, `sec:stability`, `app:stability`,
`eqn:bilinear sys`, `eqn:bilinear sys state`, `def:stability`,
`ass:stability`, `eqn:unrolled dynamics`, `eqn:util_wtil_vec`,
`lem:stability notion`, `lem:upper bound stability`) under standard Lean axioms.
-/

public section
noncomputable section

namespace Papers.arxiv_2501_07652

open Filter
open scoped Matrix.Norms.L2Operator ENNReal NNReal Topology

/-! ### Private `L²` operator norm and Euclidean linear map helpers -/
private theorem toEuclideanLin_mul_apply {k l r : ℕ} (M : Matrix (Fin k) (Fin l) ℝ)
    (N : Matrix (Fin l) (Fin r) ℝ) (x : EuclideanSpace ℝ (Fin r)) :
    (M * N).toEuclideanLin x = M.toEuclideanLin (N.toEuclideanLin x) := by
  change Matrix.toLpLin 2 2 (M * N) x = Matrix.toLpLin 2 2 M (Matrix.toLpLin 2 2 N x)
  rw [Matrix.toLpLin_mul_same]; rfl
private theorem norm_toEuclideanLin_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℝ) (v : EuclideanSpace ℝ κ) : ‖M.toEuclideanLin v‖ ≤ ‖M‖ * ‖v‖ := by
  rw [Matrix.l2_opNorm_def]
  exact ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := ι) (n := κ)).trans
    LinearMap.toContinuousLinearMap M).le_opNorm v
private theorem l2_opNorm_le_of_forall_norm_toEuclideanLin_le {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ] (M : Matrix ι κ ℝ) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ v : EuclideanSpace ℝ κ, ‖M.toEuclideanLin v‖ ≤ K * ‖v‖) : ‖M‖ ≤ K := by
  rw [Matrix.l2_opNorm_def]; exact ContinuousLinearMap.opNorm_le_bound _ hK fun v ↦ h v
private theorem l2_opNorm_le_entryL1Norm {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℝ) : ‖M‖ ≤ M.entryL1Norm := by
  refine l2_opNorm_le_of_forall_norm_toEuclideanLin_le M (Matrix.entryL1Norm_nonneg M) fun v ↦ ?_
  have hcoord (i : ι) : ‖(M.toEuclideanLin v) i‖ ≤ (∑ j : κ, |M i j|) * ‖v‖ := by
    have happ : (M.toEuclideanLin v) i = ∑ j : κ, M i j * v j := by
      simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [happ, Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ ?_).trans_eq
      (Finset.sum_mul _ _ _).symm)
    rw [abs_mul, ← Real.norm_eq_abs (v j)]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v j) (abs_nonneg _)
  have hsq : ‖M.toEuclideanLin v‖ ^ 2 ≤ (M.entryL1Norm * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcoord i) 2).trans ?_
    simp_rw [mul_pow, ← Finset.sum_mul, Matrix.entryL1Norm_def]
    exact mul_le_mul_of_nonneg_right
      (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg M.entryL1Norm_nonneg (norm_nonneg v))).mp hsq
private theorem entryL1Norm_le_card_mul_l2_opNorm {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (M : Matrix ι κ ℝ) :
    M.entryL1Norm ≤ (Fintype.card ι * Fintype.card κ : ℝ) * ‖M‖ := by
  have hle : (∑ i : ι, ∑ j : κ, |M i j|) ≤ ∑ _i : ι, ∑ _j : κ, ‖M‖ := Finset.sum_le_sum fun i _ ↦
    Finset.sum_le_sum fun j _ ↦ by simpa using Matrix.norm_apply_le_l2_opNorm M i j
  exact (Matrix.entryL1Norm_def M).trans_le (hle.trans_eq (by simp [mul_assoc]))
private theorem norm_nonempty_list_prod_le {n : ℕ} {C : ℝ} (hC : 0 ≤ C) :
    ∀ {L : List (Matrix (Fin n) (Fin n) ℝ)}, L ≠ [] → (∀ A ∈ L, ‖A‖ ≤ C) → ‖L.prod‖ ≤ C ^ L.length
  | [], hne, _ => absurd rfl hne
  | [A], _, hL => by simpa using hL A (List.mem_singleton_self A)
  | A :: B :: rest, _, hL => by
      have htail := norm_nonempty_list_prod_le hC (List.cons_ne_nil B rest)
        fun M hM ↦ hL M (List.mem_cons_of_mem A hM)
      exact (Matrix.l2_opNorm_mul A _).trans ((mul_le_mul (hL A List.mem_cons_self) htail
        (norm_nonneg _) hC).trans_eq (pow_succ' C _).symm)

/-! ### 1. Bilinear State-Space Realization -/

/-- State-space parameters of a partially observed discrete-time bilinear dynamical system with
state dimension `n`, input dimension `p`, and output dimension `m`. -/
@[ext]
structure BilinearDynamics (n p m : ℕ) where
  /-- Autonomous drift matrix in `ℝ^{n × n}`. -/
  A₀ : Matrix (Fin n) (Fin n) ℝ
  /-- Input-modulated state matrices in `ℝ^{n × n}` indexed over `Fin p`. -/
  A : Fin p → Matrix (Fin n) (Fin n) ℝ
  /-- Control input matrix in `ℝ^{n × p}`. -/
  B : Matrix (Fin n) (Fin p) ℝ
  /-- Observation matrix in `ℝ^{m × n}`. -/
  C : Matrix (Fin m) (Fin n) ℝ
  /-- Direct feedthrough matrix in `ℝ^{m × p}`. -/
  D : Matrix (Fin m) (Fin p) ℝ

/-- Zero instance for `BilinearDynamics n p m`. -/
instance instZeroBilinearDynamics {n p m : ℕ} : Zero (BilinearDynamics n p m) := ⟨⟨0, 0, 0, 0, 0⟩⟩
/-- Inhabited instance for `BilinearDynamics n p m`. -/
instance instInhabitedBilinearDynamics {n p m : ℕ} : Inhabited (BilinearDynamics n p m) := ⟨0⟩

namespace BilinearDynamics
section Methods
variable {n p m : ℕ} (sys : BilinearDynamics n p m)
/-- Autonomous drift matrix of the zero system. -/
@[simp] theorem zero_A₀ : (0 : BilinearDynamics n p m).A₀ = 0 := by rfl
/-- Input-modulated matrices of the zero system. -/
@[simp] theorem zero_A : (0 : BilinearDynamics n p m).A = 0 := by rfl
/-- Control input matrix of the zero system. -/
@[simp] theorem zero_B : (0 : BilinearDynamics n p m).B = 0 := by rfl
/-- Observation matrix of the zero system. -/
@[simp] theorem zero_C : (0 : BilinearDynamics n p m).C = 0 := by rfl
/-- Direct feedthrough matrix of the zero system. -/
@[simp] theorem zero_D : (0 : BilinearDynamics n p m).D = 0 := by rfl

/-- Input-dependent state transition matrix `u ∘ A = A₀ + ∑ k, u_k • A_k`. -/
def stateMatrix (u : EuclideanSpace ℝ (Fin p)) : Matrix (Fin n) (Fin n) ℝ :=
  sys.A₀ + ∑ k : Fin p, u k • sys.A k
/-- Definitional unfolding of `stateMatrix`. -/
theorem stateMatrix_def (u : EuclideanSpace ℝ (Fin p)) :
    sys.stateMatrix u = sys.A₀ + ∑ k : Fin p, u k • sys.A k := by rfl
/-- At zero input, the state transition matrix equals `sys.A₀`. -/
@[simp] theorem stateMatrix_zero : sys.stateMatrix 0 = sys.A₀ := by simp [stateMatrix_def]
/-- State transition matrix of the zero system vanishes for every input. -/
@[simp] theorem zero_stateMatrix (u : EuclideanSpace ℝ (Fin p)) :
    (0 : BilinearDynamics n p m).stateMatrix u = 0 := by simp [stateMatrix_def]
/-- Upper bound on `‖sys.stateMatrix u‖` in terms of `‖sys.A₀‖`, `‖u‖`, and `‖sys.A k‖`. -/
theorem norm_stateMatrix_le (u : EuclideanSpace ℝ (Fin p)) :
    ‖sys.stateMatrix u‖ ≤ ‖sys.A₀‖ + ‖u‖ * ∑ k : Fin p, ‖sys.A k‖ := by
  rw [stateMatrix_def]
  refine (norm_add_le _ _).trans (add_le_add_right ((norm_sum_le _ _).trans ?_) _)
  refine (Finset.sum_le_sum fun k _ ↦ ?_).trans_eq (Finset.mul_sum _ _ _).symm
  rw [norm_smul]; exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le u k) (norm_nonneg _)

/-- Uniform `Fin (p + 1)` indexing of `(A₀, A₁, …, Aₚ)`. -/
def augmentedMatrix (i : Fin (p + 1)) : Matrix (Fin n) (Fin n) ℝ := Fin.cases sys.A₀ sys.A i
/-- Definitional unfolding of `augmentedMatrix`. -/
theorem augmentedMatrix_def (i : Fin (p + 1)) :
    sys.augmentedMatrix i = Fin.cases sys.A₀ sys.A i := by rfl
/-- Zeroth augmented matrix equals `sys.A₀`. -/
@[simp] theorem augmentedMatrix_zero : sys.augmentedMatrix 0 = sys.A₀ := by rfl
/-- Successor augmented matrix at `k.succ` equals `sys.A k`. -/
@[simp] theorem augmentedMatrix_succ (k : Fin p) : sys.augmentedMatrix k.succ = sys.A k := by
  simp [augmentedMatrix_def]
/-- Expansion of `sys.stateMatrix u` along `sys.augmentedMatrix` weighted by `[1; u]`. -/
theorem stateMatrix_eq_sum_augmentedMatrix (u : EuclideanSpace ℝ (Fin p)) :
    sys.stateMatrix u =
      ∑ i : Fin (p + 1), Fin.cons (α := fun _ ↦ ℝ) 1 u.ofLp i • sys.augmentedMatrix i := by
  rw [Fin.sum_univ_succ, stateMatrix_def]; simp

/-- Reverse-time state-transition matrix product
`(u_{start + len - 1} ∘ A) ⋯ (u_{start + 1} ∘ A) (u_{start} ∘ A)` of length `len`. -/
def reverseWordProd (u : ℕ → EuclideanSpace ℝ (Fin p)) (start len : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ((List.range len).reverse.map (fun r ↦ sys.stateMatrix (u (start + r)))).prod
/-- Definitional unfolding of `reverseWordProd`. -/
theorem reverseWordProd_def (u : ℕ → EuclideanSpace ℝ (Fin p)) (start len : ℕ) :
    sys.reverseWordProd u start len =
      ((List.range len).reverse.map (fun r ↦ sys.stateMatrix (u (start + r)))).prod := by rfl
/-- Length-zero reverse word product is the identity matrix. -/
@[simp] theorem reverseWordProd_zero (u : ℕ → EuclideanSpace ℝ (Fin p)) (start : ℕ) :
    sys.reverseWordProd u start 0 = 1 := by rfl
/-- Length-one reverse word product is the single transition matrix at `start`. -/
@[simp] theorem reverseWordProd_one (u : ℕ → EuclideanSpace ℝ (Fin p)) (start : ℕ) :
    sys.reverseWordProd u start 1 = sys.stateMatrix (u start) := by simp [reverseWordProd_def]
/-- Left multiplication recurrence for `reverseWordProd u start (len + 1)`. -/
theorem reverseWordProd_succ (u : ℕ → EuclideanSpace ℝ (Fin p)) (start len : ℕ) :
    sys.reverseWordProd u start (len + 1) =
      sys.stateMatrix (u (start + len)) * sys.reverseWordProd u start len := by
  simp [reverseWordProd_def, List.range_succ]
/-- Right multiplication recurrence for `reverseWordProd u start (len + 1)`. -/
theorem reverseWordProd_succ_right (u : ℕ → EuclideanSpace ℝ (Fin p)) (start len : ℕ) :
    sys.reverseWordProd u (start + 1) len * sys.stateMatrix (u start) =
      sys.reverseWordProd u start (len + 1) := by
  induction len with
  | zero => simp
  | succ len ih =>
    rw [reverseWordProd_succ, mul_assoc, ih, show start + 1 + len = start + (len + 1) by omega,
      ← reverseWordProd_succ]
/-- Concatenation identity for consecutive reverse word products. -/
theorem reverseWordProd_mul_reverseWordProd (u : ℕ → EuclideanSpace ℝ (Fin p)) (start k m' : ℕ) :
    sys.reverseWordProd u (start + k) m' * sys.reverseWordProd u start k =
      sys.reverseWordProd u start (k + m') := by
  induction m' with
  | zero => simp
  | succ m' ih =>
    rw [reverseWordProd_succ, mul_assoc, ih, add_assoc start k m', ← reverseWordProd_succ,
      ← add_assoc k m' 1]
/-- Reindexing `reverseWordProd` as a backward list product ending at time `t`. -/
theorem reverseWordProd_eq_backward_prod (u : ℕ → EuclideanSpace ℝ (Fin p)) {ℓ t : ℕ}
    (hℓ : ℓ ≤ t + 1) :
    ((List.range ℓ).map (fun k ↦ sys.stateMatrix (u (t - k)))).prod =
      sys.reverseWordProd u (t + 1 - ℓ) ℓ := by
  rw [reverseWordProd_def]; congr 1; refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
  simp only [List.length_map, List.length_range] at hi₁
  simp only [List.getElem_map, List.getElem_range, List.getElem_reverse, List.length_range]
  congr 2; omega
/-- Reindexing `reverseWordProd` as a shifted backward list product ending at time `t - 1`. -/
theorem reverseWordProd_eq_shifted_backward_prod (u : ℕ → EuclideanSpace ℝ (Fin p)) {ℓ t : ℕ}
    (hℓ : ℓ ≤ t) :
    ((List.range ℓ).map (fun k ↦ sys.stateMatrix (u (t - 1 - k)))).prod =
      sys.reverseWordProd u (t - ℓ) ℓ := by
  rw [reverseWordProd_def]; congr 1; refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
  simp only [List.length_map, List.length_range] at hi₁
  simp only [List.getElem_map, List.getElem_range, List.getElem_reverse, List.length_range]
  congr 2; omega
/-- Expresses `reverseWordProd u (t - ℓ) ℓ` as a finite-index `List.ofFn` product. -/
theorem reverseWordProd_eq_ofFn_prod (u : ℕ → EuclideanSpace ℝ (Fin p)) {ℓ t : ℕ} (hℓ : ℓ ≤ t) :
    sys.reverseWordProd u (t - ℓ) ℓ =
      (List.ofFn (fun r : Fin ℓ ↦ sys.stateMatrix (u (t - 1 - r.1)))).prod := by
  rw [← sys.reverseWordProd_eq_shifted_backward_prod u hℓ]; congr 1
  exact List.ext_getElem (by simp) fun _ _ _ ↦ by simp

/-- Forward-ordered matrix product `(u_0 ∘ A) (u_1 ∘ A) ⋯ (u_{len - 1} ∘ A)`. -/
def forwardWordProd (u : ℕ → EuclideanSpace ℝ (Fin p)) (len : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  ((List.range len).map (fun ℓ ↦ sys.stateMatrix (u ℓ))).prod
/-- Definitional unfolding of `forwardWordProd`. -/
theorem forwardWordProd_def (u : ℕ → EuclideanSpace ℝ (Fin p)) (len : ℕ) :
    sys.forwardWordProd u len =
      ((List.range len).map (fun ℓ ↦ sys.stateMatrix (u ℓ))).prod := by rfl
/-- Length-zero forward word product is the identity matrix. -/
@[simp] theorem forwardWordProd_zero (u : ℕ → EuclideanSpace ℝ (Fin p)) :
    sys.forwardWordProd u 0 = 1 := by rfl
/-- Length-one forward word product is `sys.stateMatrix (u 0)`. -/
@[simp] theorem forwardWordProd_one (u : ℕ → EuclideanSpace ℝ (Fin p)) :
    sys.forwardWordProd u 1 = sys.stateMatrix (u 0) := by simp [forwardWordProd_def]
/-- Right multiplication recurrence for `forwardWordProd u (len + 1)`. -/
theorem forwardWordProd_succ (u : ℕ → EuclideanSpace ℝ (Fin p)) (len : ℕ) :
    sys.forwardWordProd u (len + 1) = sys.forwardWordProd u len * sys.stateMatrix (u len) := by
  simp [forwardWordProd_def, List.range_succ]

/-- State trajectory `(x_t)_{t ≥ 0}` of a bilinear dynamical system starting from `x_0 = 0`. -/
def stateTrajectory (u : ℕ → EuclideanSpace ℝ (Fin p)) (w : ℕ → EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => 0
  | t + 1 =>
      (sys.stateMatrix (u t)).toEuclideanLin (stateTrajectory u w t) +
        sys.B.toEuclideanLin (u t) + w t
/-- Initial state condition `x_0 = 0`. -/
@[simp] theorem stateTrajectory_zero (u : ℕ → EuclideanSpace ℝ (Fin p))
    (w : ℕ → EuclideanSpace ℝ (Fin n)) : sys.stateTrajectory u w 0 = 0 := by rfl
/-- One-step discrete-time bilinear state transition update. -/
@[simp] theorem stateTrajectory_succ (u : ℕ → EuclideanSpace ℝ (Fin p))
    (w : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    sys.stateTrajectory u w (t + 1) =
      (sys.stateMatrix (u t)).toEuclideanLin (sys.stateTrajectory u w t) +
        sys.B.toEuclideanLin (u t) + w t := by rfl

/-- Output trajectory `y_t = C x_t + D u_t + z_t` of a partially observed bilinear system. -/
def outputTrajectory (u : ℕ → EuclideanSpace ℝ (Fin p)) (w : ℕ → EuclideanSpace ℝ (Fin n))
    (z : ℕ → EuclideanSpace ℝ (Fin m)) (t : ℕ) : EuclideanSpace ℝ (Fin m) :=
  sys.C.toEuclideanLin (sys.stateTrajectory u w t) + sys.D.toEuclideanLin (u t) + z t
/-- Definitional unfolding of `outputTrajectory`. -/
theorem outputTrajectory_def (u : ℕ → EuclideanSpace ℝ (Fin p)) (w : ℕ → EuclideanSpace ℝ (Fin n))
    (z : ℕ → EuclideanSpace ℝ (Fin m)) : sys.outputTrajectory u w z = fun t ↦
      sys.C.toEuclideanLin (sys.stateTrajectory u w t) +
        sys.D.toEuclideanLin (u t) + z t := by rfl
/-- Pointwise evaluation of `outputTrajectory` at time `t`. -/
@[simp] theorem outputTrajectory_apply (u : ℕ → EuclideanSpace ℝ (Fin p))
    (w : ℕ → EuclideanSpace ℝ (Fin n)) (z : ℕ → EuclideanSpace ℝ (Fin m)) (t : ℕ) :
    sys.outputTrajectory u w z t =
      sys.C.toEuclideanLin (sys.stateTrajectory u w t) +
        sys.D.toEuclideanLin (u t) + z t := by rfl
/-- Closed-form forward sum expansion of `sys.stateTrajectory u w t` from `s = 0` to `t - 1`. -/
theorem stateTrajectory_eq_sum (u : ℕ → EuclideanSpace ℝ (Fin p))
    (w : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    sys.stateTrajectory u w t = ∑ s ∈ Finset.range t,
      (sys.reverseWordProd u (s + 1) (t - 1 - s)).toEuclideanLin
        (sys.B.toEuclideanLin (u s) + w s) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [stateTrajectory_succ, ih, map_sum, Finset.sum_range_succ, add_assoc]; congr 1
    · refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [Finset.mem_range] at hs; rw [← toEuclideanLin_mul_apply]
      have hsucc := (sys.reverseWordProd_succ u (s + 1) (t - 1 - s)).symm
      rw [show (s + 1) + (t - 1 - s) = t by omega,
        show t - 1 - s + 1 = t + 1 - 1 - s by omega] at hsucc
      rw [hsucc]
    · simp
/-- Unrolled state representation (`\label{eqn:bilinear sys state}`) separating input-driven and
process-noise sums at time `t + 1`. -/
theorem stateTrajectory_succ_unrolled (u : ℕ → EuclideanSpace ℝ (Fin p))
    (w : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    sys.stateTrajectory u w (t + 1) =
      (∑ ℓ ∈ Finset.Iic t,
        (sys.reverseWordProd u (t + 1 - ℓ) ℓ).toEuclideanLin (sys.B.toEuclideanLin (u (t - ℓ)))) +
      (∑ ℓ ∈ Finset.Iic t,
        (sys.reverseWordProd u (t + 1 - ℓ) ℓ).toEuclideanLin (w (t - ℓ))) := by
  rw [stateTrajectory_eq_sum, ← Finset.sum_range_reflect]
  have hIic : Finset.range (t + 1) = Finset.Iic t := by ext ℓ; simp
  rw [hIic, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  rw [Finset.mem_Iic] at hℓ
  rw [show t + 1 - 1 - ℓ + 1 = t + 1 - ℓ by omega,
    show t + 1 - 1 - (t + 1 - 1 - ℓ) = ℓ by omega,
    show t + 1 - 1 - ℓ = t - ℓ by omega, map_add]

/-- Family of state-transition matrices `𝒰 ∘ A = {u ∘ A | u ∈ U}` induced by an input set `U`. -/
def inputMatrixSet (U : Set (EuclideanSpace ℝ (Fin p))) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  sys.stateMatrix '' U
/-- Definitional unfolding of `inputMatrixSet`. -/
theorem inputMatrixSet_def (U : Set (EuclideanSpace ℝ (Fin p))) :
    sys.inputMatrixSet U = sys.stateMatrix '' U := by rfl
/-- Membership characterization of `sys.inputMatrixSet U`. -/
@[simp] theorem mem_inputMatrixSet_iff {U : Set (EuclideanSpace ℝ (Fin p))}
    {M : Matrix (Fin n) (Fin n) ℝ} :
    M ∈ sys.inputMatrixSet U ↔ ∃ u ∈ U, sys.stateMatrix u = M := by rfl
/-- Bounded input sets `U` generate bounded transition-matrix sets `sys.inputMatrixSet U`. -/
theorem isBounded_inputMatrixSet {U : Set (EuclideanSpace ℝ (Fin p))}
    (hU : Bornology.IsBounded U) : Bornology.IsBounded (sys.inputMatrixSet U) := by
  rw [isBounded_iff_forall_norm_le] at hU ⊢; obtain ⟨C, hC⟩ := hU
  refine ⟨‖sys.A₀‖ + max C 0 * ∑ k : Fin p, ‖sys.A k‖, ?_⟩; rintro M ⟨u, hu, rfl⟩
  exact (sys.norm_stateMatrix_le u).trans (add_le_add_right
    (mul_le_mul_of_nonneg_right ((hC u hu).trans (le_max_left C 0))
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) _)
end Methods

end BilinearDynamics

/-! ### 2. Joint Spectral Radius, Transient Bound, and Uniform Stability -/

/-- Supremum of Euclidean `L²` operator norms `‖M_0 ⋯ M_{k-1}‖` over length-`k` matrix words in
`M`, guarded to `0` when `Fin n` is empty, `M` is empty, or `M` is unbounded. -/
def l2ProductOpNormSup {n : ℕ} (M : Set (Matrix (Fin n) (Fin n) ℝ)) (k : ℕ) : ℝ :=
  sSup {x : ℝ | Nonempty (Fin n) ∧ M.Nonempty ∧ Bornology.IsBounded M ∧
    ∃ f : Fin k → Matrix (Fin n) (Fin n) ℝ, (∀ r, f r ∈ M) ∧ x = ‖(List.ofFn f).prod‖}
/-- Definitional unfolding of `l2ProductOpNormSup`. -/
theorem l2ProductOpNormSup_def {n : ℕ} (M : Set (Matrix (Fin n) (Fin n) ℝ)) (k : ℕ) :
    l2ProductOpNormSup M k = sSup {x : ℝ | Nonempty (Fin n) ∧ M.Nonempty ∧ Bornology.IsBounded M ∧
      ∃ f : Fin k → Matrix (Fin n) (Fin n) ℝ, (∀ r, f r ∈ M) ∧ x = ‖(List.ofFn f).prod‖} := by rfl
private theorem bddAbove_l2_word_set {n : ℕ} {M : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hM : Bornology.IsBounded M) (k : ℕ) :
    BddAbove {x : ℝ | ∃ f : Fin k → Matrix (Fin n) (Fin n) ℝ,
      (∀ r, f r ∈ M) ∧ x = ‖(List.ofFn f).prod‖} := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hM
  refine ⟨max C 1 ^ k, ?_⟩; rintro _ ⟨f, hf, rfl⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using Matrix.l2_opNorm_one_le
  · have hne : List.ofFn f ≠ [] := fun hnil ↦ by
      have := congr_arg List.length hnil; simp at this; omega
    have hbound := norm_nonempty_list_prod_le (C := max C 1) (by positivity) hne
      (L := List.ofFn f) fun A hA ↦ by
        obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hA; exact (hC (f r) (hf r)).trans (le_max_left C 1)
    simpa [List.length_ofFn] using hbound
/-- Bounds the Euclidean `L²` operator norm of any length-`k` matrix word product in `M` by
`l2ProductOpNormSup M k`. -/
theorem norm_list_prod_le_l2ProductOpNormSup {n : ℕ} (hn : 0 < n)
    {M : Set (Matrix (Fin n) (Fin n) ℝ)} (hM_ne : M.Nonempty) (hM_bdd : Bornology.IsBounded M)
    {k : ℕ} {f : Fin k → Matrix (Fin n) (Fin n) ℝ} (hf : ∀ r, f r ∈ M) :
    ‖(List.ofFn f).prod‖ ≤ l2ProductOpNormSup M k := by
  have hfin : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [l2ProductOpNormSup_def]
  have hset : {x : ℝ | Nonempty (Fin n) ∧ M.Nonempty ∧ Bornology.IsBounded M ∧
      ∃ g : Fin k → Matrix (Fin n) (Fin n) ℝ, (∀ r, g r ∈ M) ∧ x = ‖(List.ofFn g).prod‖} =
      {x : ℝ | ∃ g : Fin k → Matrix (Fin n) (Fin n) ℝ,
        (∀ r, g r ∈ M) ∧ x = ‖(List.ofFn g).prod‖} := by ext x; simp [hfin, hM_ne, hM_bdd]
  rw [hset]; exact le_csSup (bddAbove_l2_word_set hM_bdd k) ⟨f, hf, rfl⟩
private theorem l2ProductOpNormSup_nonneg {n : ℕ} (hn : 0 < n)
    {M : Set (Matrix (Fin n) (Fin n) ℝ)} (hM_ne : M.Nonempty) (hM_bdd : Bornology.IsBounded M)
    (k : ℕ) : 0 ≤ l2ProductOpNormSup M k := by
  have ⟨_, hA₀⟩ := hM_ne
  exact (norm_nonneg _).trans
    (norm_list_prod_le_l2ProductOpNormSup hn hM_ne hM_bdd (k := k) (fun _ ↦ hA₀))
/-- Convergence of `(l2ProductOpNormSup M k) ^ (1 / k)` to `Matrix.jointSpectralRadius M` as
`k → ∞` for nonempty bounded sets `M` in positive dimension. -/
theorem tendsto_l2ProductOpNormSup_jointSpectralRadius {n : ℕ} (hn : 0 < n)
    {M : Set (Matrix (Fin n) (Fin n) ℝ)} (hM_ne : M.Nonempty) (hM_bdd : Bornology.IsBounded M) :
    Tendsto (fun k : ℕ ↦ l2ProductOpNormSup M k ^ (k : ℝ)⁻¹)
      atTop (nhds (Matrix.jointSpectralRadius M)) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hbdd_l1 : BddAbove (Matrix.entryL1Norm '' M) := by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hM_bdd
    refine ⟨(n * n : ℝ) * max C 0, ?_⟩; rintro _ ⟨A, hA, rfl⟩
    refine (entryL1Norm_le_card_mul_l2_opNorm A).trans ?_
    simpa using mul_le_mul_of_nonneg_left ((hC A hA).trans (le_max_left C 0)) (by positivity)
  have hbdd_linf := (Matrix.isBounded_iff_bddAbove_entryL1Norm M).mpr hbdd_l1
  have hc₁ : 0 < ((n * n : ℝ))⁻¹ := inv_pos.mpr (by exact_mod_cast Nat.mul_pos hn hn)
  have ht := Matrix.tendsto_jointSpectralRadius_of_equiv_norm hM_ne hbdd_linf
    (fun A : Matrix (Fin n) (Fin n) ℝ ↦ ‖A‖) hc₁ (Nat.cast_pos.mpr hn : (0 : ℝ) < n) fun A ↦
      ⟨(inv_mul_le_iff₀ (by exact_mod_cast Nat.mul_pos hn hn)).mpr
        ((Matrix.linfty_opNorm_le_entryL1Norm A).trans
          (by simpa using entryL1Norm_le_card_mul_l2_opNorm A)),
       (l2_opNorm_le_entryL1Norm A).trans
        (by simpa using Matrix.entryL1Norm_le_card_mul_linfty_opNorm A)⟩
  refine ht.congr fun k ↦ ?_
  congr 1; rw [l2ProductOpNormSup_def]; congr 1; ext x; simp [‹Nonempty (Fin n)›, hM_ne, hM_bdd]

/-- Extended-nonnegative transient growth supremum
`φ(ℳ, ρ) = sup_{k ≥ 1, M_1, …, M_k ∈ ℳ} ‖M_1 ⋯ M_k‖_op / ρ^k` in `ℝ≥0∞`. -/
def transientBound {n : ℕ} (M : Set (Matrix (Fin n) (Fin n) ℝ)) (ρ : ℝ) : ℝ≥0∞ :=
  ⨆ (k : {k : ℕ // 1 ≤ k}) (f : Fin k.1 → M),
    ENNReal.ofReal (‖(List.ofFn (fun i ↦ (f i).1)).prod‖ / ρ ^ k.1)
/-- Definitional unfolding of `transientBound`. -/
theorem transientBound_def {n : ℕ} (M : Set (Matrix (Fin n) (Fin n) ℝ)) (ρ : ℝ) :
    transientBound M ρ = ⨆ (k : {k : ℕ // 1 ≤ k}) (f : Fin k.1 → M),
      ENNReal.ofReal (‖(List.ofFn (fun i ↦ (f i).1)).prod‖ / ρ ^ k.1) := by rfl
/-- Equivalence characterizing `transientBound M ρ ≤ ENNReal.ofReal κ` by uniform exponential
word-product norm decay `‖M_1 ⋯ M_k‖ ≤ κ ρ^k`. -/
@[simp]
theorem transientBound_le_ofReal_iff {n : ℕ} {M : Set (Matrix (Fin n) (Fin n) ℝ)} {ρ κ : ℝ}
    (hρ : 0 < ρ) (hκ : 0 ≤ κ) :
    transientBound M ρ ≤ ENNReal.ofReal κ ↔
      ∀ (k : ℕ), 1 ≤ k → ∀ f : Fin k → Matrix (Fin n) (Fin n) ℝ,
        (∀ i, f i ∈ M) → ‖(List.ofFn f).prod‖ ≤ κ * ρ ^ k := by
  rw [transientBound_def]; simp only [iSup_le_iff, ENNReal.ofReal_le_ofReal_iff hκ]
  exact ⟨fun h k hk f hf ↦ (div_le_iff₀ (pow_pos hρ k)).mp (h ⟨k, hk⟩ fun i ↦ ⟨f i, hf i⟩),
    fun h ⟨k, hk⟩ f ↦ (div_le_iff₀ (pow_pos hρ k)).mpr (h k hk (fun i ↦ (f i).1) fun i ↦ (f i).2)⟩

/-- Scaled Euclidean sphere `√p · 𝒮^{p-1} = {u ∈ ℝ^p | ‖u‖ = √p}`. -/
def scaledUnitSphere (p : ℕ) : Set (EuclideanSpace ℝ (Fin p)) := Metric.sphere 0 (Real.sqrt p)
/-- Definitional unfolding of `scaledUnitSphere`. -/
theorem scaledUnitSphere_def (p : ℕ) :
    scaledUnitSphere p = Metric.sphere 0 (Real.sqrt p) := by rfl
/-- Membership characterization for `scaledUnitSphere p`. -/
@[simp] theorem mem_scaledUnitSphere_iff {p : ℕ} {u : EuclideanSpace ℝ (Fin p)} :
    u ∈ scaledUnitSphere p ↔ ‖u‖ = Real.sqrt p := by simp [scaledUnitSphere_def]
/-- Boundedness of the scaled sphere `scaledUnitSphere p`. -/
theorem isBounded_scaledUnitSphere (p : ℕ) : Bornology.IsBounded (scaledUnitSphere p) := by
  rw [scaledUnitSphere_def]; exact Metric.isBounded_sphere
/-- Nonemptiness of `scaledUnitSphere p` whenever `1 ≤ p`. -/
theorem scaledUnitSphere_nonempty {p : ℕ} (hp : 1 ≤ p) : (scaledUnitSphere p).Nonempty := by
  refine ⟨Real.sqrt p • PiLp.single 2 ⟨0, by omega⟩ (1 : ℝ), ?_⟩
  rw [mem_scaledUnitSphere_iff, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg p),
    PiLp.norm_single, norm_one, mul_one]

namespace BilinearDynamics
variable {n p m : ℕ}

/-- `(U, κ, ρ)`-uniform stability of a partially observed bilinear dynamical system. -/
def IsUniformlyStable (sys : BilinearDynamics n p m)
    (U : Set (EuclideanSpace ℝ (Fin p))) (κ ρ : ℝ) : Prop :=
  1 ≤ κ ∧ 0 < ρ ∧ ρ < 1 ∧ Matrix.jointSpectralRadius (sys.inputMatrixSet U) < ρ ∧
    transientBound (sys.inputMatrixSet U) ρ ≤ ENNReal.ofReal κ
/-- Definitional unfolding of `IsUniformlyStable`. -/
theorem isUniformlyStable_def (sys : BilinearDynamics n p m)
    (U : Set (EuclideanSpace ℝ (Fin p))) (κ ρ : ℝ) :
    sys.IsUniformlyStable U κ ρ ↔ 1 ≤ κ ∧ 0 < ρ ∧ ρ < 1 ∧
      Matrix.jointSpectralRadius (sys.inputMatrixSet U) < ρ ∧
      transientBound (sys.inputMatrixSet U) ρ ≤ ENNReal.ofReal κ := by rfl
/-- Word-product characterization of `(U, κ, ρ)`-uniform stability. -/
@[simp]
theorem isUniformlyStable_iff (sys : BilinearDynamics n p m)
    (U : Set (EuclideanSpace ℝ (Fin p))) (κ ρ : ℝ) :
    sys.IsUniformlyStable U κ ρ ↔ 1 ≤ κ ∧ 0 < ρ ∧ ρ < 1 ∧
      Matrix.jointSpectralRadius (sys.inputMatrixSet U) < ρ ∧
      (∀ (k : ℕ), 1 ≤ k → ∀ f : Fin k → Matrix (Fin n) (Fin n) ℝ,
        (∀ i, f i ∈ sys.inputMatrixSet U) → ‖(List.ofFn f).prod‖ ≤ κ * ρ ^ k) := by
  rw [isUniformlyStable_def]
  exact and_congr_right fun hκ ↦ and_congr_right fun hρ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ transientBound_le_ofReal_iff hρ (zero_le_one.trans hκ)
/-- Operator-norm exponential decay for any list product of transition matrices in `U ∘ A`. -/
theorem IsUniformlyStable.norm_list_prod_le {sys : BilinearDynamics n p m}
    {U : Set (EuclideanSpace ℝ (Fin p))} {κ ρ : ℝ} (h : sys.IsUniformlyStable U κ ρ)
    {L : List (Matrix (Fin n) (Fin n) ℝ)} (hL : ∀ M ∈ L, M ∈ sys.inputMatrixSet U) :
    ‖L.prod‖ ≤ κ * ρ ^ L.length := by
  rcases L with _ | ⟨M₀, rest⟩
  · simpa using Matrix.l2_opNorm_one_le.trans h.1
  · have htr := (transientBound_le_ofReal_iff h.2.1 (zero_le_one.trans h.1)).mp h.2.2.2.2
    have hofFn : (List.ofFn fun i : Fin (M₀ :: rest).length ↦ (M₀ :: rest)[i.1]) = M₀ :: rest :=
      List.ofFn_getElem
    have hbound := htr (M₀ :: rest).length (by simp) (fun i ↦ (M₀ :: rest)[i.1])
      fun i ↦ hL _ (List.getElem_mem _)
    rwa [hofFn] at hbound
/-- The zero bilinear system is `(U, κ, ρ)`-uniformly stable for any `κ ≥ 1` and `ρ ∈ (0, 1)`. -/
theorem isUniformlyStable_zero (U : Set (EuclideanSpace ℝ (Fin p))) {κ ρ : ℝ}
    (hκ : 1 ≤ κ) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    (0 : BilinearDynamics n p m).IsUniformlyStable U κ ρ := by
  refine ⟨hκ, hρ₀, hρ₁, ?_, ?_⟩
  · have hjsr :
        Matrix.jointSpectralRadius ((0 : BilinearDynamics n p m).inputMatrixSet U) = 0 := by
      rcases U.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
      · simp [inputMatrixSet_def]
      · have himg : (0 : BilinearDynamics n p m).inputMatrixSet U = {0} := by
          ext M; simp only [mem_inputMatrixSet_iff, zero_stateMatrix, Set.mem_singleton_iff]
          exact ⟨fun ⟨_, _, hM⟩ ↦ hM.symm, fun hM ↦ ⟨u₀, hu₀, hM.symm⟩⟩
        rw [himg, Matrix.jointSpectralRadius_singleton, Matrix.perronRoot_zero]
    linarith
  · rw [transientBound_le_ofReal_iff hρ₀ (zero_le_one.trans hκ)]
    rintro (_ | k') hk f hf
    · omega
    · have hf0 : f 0 = 0 := by obtain ⟨_, _, hM⟩ := hf 0; simpa using hM.symm
      rw [List.ofFn_succ, List.prod_cons, hf0, zero_mul, norm_zero]
      exact mul_nonneg (zero_le_one.trans hκ) (pow_nonneg hρ₀.le (k' + 1))

/-- `(√p · 𝒮^{p-1}, κ, ρ)`-uniform stability of a bilinear dynamical system. -/
def IsSphereUniformlyStable (sys : BilinearDynamics n p m) (κ ρ : ℝ) : Prop :=
  sys.IsUniformlyStable (scaledUnitSphere p) κ ρ
/-- Definitional unfolding of `IsSphereUniformlyStable`. -/
theorem isSphereUniformlyStable_def (sys : BilinearDynamics n p m) (κ ρ : ℝ) :
    sys.IsSphereUniformlyStable κ ρ = sys.IsUniformlyStable (scaledUnitSphere p) κ ρ := by rfl
/-- Equivalence unfolding `IsSphereUniformlyStable` to `IsUniformlyStable (scaledUnitSphere p)`. -/
theorem isSphereUniformlyStable_iff (sys : BilinearDynamics n p m) (κ ρ : ℝ) :
    sys.IsSphereUniformlyStable κ ρ ↔ sys.IsUniformlyStable (scaledUnitSphere p) κ ρ := by rfl

/-- Existence of `κ ≥ 1` and `ρ ∈ (0, 1)` for which the system is `(√p · 𝒮^{p-1}, κ, ρ)`-uniformly
stable. -/
def HasSphereUniformStability (sys : BilinearDynamics n p m) : Prop :=
  ∃ κ ρ : ℝ, sys.IsSphereUniformlyStable κ ρ
/-- Definitional unfolding of `HasSphereUniformStability`. -/
theorem hasSphereUniformStability_def (sys : BilinearDynamics n p m) :
    sys.HasSphereUniformStability ↔ ∃ κ ρ : ℝ, sys.IsSphereUniformlyStable κ ρ := by rfl
/-- The zero bilinear system is `(√p · 𝒮^{p-1}, κ, ρ)`-uniformly stable for `κ ≥ 1, ρ ∈ (0, 1)`. -/
theorem isSphereUniformlyStable_zero {κ ρ : ℝ} (hκ : 1 ≤ κ) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    (0 : BilinearDynamics n p m).IsSphereUniformlyStable κ ρ :=
  isUniformlyStable_zero (scaledUnitSphere p) hκ hρ₀ hρ₁
/-- Joint spectral radius strictly below `1` implies `(U, κ, ρ)`-uniform stability
(`\label{lem:stability notion}`, `main.tex:1659-1680`) for any bounded nonempty input set `U` and
`ρ ∈ (JSR(U ∘ A), 1)`. -/
theorem exists_isUniformlyStable_of_jointSpectralRadius_lt_one
    (sys : BilinearDynamics n p m) {U : Set (EuclideanSpace ℝ (Fin p))}
    (hU_bdd : Bornology.IsBounded U) (hU_ne : U.Nonempty)
    (hjsr : Matrix.jointSpectralRadius (sys.inputMatrixSet U) < 1)
    {ρ : ℝ} (hρ_lo : Matrix.jointSpectralRadius (sys.inputMatrixSet U) < ρ) (hρ_hi : ρ < 1) :
    ∃ κ : ℝ, 1 ≤ κ ∧ sys.IsUniformlyStable U κ ρ := by
  have hρ_pos : 0 < ρ := (Matrix.jointSpectralRadius_nonneg _).trans_lt hρ_lo
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, le_rfl, le_rfl, hρ_pos, hρ_hi, hρ_lo, ?_⟩
    rw [transientBound_le_ofReal_iff hρ_pos zero_le_one]; intro k _ f _
    have hzero : ‖(List.ofFn f).prod‖ = 0 := le_antisymm
      ((l2_opNorm_le_entryL1Norm (List.ofFn f).prod).trans (by simp [Matrix.entryL1Norm_def]))
      (norm_nonneg _)
    rw [hzero]; exact mul_nonneg zero_le_one (pow_nonneg hρ_pos.le k)
  · set M := sys.inputMatrixSet U
    have hM_ne : M.Nonempty := hU_ne.image _
    have hM_bdd : Bornology.IsBounded M := sys.isBounded_inputMatrixSet hU_bdd
    obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp
      ((tendsto_l2ProductOpNormSup_jointSpectralRadius hn hM_ne hM_bdd).eventually
        (Iio_mem_nhds hρ_lo))
    obtain ⟨B_M, hB_M⟩ := isBounded_iff_forall_norm_le.mp hM_bdd
    let B₀ : ℝ := max B_M 0; let R : ℝ := max 1 (B₀ / ρ); let K : ℕ := max k₀ 1
    have hR : 1 ≤ R := le_max_left 1 (B₀ / ρ)
    have hκ : 1 ≤ R ^ K := one_le_pow₀ hR
    refine ⟨R ^ K, hκ, hκ, hρ_pos, hρ_hi, hρ_lo, ?_⟩
    rw [transientBound_le_ofReal_iff hρ_pos (zero_le_one.trans hκ)]; intro k hk f hf
    by_cases hkK : K ≤ k
    · have hlt : l2ProductOpNormSup M k ^ (k : ℝ)⁻¹ < ρ := hk₀ k ((le_max_left k₀ 1).trans hkK)
      have ha_nn : 0 ≤ l2ProductOpNormSup M k := l2ProductOpNormSup_nonneg hn hM_ne hM_bdd k
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
      have hpow : (l2ProductOpNormSup M k ^ (k : ℝ)⁻¹) ^ (k : ℝ) ≤ ρ ^ (k : ℝ) :=
        Real.rpow_le_rpow (Real.rpow_nonneg ha_nn _) hlt.le hk_pos.le
      rw [← Real.rpow_mul ha_nn, inv_mul_cancel₀ hk_pos.ne', Real.rpow_one,
        Real.rpow_natCast] at hpow
      exact (norm_list_prod_le_l2ProductOpNormSup hn hM_ne hM_bdd hf).trans
        (hpow.trans ((one_mul _).symm.le.trans
          (mul_le_mul_of_nonneg_right hκ (pow_nonneg hρ_pos.le k))))
    · push Not at hkK
      have hne : List.ofFn f ≠ [] := fun hnil ↦ by
        have := congr_arg List.length hnil; simp at this; omega
      have hB_le : B₀ ≤ R * ρ := (div_le_iff₀ hρ_pos).mp (le_max_right 1 (B₀ / ρ))
      have hbound := norm_nonempty_list_prod_le (C := R * ρ)
        (mul_nonneg (zero_le_one.trans hR) hρ_pos.le) hne (L := List.ofFn f) fun A hA ↦ by
          obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hA
          exact ((hB_M (f r) (hf r)).trans (le_max_left B_M 0)).trans hB_le
      have hprod : ‖(List.ofFn f).prod‖ ≤ (R * ρ) ^ k := by simpa [List.length_ofFn] using hbound
      exact hprod.trans ((mul_pow R ρ k).le.trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR hkK.le) (pow_nonneg hρ_pos.le k)))

end BilinearDynamics

/-! ### 3. Unrolled Output Residual, Noise Propagation Operator, and Stability Bounds -/

/-- Index type `Fin m ⊕ (Fin L × Fin n)` of the stacked noise vector `\tilde{w}_t`. -/
abbrev NoiseIdx (m n L : ℕ) : Type := Fin m ⊕ (Fin L × Fin n)
/-- Cardinality `m + L * n` of the stacked noise index type `NoiseIdx m n L`. -/
theorem card_noiseIdx (m n L : ℕ) : Fintype.card (NoiseIdx m n L) = m + L * n := by simp

/-- Stacked noise vector `\tilde{w}_t = [z_t; w_{t-1}; …; w_{t-L}] ∈ ℝ^{m + L n}`. -/
def stackedNoiseVec {m n : ℕ} (w : ℕ → EuclideanSpace ℝ (Fin n))
    (z : ℕ → EuclideanSpace ℝ (Fin m)) (L t : ℕ) : EuclideanSpace ℝ (NoiseIdx m n L) :=
  WithLp.toLp 2 (Sum.elim (z t).ofLp (fun lj ↦ w (t - 1 - lj.1.1) lj.2))
/-- Definitional unfolding of `stackedNoiseVec`. -/
theorem stackedNoiseVec_def {m n : ℕ} (w : ℕ → EuclideanSpace ℝ (Fin n))
    (z : ℕ → EuclideanSpace ℝ (Fin m)) (L t : ℕ) : stackedNoiseVec w z L t =
      WithLp.toLp 2 (Sum.elim (z t).ofLp (fun lj ↦ w (t - 1 - lj.1.1) lj.2)) := by rfl
/-- Left-block entry of `stackedNoiseVec` equals the measurement noise `z t i`. -/
@[simp] theorem stackedNoiseVec_inl {m n : ℕ} (w : ℕ → EuclideanSpace ℝ (Fin n))
    (z : ℕ → EuclideanSpace ℝ (Fin m)) (L t : ℕ) (i : Fin m) :
    stackedNoiseVec w z L t (Sum.inl i) = z t i := by rfl
/-- Right-block entry of `stackedNoiseVec` equals the lagged process noise `w (t - 1 - ℓ) j`. -/
@[simp] theorem stackedNoiseVec_inr {m n : ℕ} (w : ℕ → EuclideanSpace ℝ (Fin n))
    (z : ℕ → EuclideanSpace ℝ (Fin m)) (L t : ℕ) (lj : Fin L × Fin n) :
    stackedNoiseVec w z L t (Sum.inr lj) = w (t - 1 - lj.1.1) lj.2 := by rfl
/-- Squared Euclidean norm decomposition of `stackedNoiseVec`. -/
@[simp] theorem norm_stackedNoiseVec_sq {m n : ℕ} (w : ℕ → EuclideanSpace ℝ (Fin n))
    (z : ℕ → EuclideanSpace ℝ (Fin m)) (L t : ℕ) :
    ‖stackedNoiseVec w z L t‖ ^ 2 = ‖z t‖ ^ 2 + ∑ ℓ : Fin L, ‖w (t - 1 - ℓ.1)‖ ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_prod_type]

namespace BilinearDynamics
section Unrolled
variable {n p m : ℕ} (sys : BilinearDynamics n p m)

/-- Horizon-`L` noise propagation matrix
`F_t = [I_m, C, C (u_{t-1} ∘ A), …, C ∏_{ℓ=1}^{L-1} (u_{t-ℓ} ∘ A)]`. -/
def noisePropagationMatrix (u : ℕ → EuclideanSpace ℝ (Fin p)) (L t : ℕ) :
    Matrix (Fin m) (NoiseIdx m n L) ℝ :=
  Matrix.of fun i idx ↦ match idx with
    | Sum.inl i' => (1 : Matrix (Fin m) (Fin m) ℝ) i i'
    | Sum.inr (ℓ, j) => (sys.C * sys.reverseWordProd u (t - ℓ.1) ℓ.1) i j
/-- Definitional unfolding of `noisePropagationMatrix`. -/
theorem noisePropagationMatrix_def (u : ℕ → EuclideanSpace ℝ (Fin p)) (L t : ℕ) :
    sys.noisePropagationMatrix u L t = Matrix.of fun i idx ↦ match idx with
      | Sum.inl i' => (1 : Matrix (Fin m) (Fin m) ℝ) i i'
      | Sum.inr (ℓ, j) => (sys.C * sys.reverseWordProd u (t - ℓ.1) ℓ.1) i j := by rfl
/-- Left-block entries of `noisePropagationMatrix` equal the identity matrix `I_m`. -/
@[simp] theorem noisePropagationMatrix_inl (u : ℕ → EuclideanSpace ℝ (Fin p)) (L t : ℕ)
    (i i' : Fin m) :
    sys.noisePropagationMatrix u L t i (Sum.inl i') =
      (1 : Matrix (Fin m) (Fin m) ℝ) i i' := by rfl
/-- Right-block entries of `noisePropagationMatrix` at lag `ℓ` equal
`C * reverseWordProd u (t - ℓ) ℓ`. -/
@[simp] theorem noisePropagationMatrix_inr (u : ℕ → EuclideanSpace ℝ (Fin p)) (L t : ℕ)
    (i : Fin m) (ℓ : Fin L) (j : Fin n) :
    sys.noisePropagationMatrix u L t i (Sum.inr (ℓ, j)) =
      (sys.C * sys.reverseWordProd u (t - ℓ.1) ℓ.1) i j := by rfl
/-- Linear action of `noisePropagationMatrix u L t` split across the `z` and `w` blocks. -/
theorem noisePropagationMatrix_toEuclideanLin_apply (u : ℕ → EuclideanSpace ℝ (Fin p)) (L t : ℕ)
    (v : EuclideanSpace ℝ (NoiseIdx m n L)) :
    (sys.noisePropagationMatrix u L t).toEuclideanLin v =
      WithLp.toLp 2 (fun i ↦ v (Sum.inl i)) + ∑ ℓ : Fin L,
        (sys.C * sys.reverseWordProd u (t - ℓ.1) ℓ.1).toEuclideanLin
          (WithLp.toLp 2 (fun j ↦ v (Sum.inr (ℓ, j)))) := by
  apply PiLp.ext; intro i
  change (Matrix.toLpLin 2 2 (sys.noisePropagationMatrix u L t) v).ofLp i = _
  rw [Matrix.toLpLin_apply, WithLp.ofLp_add, WithLp.ofLp_sum, Pi.add_apply, Finset.sum_apply]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    noisePropagationMatrix_inl, noisePropagationMatrix_inr]
  congr 1; rw [Finset.sum_eq_single i]
  · simp
  · intro i' _ hi'; simp [Matrix.one_apply_ne (Ne.symm hi')]
  · intro hi; exact absurd (Finset.mem_univ i) hi
/-- Action of `sys.noisePropagationMatrix u L t` on `stackedNoiseVec w z L t`. -/
theorem noisePropagationMatrix_toEuclideanLin_stackedNoiseVec (u : ℕ → EuclideanSpace ℝ (Fin p))
    (w : ℕ → EuclideanSpace ℝ (Fin n)) (z : ℕ → EuclideanSpace ℝ (Fin m)) (L t : ℕ) :
    (sys.noisePropagationMatrix u L t).toEuclideanLin (stackedNoiseVec w z L t) =
      z t + ∑ ℓ : Fin L,
        (sys.C * sys.reverseWordProd u (t - ℓ.1) ℓ.1).toEuclideanLin (w (t - 1 - ℓ.1)) := by
  rw [sys.noisePropagationMatrix_toEuclideanLin_apply u L t]; rfl

/-- Horizon-`L` state-truncation output residual
`\varepsilon_t = C (∏_{ℓ=1}^L (u_{t-ℓ} ∘ A)) x_{t-L}`. -/
def truncationError (u : ℕ → EuclideanSpace ℝ (Fin p)) (w : ℕ → EuclideanSpace ℝ (Fin n))
    (L t : ℕ) : EuclideanSpace ℝ (Fin m) :=
  (sys.C * sys.reverseWordProd u (t - L) L).toEuclideanLin (sys.stateTrajectory u w (t - L))
/-- Definitional unfolding of `truncationError`. -/
theorem truncationError_def (u : ℕ → EuclideanSpace ℝ (Fin p)) (w : ℕ → EuclideanSpace ℝ (Fin n))
    (L t : ℕ) : sys.truncationError u w L t =
      (sys.C * sys.reverseWordProd u (t - L) L).toEuclideanLin
        (sys.stateTrajectory u w (t - L)) := by rfl
/-- Factors `sys.C.toEuclideanLin` out of `sys.truncationError`. -/
theorem truncationError_eq_C_toEuclideanLin (u : ℕ → EuclideanSpace ℝ (Fin p))
    (w : ℕ → EuclideanSpace ℝ (Fin n)) (L t : ℕ) :
    sys.truncationError u w L t = sys.C.toEuclideanLin
      ((sys.reverseWordProd u (t - L) L).toEuclideanLin (sys.stateTrajectory u w (t - L))) := by
  rw [truncationError_def, toEuclideanLin_mul_apply]
/-- At the boundary time `t = L`, `sys.truncationError u w L L = 0` since `x_0 = 0`. -/
@[simp] theorem truncationError_self (u : ℕ → EuclideanSpace ℝ (Fin p))
    (w : ℕ → EuclideanSpace ℝ (Fin n)) (L : ℕ) : sys.truncationError u w L L = 0 := by
  simp [truncationError_def]
/-- Unrolled `L`-step state representation splitting `x_t` into propagated `x_{t-L}` and recent
inputs/noises (`\label{eqn:unrolled dynamics}`). -/
theorem stateTrajectory_unrolled (u : ℕ → EuclideanSpace ℝ (Fin p))
    (w : ℕ → EuclideanSpace ℝ (Fin n)) {L t : ℕ} (ht : L ≤ t) :
    sys.stateTrajectory u w t =
      (sys.reverseWordProd u (t - L) L).toEuclideanLin (sys.stateTrajectory u w (t - L)) +
        ∑ ℓ : Fin L, (sys.reverseWordProd u (t - ℓ.1) ℓ.1).toEuclideanLin
          (sys.B.toEuclideanLin (u (t - 1 - ℓ.1)) + w (t - 1 - ℓ.1)) := by
  have ht_eq : t = (t - L) + L := (Nat.sub_add_cancel ht).symm
  conv_lhs => rw [ht_eq, stateTrajectory_eq_sum]
  rw [Finset.sum_range_add]; congr 1
  · rw [stateTrajectory_eq_sum, map_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Finset.mem_range] at hs; rw [← toEuclideanLin_mul_apply]
    have hmul := (sys.reverseWordProd_mul_reverseWordProd u (s + 1) (t - L - 1 - s) L).symm
    rw [show (s + 1) + (t - L - 1 - s) = t - L by omega,
      show (t - L - 1 - s) + L = t - L + L - 1 - s by omega] at hmul
    rw [hmul]
  · rw [← Finset.sum_range_reflect, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [show t - L + (L - 1 - ℓ.1) + 1 = t - ℓ.1 by omega,
      show t - L + L - 1 - (t - L + (L - 1 - ℓ.1)) = ℓ.1 by omega,
      show t - L + (L - 1 - ℓ.1) = t - 1 - ℓ.1 by omega]
/-- Unrolled `L`-step output trajectory identity separating truncation error, lagged forcing,
direct feedthrough, and measurement noise (`\label{eqn:unrolled dynamics}`). -/
theorem outputTrajectory_unrolled (u : ℕ → EuclideanSpace ℝ (Fin p))
    (w : ℕ → EuclideanSpace ℝ (Fin n)) (z : ℕ → EuclideanSpace ℝ (Fin m)) {L t : ℕ} (ht : L ≤ t) :
    sys.outputTrajectory u w z t =
      sys.truncationError u w L t +
        (∑ ℓ : Fin L, (sys.C * sys.reverseWordProd u (t - ℓ.1) ℓ.1).toEuclideanLin
          (sys.B.toEuclideanLin (u (t - 1 - ℓ.1)) + w (t - 1 - ℓ.1))) +
        sys.D.toEuclideanLin (u t) + z t := by
  rw [outputTrajectory_apply, sys.stateTrajectory_unrolled u w ht, map_add, map_sum,
    ← sys.truncationError_eq_C_toEuclideanLin u w L t]
  congr 2; congr 1; exact Finset.sum_congr rfl fun ℓ _ ↦ (toEuclideanLin_mul_apply _ _ _).symm
end Unrolled
section StabilityBounds
variable {n p m : ℕ} {sys : BilinearDynamics n p m}
/-- Operator-norm bound `‖forwardWordProd u (t + 1)‖ ≤ κ ρ^(t + 1)` under `(U, κ, ρ)`-uniform
stability. -/
theorem IsUniformlyStable.norm_forwardWordProd_le {U : Set (EuclideanSpace ℝ (Fin p))} {κ ρ : ℝ}
    (h : sys.IsUniformlyStable U κ ρ) {u : ℕ → EuclideanSpace ℝ (Fin p)} {t : ℕ}
    (hu : ∀ ℓ ≤ t, u ℓ ∈ U) :
    ‖sys.forwardWordProd u (t + 1)‖ ≤ κ * ρ ^ (t + 1) := by
  rw [forwardWordProd_def]
  simpa using h.norm_list_prod_le
    (L := (List.range (t + 1)).map fun ℓ ↦ sys.stateMatrix (u ℓ)) fun M hM ↦ by
      obtain ⟨ℓ, hℓ, rfl⟩ := List.mem_map.mp hM
      exact ⟨u ℓ, hu ℓ (Nat.lt_succ_iff.mp (List.mem_range.mp hℓ)), rfl⟩
/-- Operator-norm decay `‖forwardWordProd u (t + 1)‖ ≤ κ ρ^(t + 1)` along scaled spherical inputs
(`\label{lem:upper bound stability}`, `main.tex:1686-1702`). -/
theorem IsSphereUniformlyStable.norm_forwardWordProd_le {κ ρ : ℝ}
    (h : sys.IsSphereUniformlyStable κ ρ) {u : ℕ → EuclideanSpace ℝ (Fin p)} {t : ℕ}
    (hu : ∀ ℓ ≤ t, u ℓ ∈ scaledUnitSphere p) :
    ‖sys.forwardWordProd u (t + 1)‖ ≤ κ * ρ ^ (t + 1) :=
  IsUniformlyStable.norm_forwardWordProd_le h hu
/-- Operator-norm bound `‖reverseWordProd u start len‖ ≤ κ ρ^len` under `(U, κ, ρ)`-uniform
stability. -/
theorem IsUniformlyStable.norm_reverseWordProd_le {U : Set (EuclideanSpace ℝ (Fin p))} {κ ρ : ℝ}
    (h : sys.IsUniformlyStable U κ ρ) {u : ℕ → EuclideanSpace ℝ (Fin p)} {start len : ℕ}
    (hu : ∀ r < len, u (start + r) ∈ U) :
    ‖sys.reverseWordProd u start len‖ ≤ κ * ρ ^ len := by
  rw [reverseWordProd_def]
  simpa using h.norm_list_prod_le
    (L := (List.range len).reverse.map fun r ↦ sys.stateMatrix (u (start + r))) fun M hM ↦ by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hM
      rw [List.mem_reverse, List.mem_range] at hr
      exact ⟨u (start + r), hu r hr, rfl⟩
/-- Operator-norm bound `‖reverseWordProd u start len‖ ≤ κ ρ^len` under spherical uniform
stability. -/
theorem IsSphereUniformlyStable.norm_reverseWordProd_le {κ ρ : ℝ}
    (h : sys.IsSphereUniformlyStable κ ρ) {u : ℕ → EuclideanSpace ℝ (Fin p)}
    {start len : ℕ} (hu : ∀ r < len, u (start + r) ∈ scaledUnitSphere p) :
    ‖sys.reverseWordProd u start len‖ ≤ κ * ρ ^ len :=
  IsUniformlyStable.norm_reverseWordProd_le h hu
/-- Uniform noise-propagation operator-norm bound `‖F_t‖_{op} ≤ 1 + κ ‖C‖ / (1 - ρ)` under
`(U, κ, ρ)`-uniform stability (`\label{lem:upper bound stability}`, `main.tex:1686-1702`). -/
theorem IsUniformlyStable.norm_noisePropagationMatrix_le {U : Set (EuclideanSpace ℝ (Fin p))}
    {κ ρ : ℝ} (h : sys.IsUniformlyStable U κ ρ) {u : ℕ → EuclideanSpace ℝ (Fin p)} {L t : ℕ}
    (hu : ∀ i : Fin L, ∀ r < i.1, u (t - i.1 + r) ∈ U) :
    ‖sys.noisePropagationMatrix u L t‖ ≤ 1 + κ * ‖sys.C‖ / (1 - ρ) := by
  have hκ0 : 0 ≤ κ := zero_le_one.trans h.1
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr h.2.2.1
  have hK : 0 ≤ 1 + κ * ‖sys.C‖ / (1 - ρ) := add_nonneg zero_le_one
    (div_nonneg (mul_nonneg hκ0 (norm_nonneg _)) h1ρ.le)
  refine l2_opNorm_le_of_forall_norm_toEuclideanLin_le (sys.noisePropagationMatrix u L t) hK
    fun v ↦ ?_
  rw [sys.noisePropagationMatrix_toEuclideanLin_apply u L t v]
  let v_inl : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun i ↦ v (Sum.inl i)
  let v_inr : Fin L → EuclideanSpace ℝ (Fin n) := fun ℓ ↦ WithLp.toLp 2 fun j ↦ v (Sum.inr (ℓ, j))
  have hv_sq : ‖v_inl‖ ^ 2 + ∑ ℓ : Fin L, ‖v_inr ℓ‖ ^ 2 = ‖v‖ ^ 2 := by
    simp [v_inl, v_inr, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hv_inl : ‖v_inl‖ ≤ ‖v‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (hv_sq ▸ le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hv_inr (ℓ : Fin L) : ‖v_inr ℓ‖ ≤ ‖v‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (hv_sq ▸ (Finset.single_le_sum (f := fun k : Fin L ↦ ‖v_inr k‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ ℓ)).trans (le_add_of_nonneg_left (sq_nonneg _)))
  have hgeom : ∑ k ∈ Finset.range L, ρ ^ k ≤ 1 / (1 - ρ) := by
    rw [le_div_iff₀ h1ρ]
    have htel (m' : ℕ) : (∑ k ∈ Finset.range m', ρ ^ k) * (1 - ρ) = 1 - ρ ^ m' := by
      induction m' with
      | zero => simp
      | succ m' ih => rw [Finset.sum_range_succ, add_mul, ih]; ring
    rw [htel L]; exact sub_le_self 1 (pow_nonneg h.2.1.le L)
  calc ‖v_inl + ∑ ℓ : Fin L,
          (sys.C * sys.reverseWordProd u (t - ℓ.1) ℓ.1).toEuclideanLin (v_inr ℓ)‖
      ≤ ‖v‖ + ∑ ℓ : Fin L, (κ * ‖sys.C‖ * ρ ^ ℓ.1) * ‖v‖ :=
        ((norm_add_le _ _).trans (add_le_add hv_inl (norm_sum_le _ _))).trans
          (add_le_add_right (Finset.sum_le_sum fun ℓ _ ↦ by
            refine ((norm_toEuclideanLin_le _ _).trans (mul_le_mul (Matrix.l2_opNorm_mul _ _)
              (hv_inr ℓ) (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))).trans ?_
            exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (h.norm_reverseWordProd_le (hu ℓ)) (norm_nonneg _))
              (norm_nonneg _)).trans_eq (by ring)) _)
    _ = (1 + κ * ‖sys.C‖ * ∑ k ∈ Finset.range L, ρ ^ k) * ‖v‖ := by
        rw [Fin.sum_univ_eq_sum_range (fun k ↦ (κ * ‖sys.C‖ * ρ ^ k) * ‖v‖)]
        simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]; ring
    _ ≤ (1 + κ * ‖sys.C‖ / (1 - ρ)) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (add_le_add_right ((mul_le_mul_of_nonneg_left hgeom
          (mul_nonneg hκ0 (norm_nonneg _))).trans_eq (mul_one_div _ _)) 1) (norm_nonneg _)
/-- Specialization of `IsUniformlyStable.norm_noisePropagationMatrix_le` to spherical inputs
(`\label{lem:upper bound stability}`, `main.tex:1686-1702`). -/
theorem IsSphereUniformlyStable.norm_noisePropagationMatrix_le {κ ρ : ℝ}
    (h : sys.IsSphereUniformlyStable κ ρ)
    {u : ℕ → EuclideanSpace ℝ (Fin p)} (hu : ∀ s : ℕ, u s ∈ scaledUnitSphere p) (L t : ℕ) :
    ‖sys.noisePropagationMatrix u L t‖ ≤ 1 + κ * ‖sys.C‖ / (1 - ρ) :=
  IsUniformlyStable.norm_noisePropagationMatrix_le h fun _ _ _ ↦ hu _
end StabilityBounds

end BilinearDynamics

/-! ### 4. Non-degenerate Concrete `Fin 2` Witness -/
/-- Non-degenerate `2`-dimensional witness with non-zero, non-commuting system matrices satisfying
`(√2 · 𝒮¹, 1, 4/5)`-uniform stability (`\label{ass:stability}`). -/
theorem exists_nontrivial_sphereUniformlyStable_bilinearDynamics :
    ∃ sys : BilinearDynamics 2 2 2,
      sys.A₀ ≠ 0 ∧ sys.A 0 ≠ 0 ∧ sys.A 1 ≠ 0 ∧ sys.B ≠ 0 ∧ sys.C ≠ 0 ∧ sys.D ≠ 0 ∧
      sys.A 0 * sys.A 1 ≠ sys.A 1 * sys.A 0 ∧
      sys.IsSphereUniformlyStable 1 (4 / 5) := by
  let sys : BilinearDynamics 2 2 2 :=
    { A₀ := (1 / 10 : ℝ) • 1
      A := ![((1 / 10 : ℝ) • Matrix.single 0 1 1), ((1 / 10 : ℝ) • Matrix.single 1 0 1)]
      B := 1, C := 1, D := 1 }
  have hne (M : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) (h : M i j ≠ 0) : M ≠ 0 :=
    fun h0 ↦ h (by simp [h0])
  refine ⟨sys, hne _ 0 0 (by norm_num [sys]), hne _ 0 1 (by norm_num [sys]),
    hne _ 1 0 (by norm_num [sys]), hne _ 0 0 (by norm_num [sys]), hne _ 0 0 (by norm_num [sys]),
    hne _ 0 0 (by norm_num [sys]), ?_, ?_⟩
  · intro h; have := congr_fun₂ h 0 0; norm_num [sys, Matrix.mul_apply, Fin.sum_univ_two] at this
  · have hsqrt2_le : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    have hentry : ∀ A ∈ sys.inputMatrixSet (scaledUnitSphere 2), A.entryL1Norm ≤ 3 / 5 := by
      rintro A ⟨u, hu, rfl⟩; rw [mem_scaledUnitSphere_iff] at hu
      have hu0 : |u 0| ≤ 2 :=
        by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le u 0).trans (hu.le.trans hsqrt2_le)
      have hu1 : |u 1| ≤ 2 :=
        by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le u 1).trans (hu.le.trans hsqrt2_le)
      rw [Matrix.entryL1Norm_def]
      simp only [Fin.sum_univ_two, Fin.isValue, BilinearDynamics.stateMatrix_def, sys,
        Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      norm_num; linarith [abs_mul (u 0) (1 / 10 : ℝ), abs_mul (u 1) (1 / 10 : ℝ)]
    have hjsr_lt :
        Matrix.jointSpectralRadius (sys.inputMatrixSet (scaledUnitSphere 2)) < 4 / 5 :=
      (Matrix.jointSpectralRadius_le_of_entryL1Norm_le (by norm_num) hentry).trans_lt
        (by norm_num)
    refine ⟨le_rfl, by norm_num, by norm_num, hjsr_lt, ?_⟩
    rw [transientBound_le_ofReal_iff (by norm_num) zero_le_one]; intro k hk f hf
    have hfn : List.ofFn f ≠ [] := fun hnil ↦ by
      have := congr_arg List.length hnil; simp at this; omega
    rw [one_mul]
    have hbound := norm_nonempty_list_prod_le (C := 4 / 5) (by norm_num) hfn
      (L := List.ofFn f) fun A hA ↦ by
        obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hA
        exact (l2_opNorm_le_entryL1Norm (f r)).trans ((hentry (f r) (hf r)).trans (by norm_num))
    simpa [List.length_ofFn] using hbound

end Papers.arxiv_2501_07652
