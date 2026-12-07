module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg Schildbach, "Robust MPC for
   Large-scale Linear Systems", arXiv:2510.01794, https://arxiv.org/abs/2510.01794. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Controllability.Basic
public import PaperLib.Optimization.Control.InvariantSet
public import PaperLib.Optimization.LinearProgramming.RobustDuality
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Discrete-Time LTI Systems and Deadbeat Disturbance Feedback Prestabilization

This module formalizes Section 3.1 (control system dynamics and controllability assumption) and
Section 4.1 (deadbeat horizon and deadbeat disturbance feedback policy) of Georg Schildbach,
*Robust MPC for Large-scale Linear Systems* (`arXiv:2510.01794v2`):

1. **Discrete-time LTI system with additive disturbances**: one-step transition `dtStep` and
   multi-step trajectory `dtTrajectory` instantiated on `Matrix.disturbanceTrajectory` with
   unit disturbance matrix, together with initial/step evaluation lemmas, zero-disturbance
   reduction to `Matrix.controlTrajectory`, and variation-of-constants convolution unwinding.
2. **Block controllability matrix and deadbeat horizon**: the $M$-step controllability block
   matrix $\mathcal{P}_M = [A^{M-1} B \mid A^{M-2} B \mid \cdots \mid B]$
   (`controllabilityBlockMatrix`), range identification with `Matrix.reachableSubmoduleUpTo`,
   surjectivity and full row-rank equivalences, and the minimal deadbeat horizon
   `deadbeatHorizon` $M \le |n|$ under `Matrix.IsControllable A B`.
3. **Deadbeat disturbance feedback policy and Kronecker linear system**: the deadbeat gain
   sequence predicate `IsDeadbeatGainSeq`, equivalence with $M$-step deadbeat steering of
   arbitrary initial disturbances $d_0$, block-matrix equation
   $-A^M = \mathcal{P}_M [K_0^\top \cdots K_{M-1}^\top]^\top$, vectorized Kronecker linear
   system $-\mathrm{vec}(A^M) = (I_n \otimes \mathcal{P}_M)\,\mathrm{vec}(K_{\mathrm{stack}})$,
   existence at the minimal deadbeat horizon and any larger horizon $M \ge M_{\min}$,
   non-uniqueness degrees of freedom when $M |m| > |n|$, and recovery from a time-invariant
   nilpotent state-feedback gain $(A + B K_{\mathrm{ti}})^M = 0$.

## Main declarations

- `Papers.arxiv_2510_01794.dtStep`, `Papers.arxiv_2510_01794.dtTrajectory`,
  `Papers.arxiv_2510_01794.dtTrajectory_zero_disturbance`,
  `Papers.arxiv_2510_01794.dtTrajectory_eq_pow_add_sum`.
- `Papers.arxiv_2510_01794.controllabilityBlockMatrix`,
  `Papers.arxiv_2510_01794.range_controllabilityBlockMatrix_eq_reachableSubmoduleUpTo`,
  `Papers.arxiv_2510_01794.surjective_controllabilityBlockMatrix_iff`,
  `Papers.arxiv_2510_01794.rank_controllabilityBlockMatrix_eq_card_iff`,
  `Papers.arxiv_2510_01794.deadbeatHorizon`,
  `Papers.arxiv_2510_01794.deadbeatHorizon_le_card`,
  `Papers.arxiv_2510_01794.one_le_deadbeatHorizon`,
  `Papers.arxiv_2510_01794.reachableSubmoduleUpTo_deadbeatHorizon`,
  `Papers.arxiv_2510_01794.rank_controllabilityBlockMatrix_deadbeatHorizon`,
  `Papers.arxiv_2510_01794.lt_deadbeatHorizon_reachableSubmoduleUpTo_ne_top`.
- `Papers.arxiv_2510_01794.IsDeadbeatGainSeq`,
  `Papers.arxiv_2510_01794.isDeadbeatGainSeq_iff_controlTrajectory_eq_zero`,
  `Papers.arxiv_2510_01794.stackGainMatrices`,
  `Papers.arxiv_2510_01794.isDeadbeatGainSeq_iff_blockMul`,
  `Papers.arxiv_2510_01794.isDeadbeatGainSeq_iff_vecCol_eq`,
  `Papers.arxiv_2510_01794.rank_blockDiagControllability_eq_mul_card`,
  `Papers.arxiv_2510_01794.exists_deadbeatGainSeq_of_reachableSubmoduleUpTo_eq_top`,
  `Papers.arxiv_2510_01794.exists_deadbeatGainSeq`,
  `Papers.arxiv_2510_01794.exists_deadbeatGainSeq_of_ge`,
  `Papers.arxiv_2510_01794.isDeadbeatGainSeq_of_pow_add_mul_eq_zero`,
  `Papers.arxiv_2510_01794.pow_add_mul_eq_zero_of_charpoly_eq_X_pow`,
  `Papers.arxiv_2510_01794.isDeadbeatGainSeq_of_charpoly_eq_X_pow`.

## Source correspondence

In `RMPCforLSLinear_vs.tex` (`arXiv:2510.01794v2`):
- Eq. (1) (`RMPCforLSLinear_vs.tex:250`, Section 3.1):
  `dtStep`, `dtTrajectory`, `dtTrajectory_zero`, `dtTrajectory_succ`,
  `dtTrajectory_zero_disturbance`, `dtTrajectory_eq_pow_add_sum`.
- Assumption 1 (`RMPCforLSLinear_vs.tex:255`, Section 3.1): controllability assumption represented
  directly by `Matrix.IsControllable A B`.
- Definition 9 & Eq. (7) (`RMPCforLSLinear_vs.tex:345-356`, Section 4.1):
  `controllabilityBlockMatrix`, `range_controllabilityBlockMatrix_eq_reachableSubmoduleUpTo`,
  `surjective_controllabilityBlockMatrix_iff`, `rank_controllabilityBlockMatrix_eq_card_iff`,
  `deadbeatHorizon`, `deadbeatHorizon_le_card`, `one_le_deadbeatHorizon`,
  `reachableSubmoduleUpTo_deadbeatHorizon`, `rank_controllabilityBlockMatrix_deadbeatHorizon`,
  `lt_deadbeatHorizon_reachableSubmoduleUpTo_ne_top`.
- Lemma 10 (`RMPCforLSLinear_vs.tex:359, 414`, Section 4.1):
  `IsDeadbeatGainSeq`, `isDeadbeatGainSeq_iff_controlTrajectory_eq_zero`, `stackGainMatrices`,
  `isDeadbeatGainSeq_iff_blockMul`, `isDeadbeatGainSeq_iff_vecCol_eq`,
  `rank_blockDiagControllability_eq_mul_card`,
  `exists_deadbeatGainSeq_of_reachableSubmoduleUpTo_eq_top`, `exists_deadbeatGainSeq`.
- Remark 11 & Remark 12 (Section 4.1):
  `isDeadbeatGainSeq_of_pow_add_mul_eq_zero`, `pow_add_mul_eq_zero_of_charpoly_eq_X_pow`,
  `isDeadbeatGainSeq_of_charpoly_eq_X_pow`, `exists_deadbeatGainSeq_of_ge`,
  `exists_ne_deadbeatGainSeq_of_lt_mul_card`.

## Source notes

Two minor typographical slips in `RMPCforLSLinear_vs.tex`
(`arXiv:2510.01794v2`) are read with their intended notation:
- In Eq. (7) (`RMPCforLSLinear_vs.tex:351`), the second block column is written $A^{M-2} B_0$ for
  $A^{M-2} B$.
- In Remark 11 (`RMPCforLSLinear_vs.tex:439`), the static feedback gain dimension is printed as
  $K \in \mathbb{R}^m$ for $K \in \mathbb{R}^{m \times n}$.
-/

public section

namespace Papers.arxiv_2510_01794

open Matrix

/-! ### 1. Discrete-time LTI system with additive disturbances -/

section DiscreteTimeSystem

/-- One-step state transition $x_{k+1} = A x_k + B u_k + d_k$ of the discrete-time LTI system
with additive disturbance. -/
@[expose]
def dtStep {n m : Type*} [Fintype n] [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (x : n → ℝ) (u : m → ℝ) (d : n → ℝ) : n → ℝ :=
  A *ᵥ x + B *ᵥ u + d

/-- Definitional characterization of `dtStep`. -/
theorem dtStep_def {n m : Type*} [Fintype n] [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (x : n → ℝ) (u : m → ℝ) (d : n → ℝ) :
    dtStep A B x u d = A *ᵥ x + B *ᵥ u + d :=
  rfl

/-- Under zero disturbance $d = 0$, `dtStep` reduces to the nominal linear step $A x + B u$. -/
@[simp, grind =]
lemma dtStep_zero_disturbance {n m : Type*} [Fintype n] [Fintype m] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (x : n → ℝ) (u : m → ℝ) :
    dtStep A B x u 0 = A *ᵥ x + B *ᵥ u := by
  simp [dtStep]

/-- Multi-step state trajectory of $x_{k+1} = A x_k + B u_k + d_k$ starting from $x_0$, defined
via `Matrix.disturbanceTrajectory` with unit disturbance input matrix $E = I_n$. -/
@[expose]
def dtTrajectory {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) (d : ℕ → n → ℝ) : ℕ → n → ℝ :=
  Matrix.disturbanceTrajectory A B 1 x₀ u d

/-- Definitional characterization of `dtTrajectory`. -/
theorem dtTrajectory_def {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) (d : ℕ → n → ℝ) :
    dtTrajectory A B x₀ u d = Matrix.disturbanceTrajectory A B 1 x₀ u d :=
  rfl

/-- At time step $0$, `dtTrajectory A B x₀ u d` equals the initial state $x_0$. -/
@[simp, grind =]
lemma dtTrajectory_zero {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) (d : ℕ → n → ℝ) :
    dtTrajectory A B x₀ u d 0 = x₀ :=
  rfl

/-- One-step state transition equation $x_{k+1} = A x_k + B u_k + d_k$ along `dtTrajectory`. -/
@[simp, grind =]
lemma dtTrajectory_succ {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) (d : ℕ → n → ℝ) (k : ℕ) :
    dtTrajectory A B x₀ u d (k + 1) = A *ᵥ dtTrajectory A B x₀ u d k + B *ᵥ u k + d k := by
  simp [dtTrajectory]

/-- Expressing the recursive step of `dtTrajectory` via `dtStep`. -/
theorem dtTrajectory_succ_eq_dtStep {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) (d : ℕ → n → ℝ)
    (k : ℕ) :
    dtTrajectory A B x₀ u d (k + 1) = dtStep A B (dtTrajectory A B x₀ u d k) (u k) (d k) :=
  dtTrajectory_succ A B x₀ u d k

/-- Under identically zero disturbances $d = 0$, `dtTrajectory` coincides with the nominal
controlled trajectory `Matrix.controlTrajectory`. -/
theorem dtTrajectory_zero_disturbance {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    dtTrajectory A B x₀ u 0 = Matrix.controlTrajectory A B x₀ u := by
  funext k
  exact Matrix.disturbanceTrajectory_zero_disturbance_eq_controlTrajectory A B 1 x₀ u k

/-- Discrete-time variation-of-constants convolution formula for `dtTrajectory`:
$x_k = A^k x_0 + \sum_{j=0}^{k-1} A^{k-1-j}(B u_j + d_j)$. -/
theorem dtTrajectory_eq_pow_add_sum {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) (d : ℕ → n → ℝ)
    (k : ℕ) :
    dtTrajectory A B x₀ u d k =
      (A ^ k) *ᵥ x₀ + ∑ j ∈ Finset.range k, (A ^ (k - 1 - j)) *ᵥ (B *ᵥ u j + d j) := by
  simpa [dtTrajectory] using Matrix.disturbanceTrajectory_eq_pow_add_sum A B 1 x₀ u d k

/-- Superposition decomposition of `dtTrajectory` into the nominal trajectory under `(x₀, u)`
plus the zero-state disturbance trajectory under `(1, d)`. -/
theorem dtTrajectory_eq_controlTrajectory_add_disturbance {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : n → ℝ) (u : ℕ → m → ℝ)
    (d : ℕ → n → ℝ) (k : ℕ) :
    dtTrajectory A B x₀ u d k =
      Matrix.controlTrajectory A B x₀ u k + Matrix.controlTrajectory A 1 0 d k :=
  Matrix.disturbanceTrajectory_eq_controlTrajectory_add_controlTrajectory A B 1 x₀ u d k

end DiscreteTimeSystem

/-! ### 2. Block controllability matrix and deadbeat horizon -/

section DeadbeatHorizonSection

/-- The $M$-step controllability block matrix
$\mathcal{P}_M = [A^{M-1} B \mid A^{M-2} B \mid \cdots \mid B]$ of dimensions
$n \times (M \times m)$. -/
@[expose]
def controllabilityBlockMatrix {n m : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (M : ℕ) : Matrix n (Fin M × m) ℝ :=
  Matrix.of fun i p ↦ (A ^ (M - 1 - p.1.1) * B) i p.2

/-- Definitional characterization of `controllabilityBlockMatrix`. -/
theorem controllabilityBlockMatrix_def {n m : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (M : ℕ) :
    controllabilityBlockMatrix A B M =
      Matrix.of fun i p ↦ (A ^ (M - 1 - p.1.1) * B) i p.2 :=
  rfl

/-- Entry evaluation of `controllabilityBlockMatrix`. -/
@[simp, grind =]
lemma controllabilityBlockMatrix_apply {n m : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (M : ℕ) (i : n) (p : Fin M × m) :
    controllabilityBlockMatrix A B M i p = (A ^ (M - 1 - p.1.1) * B) i p.2 :=
  rfl

/-- Action of `controllabilityBlockMatrix A B M` on a stacked vector $v \in \mathbb{R}^{M \times m}$
as the block convolution sum $\sum_{j=0}^{M-1} A^{M-1-j} B v_j$. -/
theorem controllabilityBlockMatrix_mulVec {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (M : ℕ) (v : Fin M × m → ℝ) :
    controllabilityBlockMatrix A B M *ᵥ v =
      ∑ j : Fin M, (A ^ (M - 1 - j.1) * B) *ᵥ fun r ↦ v (j, r) := by
  ext i
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_apply]

/-- The column space of `controllabilityBlockMatrix A B M` equals the $M$-step reachable
submodule `Matrix.reachableSubmoduleUpTo A B M`. -/
theorem range_controllabilityBlockMatrix_eq_reachableSubmoduleUpTo {n m : Type*} [Fintype n]
    [DecidableEq n] [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (M : ℕ) :
    LinearMap.range (controllabilityBlockMatrix A B M).mulVecLin =
      Matrix.reachableSubmoduleUpTo A B M := by
  rw [← Matrix.range_forcedResponseLinearMap]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, rfl⟩
    refine ⟨fun k ↦ if h : k < M then fun r ↦ v (⟨k, h⟩, r) else 0, ?_⟩
    rw [Matrix.forcedResponseLinearMap_eq_sum, Matrix.mulVecLin_apply,
      controllabilityBlockMatrix_mulVec, Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp [Finset.mem_range.mp hk]
  · rintro _ ⟨u, rfl⟩
    refine ⟨fun p ↦ u p.1.1 p.2, ?_⟩
    rw [Matrix.forcedResponseLinearMap_eq_sum, Matrix.mulVecLin_apply,
      controllabilityBlockMatrix_mulVec]
    exact Fin.sum_univ_eq_sum_range (fun k ↦ (A ^ (M - 1 - k) * B) *ᵥ u k) M

/-- Surjectivity of `(controllabilityBlockMatrix A B M).mulVecLin` is equivalent to $M$-step
reachability of the entire state space $\mathbb{R}^n$. -/
theorem surjective_controllabilityBlockMatrix_iff {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (M : ℕ) :
    Function.Surjective (controllabilityBlockMatrix A B M).mulVecLin ↔
      Matrix.reachableSubmoduleUpTo A B M = ⊤ := by
  rw [← LinearMap.range_eq_top, range_controllabilityBlockMatrix_eq_reachableSubmoduleUpTo]

/-- Full row rank $\mathrm{rank}(\mathcal{P}_M) = |n|$ is equivalent to $M$-step reachability of
the entire state space $\mathbb{R}^n$. -/
theorem rank_controllabilityBlockMatrix_eq_card_iff {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (M : ℕ) :
    (controllabilityBlockMatrix A B M).rank = Fintype.card n ↔
      Matrix.reachableSubmoduleUpTo A B M = ⊤ := by
  rw [← Matrix.mulVec_surjective_iff_rank_eq_card, ← Matrix.coe_mulVecLin,
    surjective_controllabilityBlockMatrix_iff]

/-- Controllability of $(A, B)$ guarantees existence of a finite horizon $M$ at which
`Matrix.reachableSubmoduleUpTo A B M = ⊤`. -/
theorem exists_reachableSubmoduleUpTo_eq_top {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} (hctrl : Matrix.IsControllable A B) :
    ∃ M : ℕ, Matrix.reachableSubmoduleUpTo A B M = ⊤ :=
  ⟨Fintype.card n, Matrix.isControllable_iff_reachableSubmoduleUpTo_card.mp hctrl⟩

/-- The minimal deadbeat horizon $M \in \mathbb{N}$ of a controllable pair $(A, B)$, defined as
the least $M$ such that $\mathscr{R}_M(A, B) = \mathbb{R}^n$ (equivalently,
$\mathrm{rank}(\mathcal{P}_M) = |n|$). -/
noncomputable def deadbeatHorizon {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (hctrl : Matrix.IsControllable A B) : ℕ := by
  classical
  exact Nat.find (exists_reachableSubmoduleUpTo_eq_top hctrl)

/-- At the deadbeat horizon $M = \mathrm{deadbeatHorizon}(A, B)$, the $M$-step reachable submodule
equals the whole state space $\mathbb{R}^n$. -/
theorem reachableSubmoduleUpTo_deadbeatHorizon {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (hctrl : Matrix.IsControllable A B) :
    Matrix.reachableSubmoduleUpTo A B (deadbeatHorizon A B hctrl) = ⊤ := by
  classical
  exact Nat.find_spec (exists_reachableSubmoduleUpTo_eq_top hctrl)

/-- For every horizon $k < \mathrm{deadbeatHorizon}(A, B)$, the $k$-step reachable submodule is
strictly smaller than $\mathbb{R}^n$. -/
theorem lt_deadbeatHorizon_reachableSubmoduleUpTo_ne_top {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (hctrl : Matrix.IsControllable A B) {k : ℕ}
    (hk : k < deadbeatHorizon A B hctrl) :
    Matrix.reachableSubmoduleUpTo A B k ≠ ⊤ := by
  classical
  exact Nat.find_min (exists_reachableSubmoduleUpTo_eq_top hctrl) hk

/-- By Cayley–Hamilton finite-horizon truncation, the minimal deadbeat horizon satisfies
$M \le |n|$. -/
theorem deadbeatHorizon_le_card {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (hctrl : Matrix.IsControllable A B) :
    deadbeatHorizon A B hctrl ≤ Fintype.card n := by
  classical
  exact Nat.find_le (Matrix.isControllable_iff_reachableSubmoduleUpTo_card.mp hctrl)

/-- For any nonempty state index type `n`, the deadbeat horizon satisfies $1 \le M$. -/
theorem one_le_deadbeatHorizon {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Nonempty n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (hctrl : Matrix.IsControllable A B) :
    1 ≤ deadbeatHorizon A B hctrl := by
  refine Nat.one_le_iff_ne_zero.mpr fun h0 ↦ ?_
  have htop := reachableSubmoduleUpTo_deadbeatHorizon A B hctrl
  rw [h0, Matrix.reachableSubmoduleUpTo_zero] at htop
  exact bot_ne_top htop

/-- At the deadbeat horizon $M = \mathrm{deadbeatHorizon}(A, B)$, the controllability block matrix
$\mathcal{P}_M$ has full row rank $|n|$. -/
theorem rank_controllabilityBlockMatrix_deadbeatHorizon {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (hctrl : Matrix.IsControllable A B) :
    (controllabilityBlockMatrix A B (deadbeatHorizon A B hctrl)).rank = Fintype.card n :=
  (rank_controllabilityBlockMatrix_eq_card_iff A B _).mpr
    (reachableSubmoduleUpTo_deadbeatHorizon A B hctrl)

/-- Any horizon $M$ at which $\mathrm{rank}(\mathcal{P}_M) = |n|$ bounds `deadbeatHorizon` from
above. -/
theorem deadbeatHorizon_le_of_rank_eq_card {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (hctrl : Matrix.IsControllable A B) {M : ℕ}
    (hrank : (controllabilityBlockMatrix A B M).rank = Fintype.card n) :
    deadbeatHorizon A B hctrl ≤ M := by
  classical
  exact Nat.find_le ((rank_controllabilityBlockMatrix_eq_card_iff A B M).mp hrank)

/-- Strictly below `deadbeatHorizon`, $\mathrm{rank}(\mathcal{P}_k) \ne |n|$. -/
theorem lt_deadbeatHorizon_rank_ne_card {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (hctrl : Matrix.IsControllable A B) {k : ℕ}
    (hk : k < deadbeatHorizon A B hctrl) :
    (controllabilityBlockMatrix A B k).rank ≠ Fintype.card n := by
  rw [ne_eq, rank_controllabilityBlockMatrix_eq_card_iff]
  exact lt_deadbeatHorizon_reachableSubmoduleUpTo_ne_top A B hctrl hk

end DeadbeatHorizonSection

/-! ### 3. Deadbeat disturbance feedback policy and Kronecker linear system -/

section DeadbeatPolicySection

/-- A sequence of linear feedback gains $K_0, \dots, K_{M-1} \in \mathbb{R}^{m \times n}$ is a
*deadbeat gain sequence* of horizon $M$ for $(A, B)$ if
$-A^M = \sum_{j=0}^{M-1} A^{M-1-j} B K_j$. -/
@[expose]
def IsDeadbeatGainSeq {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (M : ℕ) (K : Fin M → Matrix m n ℝ) : Prop :=
  -A ^ M = ∑ j : Fin M, A ^ (M - 1 - j.1) * B * K j

/-- Definitional characterization of `IsDeadbeatGainSeq`. -/
theorem isDeadbeatGainSeq_def {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (M : ℕ) (K : Fin M → Matrix m n ℝ) :
    IsDeadbeatGainSeq A B M K = (-A ^ M = ∑ j : Fin M, A ^ (M - 1 - j.1) * B * K j) :=
  rfl

/-- Unfolding characterization of `IsDeadbeatGainSeq`. -/
@[simp, grind =]
lemma isDeadbeatGainSeq_iff {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {M : ℕ} {K : Fin M → Matrix m n ℝ} :
    IsDeadbeatGainSeq A B M K ↔ -A ^ M = ∑ j : Fin M, A ^ (M - 1 - j.1) * B * K j :=
  Iff.rfl

/-- A gain sequence $K_0, \dots, K_{M-1}$ is deadbeat if and only if the open-loop disturbance
feedback policy $\bar{u}_k = K_k d_0$ ($k < M$) drives every initial state $x_0 = d_0 \in
\mathbb{R}^n$ to $x_M = 0$ in $M$ steps. -/
theorem isDeadbeatGainSeq_iff_controlTrajectory_eq_zero {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (M : ℕ) (K : Fin M → Matrix m n ℝ) :
    IsDeadbeatGainSeq A B M K ↔
      ∀ d₀ : n → ℝ,
        Matrix.controlTrajectory A B d₀
          (fun k ↦ if h : k < M then K ⟨k, h⟩ *ᵥ d₀ else 0) M = 0 := by
  have htraj (d₀ : n → ℝ) :
      Matrix.controlTrajectory A B d₀
          (fun k ↦ if h : k < M then K ⟨k, h⟩ *ᵥ d₀ else 0) M =
        (A ^ M + ∑ j : Fin M, A ^ (M - 1 - j.1) * B * K j) *ᵥ d₀ := by
    rw [Matrix.controlTrajectory_eq_pow_add_sum, Matrix.add_mulVec, Matrix.sum_mulVec,
      Finset.sum_fin_eq_sum_range]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkM : k < M := Finset.mem_range.mp hk
    simp [hkM, Matrix.mulVec_mulVec]
  simp_rw [htraj]
  constructor
  · intro hK d₀
    rw [isDeadbeatGainSeq_iff] at hK
    rw [← hK, add_neg_cancel, Matrix.zero_mulVec]
  · intro hzero
    rw [isDeadbeatGainSeq_iff]
    ext r c
    have hc := congr_fun (hzero (Pi.single c 1)) r
    simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Pi.zero_apply] at hc
    exact (eq_neg_of_add_eq_zero_right hc).symm

/-- Trajectory formulation of `isDeadbeatGainSeq_iff_controlTrajectory_eq_zero` on `dtTrajectory`
with zero future disturbances. -/
theorem isDeadbeatGainSeq_iff_dtTrajectory_eq_zero {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (M : ℕ) (K : Fin M → Matrix m n ℝ) :
    IsDeadbeatGainSeq A B M K ↔
      ∀ d₀ : n → ℝ,
        dtTrajectory A B d₀ (fun k ↦ if h : k < M then K ⟨k, h⟩ *ᵥ d₀ else 0) 0 M = 0 := by
  simp_rw [dtTrajectory_zero_disturbance]
  exact isDeadbeatGainSeq_iff_controlTrajectory_eq_zero A B M K

/-- Vertical block stacking of a gain sequence $K_0, \dots, K_{M-1} \in \mathbb{R}^{m \times n}$
into a single matrix of type `Matrix (Fin M × m) n ℝ`. -/
@[expose]
def stackGainMatrices {n m : Type*} {M : ℕ} (K : Fin M → Matrix m n ℝ) :
    Matrix (Fin M × m) n ℝ :=
  Matrix.of fun p j ↦ K p.1 p.2 j

/-- Definitional characterization of `stackGainMatrices`. -/
theorem stackGainMatrices_def {n m : Type*} {M : ℕ} (K : Fin M → Matrix m n ℝ) :
    stackGainMatrices K = Matrix.of fun p j ↦ K p.1 p.2 j :=
  rfl

/-- Entry evaluation of `stackGainMatrices`. -/
@[simp, grind =]
lemma stackGainMatrices_apply {n m : Type*} {M : ℕ} (K : Fin M → Matrix m n ℝ) (p : Fin M × m)
    (j : n) :
    stackGainMatrices K p j = K p.1 p.2 j :=
  rfl

/-- Block-matrix characterization of `IsDeadbeatGainSeq`:
$-A^M = \mathcal{P}_M [K_0^\top \cdots K_{M-1}^\top]^\top$. -/
theorem isDeadbeatGainSeq_iff_blockMul {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (M : ℕ) (K : Fin M → Matrix m n ℝ) :
    IsDeadbeatGainSeq A B M K ↔
      -(A ^ M) = controllabilityBlockMatrix A B M * stackGainMatrices K := by
  rw [isDeadbeatGainSeq_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
  · ext r c
    have hrc := congr_fun (congr_fun h r) c
    simpa [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply] using hrc

private lemma blockDiagControllability_mulVec_vecCol {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (M : ℕ) (X : Matrix (Fin M × m) n ℝ) :
    Matrix.blockDiagMatrixSeq (fun _ : n ↦ controllabilityBlockMatrix A B M) *ᵥ Matrix.vecCol X =
      Matrix.vecCol (controllabilityBlockMatrix A B M * X) := by
  have hvec : Matrix.vecCol X = Matrix.stackVec fun c : n ↦ fun p : Fin M × m ↦ X p c := rfl
  rw [hvec, Matrix.blockDiagMatrixSeq_mulVec_stackVec]
  ext ⟨c, r⟩
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- Kronecker vectorized linear system characterization of `IsDeadbeatGainSeq`:
$-\mathrm{vec}(A^M) = \mathrm{diag}(\mathcal{P}_M, \dots, \mathcal{P}_M)\,
\mathrm{vec}(K_{\mathrm{stack}})$. -/
theorem isDeadbeatGainSeq_iff_vecCol_eq {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (M : ℕ) (K : Fin M → Matrix m n ℝ) :
    IsDeadbeatGainSeq A B M K ↔
      -(Matrix.vecCol (A ^ M)) =
        Matrix.blockDiagMatrixSeq (fun _ : n ↦ controllabilityBlockMatrix A B M) *ᵥ
          Matrix.vecCol (stackGainMatrices K) := by
  rw [isDeadbeatGainSeq_iff_blockMul, blockDiagControllability_mulVec_vecCol]
  constructor
  · intro h
    rw [← h]
    rfl
  · intro h
    have hunvec := congr_arg Matrix.unvecCol h
    rw [Matrix.unvecCol_vecCol] at hunvec
    rw [← hunvec]
    rfl

/-- Full row rank of the Kronecker block-diagonal matrix
$\mathrm{diag}(\mathcal{P}_M, \dots, \mathcal{P}_M) \in \mathbb{R}^{n^2 \times M m n}$ in
Lemma 10 (`RMPCforLSLinear_vs.tex:359, 435`): whenever $\mathrm{rank}(\mathcal{P}_M) = |n|$, the
$n$-fold block-diagonal matrix has full row rank $|n| \cdot |n|$. -/
theorem rank_blockDiagControllability_eq_mul_card {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (M : ℕ)
    (hrank : (controllabilityBlockMatrix A B M).rank = Fintype.card n) :
    (Matrix.blockDiagMatrixSeq (fun _ : n ↦ controllabilityBlockMatrix A B M)).rank =
      Fintype.card n * Fintype.card n := by
  let P := controllabilityBlockMatrix A B M
  have hsurjP : Function.Surjective P.mulVecLin :=
    (surjective_controllabilityBlockMatrix_iff A B M).mpr
      ((rank_controllabilityBlockMatrix_eq_card_iff A B M).mp hrank)
  have hsurjDiag :
      Function.Surjective (Matrix.blockDiagMatrixSeq (fun _ : n ↦ P)).mulVecLin := by
    intro y
    have hcol : ∀ k : n, ∃ xk : Fin M × m → ℝ, P *ᵥ xk = fun i ↦ y (k, i) := fun k ↦
      hsurjP (fun i ↦ y (k, i))
    choose x hx using hcol
    refine ⟨Matrix.stackVec x, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.blockDiagMatrixSeq_mulVec_stackVec]
    ext ⟨k, i⟩
    exact congr_fun (hx k) i
  rw [← Fintype.card_prod, ← Matrix.mulVec_surjective_iff_rank_eq_card, ← Matrix.coe_mulVecLin]
  exact hsurjDiag

/-- Existence of a deadbeat gain sequence of horizon $M$ whenever
`Matrix.reachableSubmoduleUpTo A B M = ⊤`. -/
theorem exists_deadbeatGainSeq_of_reachableSubmoduleUpTo_eq_top {n m : Type*} [Fintype n]
    [DecidableEq n] [Fintype m] {A : Matrix n n ℝ} {B : Matrix n m ℝ} {M : ℕ}
    (hreach : Matrix.reachableSubmoduleUpTo A B M = ⊤) :
    ∃ K : Fin M → Matrix m n ℝ, IsDeadbeatGainSeq A B M K := by
  have hsurj : Function.Surjective (controllabilityBlockMatrix A B M).mulVecLin :=
    (surjective_controllabilityBlockMatrix_iff A B M).mpr hreach
  have hcol : ∀ c : n, ∃ v : Fin M × m → ℝ,
      controllabilityBlockMatrix A B M *ᵥ v = fun r ↦ -(A ^ M) r c := fun c ↦
    hsurj (fun r ↦ -(A ^ M) r c)
  choose v hv using hcol
  refine ⟨fun j ↦ Matrix.of fun r c ↦ v c (j, r), ?_⟩
  rw [isDeadbeatGainSeq_iff_blockMul]
  ext r c
  have hrc := congr_fun (hv c) r
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hrc.symm

/-- Existence of a deadbeat disturbance feedback policy (Lemma 10, `RMPCforLSLinear_vs.tex:359`)
at the minimal deadbeat horizon $M = \mathrm{deadbeatHorizon}(A, B)$ for any controllable pair
$(A, B)$. -/
theorem exists_deadbeatGainSeq {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (hctrl : Matrix.IsControllable A B) :
    ∃ K : Fin (deadbeatHorizon A B hctrl) → Matrix m n ℝ,
      IsDeadbeatGainSeq A B (deadbeatHorizon A B hctrl) K :=
  exists_deadbeatGainSeq_of_reachableSubmoduleUpTo_eq_top
    (reachableSubmoduleUpTo_deadbeatHorizon A B hctrl)

/-- Existence of a deadbeat disturbance feedback policy for any horizon
$M \ge \mathrm{deadbeatHorizon}(A, B)$ (Remark 12(b), `RMPCforLSLinear_vs.tex:444`). -/
theorem exists_deadbeatGainSeq_of_ge {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (hctrl : Matrix.IsControllable A B) {M : ℕ}
    (hM : deadbeatHorizon A B hctrl ≤ M) :
    ∃ K : Fin M → Matrix m n ℝ, IsDeadbeatGainSeq A B M K := by
  have htop : Matrix.reachableSubmoduleUpTo A B M = ⊤ :=
    eq_top_iff.mpr <|
      (reachableSubmoduleUpTo_deadbeatHorizon A B hctrl) ▸
        Matrix.reachableSubmoduleUpTo_mono A B hM
  exact exists_deadbeatGainSeq_of_reachableSubmoduleUpTo_eq_top htop

/-- Additional degrees of freedom when $M |m| > |n|$ and $\mathscr{R}_M(A, B) = \mathbb{R}^n$
(Remark 12(a)–(b), `RMPCforLSLinear_vs.tex:444`): for every nonempty state index type `n`, there
exist at least two distinct deadbeat gain sequences of horizon $M$. -/
theorem exists_ne_deadbeatGainSeq_of_lt_mul_card {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [Nonempty n] {A : Matrix n n ℝ} {B : Matrix n m ℝ} {M : ℕ}
    (hreach : Matrix.reachableSubmoduleUpTo A B M = ⊤)
    (hdim : Fintype.card n < M * Fintype.card m) :
    ∃ K₁ K₂ : Fin M → Matrix m n ℝ,
      IsDeadbeatGainSeq A B M K₁ ∧ IsDeadbeatGainSeq A B M K₂ ∧ K₁ ≠ K₂ := by
  classical
  obtain ⟨K₁, hK₁⟩ := exists_deadbeatGainSeq_of_reachableSubmoduleUpTo_eq_top hreach
  have hnotinj : ¬ Function.Injective (controllabilityBlockMatrix A B M).mulVecLin := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin] at hle
    omega
  rw [injective_iff_map_eq_zero, not_forall] at hnotinj
  obtain ⟨w, hw⟩ := hnotinj
  rw [not_imp] at hw
  obtain ⟨hw0, hw_ne⟩ := hw
  obtain ⟨c₀⟩ := ‹Nonempty n›
  let K₂ : Fin M → Matrix m n ℝ := fun j ↦
    Matrix.of fun r c ↦ K₁ j r c + if c = c₀ then w (j, r) else 0
  have hK₂ : IsDeadbeatGainSeq A B M K₂ := by
    rw [isDeadbeatGainSeq_iff_blockMul] at hK₁ ⊢
    rw [hK₁]
    ext r c
    by_cases hc : c = c₀
    · subst hc
      have hmul :
          (controllabilityBlockMatrix A B M * stackGainMatrices K₂) r c =
            (controllabilityBlockMatrix A B M * stackGainMatrices K₁) r c +
              (controllabilityBlockMatrix A B M *ᵥ w) r := by
        simp [K₂, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
      have hwr : (controllabilityBlockMatrix A B M *ᵥ w) r = 0 := congr_fun hw0 r
      rw [hmul, hwr, add_zero]
    · simp [K₂, hc, Matrix.mul_apply]
  refine ⟨K₁, K₂, hK₁, hK₂, fun hEq ↦ hw_ne ?_⟩
  ext ⟨j, r⟩
  have hjr := congr_fun (congr_fun (congr_fun hEq j) r) c₀
  simpa [K₂] using hjr

private lemma pow_sub_pow_eq_sum {R : Type*} [Ring R] (C A : R) (M : ℕ) :
    C ^ M - A ^ M = ∑ k ∈ Finset.range M, A ^ (M - 1 - k) * (C - A) * C ^ k := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    have hshift :
        ∑ k ∈ Finset.range M, A ^ (M - k) * (C - A) * C ^ k =
          A * ∑ k ∈ Finset.range M, A ^ (M - 1 - k) * (C - A) * C ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkM : k < M := Finset.mem_range.mp hk
      rw [← mul_assoc, ← mul_assoc, ← pow_succ',
        show M - k = M - 1 - k + 1 by omega]
    rw [hshift, ← ih, mul_sub, ← pow_succ', sub_mul, ← pow_succ']
    abel

/-- **Time-invariant nilpotent deadbeat gain** (Remark 11): if a static state-feedback gain
$K_{\mathrm{ti}} \in \mathbb{R}^{m \times n}$ renders the closed-loop matrix
$A + B K_{\mathrm{ti}}$ nilpotent of index $M$, i.e. $(A + B K_{\mathrm{ti}})^M = 0$, then the
sequence $K_j = K_{\mathrm{ti}} (A + B K_{\mathrm{ti}})^j$ ($j < M$) satisfies
`IsDeadbeatGainSeq A B M`. -/
theorem isDeadbeatGainSeq_of_pow_add_mul_eq_zero {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K_ti : Matrix m n ℝ) (M : ℕ)
    (hnilp : (A + B * K_ti) ^ M = 0) :
    IsDeadbeatGainSeq A B M (fun j : Fin M ↦ K_ti * (A + B * K_ti) ^ j.1) := by
  rw [isDeadbeatGainSeq_iff]
  have htel := pow_sub_pow_eq_sum (A + B * K_ti) A M
  rw [hnilp, zero_sub, add_sub_cancel_left] at htel
  rw [htel, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.mul_assoc]

/-- Placing all $|n|$ closed-loop poles at $0$, i.e.
$\chi_{A + B K_{\mathrm{ti}}}(X) = X^{|n|}$, renders the closed-loop matrix
$A + B K_{\mathrm{ti}}$ nilpotent of index $|n|$ by the Cayley–Hamilton theorem. -/
theorem pow_add_mul_eq_zero_of_charpoly_eq_X_pow {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K_ti : Matrix m n ℝ)
    (hchar : (A + B * K_ti).charpoly = Polynomial.X ^ Fintype.card n) :
    (A + B * K_ti) ^ Fintype.card n = 0 := by
  have hch := Matrix.aeval_self_charpoly (A + B * K_ti)
  rw [hchar, map_pow, Polynomial.aeval_X] at hch
  exact hch

/-- Placing all $|n|$ closed-loop poles at $0$ via a static state-feedback gain
$K_{\mathrm{ti}} \in \mathbb{R}^{m \times n}$ induces a deadbeat gain sequence
$K_j = K_{\mathrm{ti}} (A + B K_{\mathrm{ti}})^j$ at horizon $M = |n|$. -/
theorem isDeadbeatGainSeq_of_charpoly_eq_X_pow {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K_ti : Matrix m n ℝ)
    (hchar : (A + B * K_ti).charpoly = Polynomial.X ^ Fintype.card n) :
    IsDeadbeatGainSeq A B (Fintype.card n)
      (fun j : Fin (Fintype.card n) ↦ K_ti * (A + B * K_ti) ^ j.1) :=
  isDeadbeatGainSeq_of_pow_add_mul_eq_zero A B K_ti (Fintype.card n)
    (pow_add_mul_eq_zero_of_charpoly_eq_X_pow A B K_ti hchar)

end DeadbeatPolicySection

end Papers.arxiv_2510_01794
