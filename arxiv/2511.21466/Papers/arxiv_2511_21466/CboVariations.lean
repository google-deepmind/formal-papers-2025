module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William De Deyn, Michael Herty, Giovanni
   Samaey, "Mean-Field Model for Two-Layer Neural Networks Trained with Consensus-Based
   Optimization", arXiv:2511.21466 (v3), https://arxiv.org/abs/2511.21466. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Adam
public import Papers.arxiv_2511_21466.ConsensusBasedOpt

/-!
# Variations of CBO: Hybrid Adam–CBO and Multi-Task CBO

Formalization of Hybrid Adam–CBO and Multi-Task CBO (including equal-count particle-task dynamics,
contiguous block task assignment, and general assigned multi-task CBO) from Section 3 of De Deyn,
Herty, and Samaey, *Mean-Field Model for Two-Layer Neural Networks Trained with Consensus-Based
Optimization* (`arXiv:2511.21466v3`). All results are proved under standard Lean axioms.

## Main declarations

* **Hybrid Adam–CBO**: `hybridAdamCboStep`, `hybridAdamCboStep_params_eq_affine_comb`,
  `hybridAdamCboStep_zero`, `hybridAdamCboStep_one` (built directly over `Optimization.AdamParams`,
  `Optimization.AdamState`, `Optimization.adamStep`, and `cboStep`).
* **Multi-Task CBO**: `multiTaskWeightedRisk`, `multiTaskWeightedRisk_nonneg`,
  `multiTaskConsensusPoint`, `multiTaskConsensusPoint_eq_empirical_ratio`,
  `multiTaskConsensusPoint_mem_convexHull`, `multiTaskCboStep`, `multiTaskCboStep_snd`,
  `multiTaskCboIterates`, `multiTaskCboIterates_snd`, `multiTaskCboStep_const_task`.
* **Task-assigned Multi-Task CBO**: `blockTaskAssign`, `card_fiber_blockTaskAssign`,
  `multiTaskAssignedCboStep`, `multiTaskAssignedCboStep_snd`,
  `multiTaskAssignedCboStep_const_task`.

## Source correspondence

* Hybrid Adam–CBO (222) and Multi-Task CBO `\eqref{eq:multi_task_cbo}` (234, 254–261):
  `hybridAdamCboStep`, `multiTaskWeightedRisk`, `multiTaskConsensusPoint`, `multiTaskCboStep`,
  `multiTaskCboIterates`, `blockTaskAssign`, `multiTaskAssignedCboStep`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2511_21466

/-! ### Variations of CBO: Hybrid Adam–CBO and Multi-Task CBO -/

section CboVariations

/-- Hybrid Adam–CBO particle ensemble update step combining an `Optimization.adamStep` update
with weight `γ` and an anisotropic `cboStep` update with weight `1 - γ`. -/
noncomputable def hybridAdamCboStep {D N : ℕ} (α lam sigma γ : ℝ)
    (cfg : Optimization.AdamParams) (R : EuclideanSpace ℝ (Fin D) → ℝ)
    (st : Fin N → Optimization.AdamState (Fin D))
    (d ξ : Fin N → EuclideanSpace ℝ (Fin D)) (n : Fin N) :
    Optimization.AdamState (Fin D) :=
  let θ : Fin N → EuclideanSpace ℝ (Fin D) := fun m ↦ WithLp.toLp 2 (st m).params
  let V := cboConsensusPoint α R θ
  let adamNext := Optimization.adamStep cfg (st n) (d n).ofLp
  let sHat := fun i ↦ Optimization.adamFirstMomentHat cfg adamNext i
  let rHat := fun i ↦ Optimization.adamSecondMomentHat cfg adamNext i
  { step := adamNext.step
    params := fun i : Fin D ↦
      (st n).params i - γ * cfg.lr * (sHat i / (Real.sqrt (rHat i) + cfg.eps)) +
        (1 - γ) * (- lam * cfg.lr * ((st n).params i - V i) +
          sigma * Real.sqrt cfg.lr * (((st n).params i - V i) * ξ n i))
    firstMoment := adamNext.firstMoment
    secondMoment := adamNext.secondMoment }

lemma hybridAdamCboStep_def {D N : ℕ} (α lam sigma γ : ℝ)
    (cfg : Optimization.AdamParams) (R : EuclideanSpace ℝ (Fin D) → ℝ)
    (st : Fin N → Optimization.AdamState (Fin D))
    (d ξ : Fin N → EuclideanSpace ℝ (Fin D)) (n : Fin N) :
    hybridAdamCboStep α lam sigma γ cfg R st d ξ n =
      let θ : Fin N → EuclideanSpace ℝ (Fin D) := fun m ↦ WithLp.toLp 2 (st m).params
      let V := cboConsensusPoint α R θ
      let adamNext := Optimization.adamStep cfg (st n) (d n).ofLp
      let sHat := fun i ↦ Optimization.adamFirstMomentHat cfg adamNext i
      let rHat := fun i ↦ Optimization.adamSecondMomentHat cfg adamNext i
      { step := adamNext.step
        params := fun i : Fin D ↦
          (st n).params i - γ * cfg.lr * (sHat i / (Real.sqrt (rHat i) + cfg.eps)) +
            (1 - γ) * (- lam * cfg.lr * ((st n).params i - V i) +
              sigma * Real.sqrt cfg.lr * (((st n).params i - V i) * ξ n i))
        firstMoment := adamNext.firstMoment
        secondMoment := adamNext.secondMoment } := rfl

@[simp, grind =] lemma hybridAdamCboStep_step {D N : ℕ} (α lam sigma γ : ℝ)
    (cfg : Optimization.AdamParams) (R : EuclideanSpace ℝ (Fin D) → ℝ)
    (st : Fin N → Optimization.AdamState (Fin D))
    (d ξ : Fin N → EuclideanSpace ℝ (Fin D)) (n : Fin N) :
    (hybridAdamCboStep α lam sigma γ cfg R st d ξ n).step = (st n).step + 1 := rfl

@[simp, grind =] lemma hybridAdamCboStep_firstMoment {D N : ℕ} (α lam sigma γ : ℝ)
    (cfg : Optimization.AdamParams) (R : EuclideanSpace ℝ (Fin D) → ℝ)
    (st : Fin N → Optimization.AdamState (Fin D))
    (d ξ : Fin N → EuclideanSpace ℝ (Fin D)) (n : Fin N) :
    (hybridAdamCboStep α lam sigma γ cfg R st d ξ n).firstMoment =
      (Optimization.adamStep cfg (st n) (d n).ofLp).firstMoment := rfl

@[simp, grind =] lemma hybridAdamCboStep_secondMoment {D N : ℕ} (α lam sigma γ : ℝ)
    (cfg : Optimization.AdamParams) (R : EuclideanSpace ℝ (Fin D) → ℝ)
    (st : Fin N → Optimization.AdamState (Fin D))
    (d ξ : Fin N → EuclideanSpace ℝ (Fin D)) (n : Fin N) :
    (hybridAdamCboStep α lam sigma γ cfg R st d ξ n).secondMoment =
      (Optimization.adamStep cfg (st n) (d n).ofLp).secondMoment := rfl

@[simp, grind =] lemma hybridAdamCboStep_params_apply {D N : ℕ} (α lam sigma γ : ℝ)
    (cfg : Optimization.AdamParams) (R : EuclideanSpace ℝ (Fin D) → ℝ)
    (st : Fin N → Optimization.AdamState (Fin D))
    (d ξ : Fin N → EuclideanSpace ℝ (Fin D)) (n : Fin N) (i : Fin D) :
    (hybridAdamCboStep α lam sigma γ cfg R st d ξ n).params i =
      (st n).params i - γ * cfg.lr *
        (Optimization.adamFirstMomentHat cfg (Optimization.adamStep cfg (st n) (d n).ofLp) i /
          (Real.sqrt
            (Optimization.adamSecondMomentHat cfg
              (Optimization.adamStep cfg (st n) (d n).ofLp) i) + cfg.eps)) +
        (1 - γ) * (- lam * cfg.lr * ((st n).params i -
            cboConsensusPoint α R (fun m : Fin N ↦ WithLp.toLp 2 (st m).params) i) +
          sigma * Real.sqrt cfg.lr * (((st n).params i -
            cboConsensusPoint α R (fun m : Fin N ↦ WithLp.toLp 2 (st m).params) i) *
              ξ n i)) := rfl

/-- **Affine/convex combination decomposition of Hybrid Adam–CBO**: for every `γ ∈ ℝ`, the
updated particle position is `γ • adam_params + (1 - γ) • cbo_params`. -/
theorem hybridAdamCboStep_params_eq_affine_comb {D N : ℕ} (α lam sigma γ : ℝ)
    (cfg : Optimization.AdamParams) (R : EuclideanSpace ℝ (Fin D) → ℝ)
    (st : Fin N → Optimization.AdamState (Fin D))
    (d ξ : Fin N → EuclideanSpace ℝ (Fin D)) (n : Fin N) :
    WithLp.toLp 2 (hybridAdamCboStep α lam sigma γ cfg R st d ξ n).params =
      γ • WithLp.toLp 2 (Optimization.adamStep cfg (st n) (d n).ofLp).params +
        (1 - γ) • cboStep α cfg.lr lam sigma R (fun m : Fin N ↦ WithLp.toLp 2 (st m).params) ξ n :=
  by
  ext i
  simp only [hybridAdamCboStep_params_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Optimization.adamStep_params_eq_hat, cboStep_def, cboParticleStep_apply]
  ring

@[simp] theorem hybridAdamCboStep_zero {D N : ℕ} (α lam sigma : ℝ)
    (cfg : Optimization.AdamParams) (R : EuclideanSpace ℝ (Fin D) → ℝ)
    (st : Fin N → Optimization.AdamState (Fin D))
    (d ξ : Fin N → EuclideanSpace ℝ (Fin D)) (n : Fin N) :
    WithLp.toLp 2 (hybridAdamCboStep α lam sigma 0 cfg R st d ξ n).params =
      cboStep α cfg.lr lam sigma R (fun m : Fin N ↦ WithLp.toLp 2 (st m).params) ξ n := by
  rw [hybridAdamCboStep_params_eq_affine_comb]; simp

@[simp] theorem hybridAdamCboStep_one {D N : ℕ} (α lam sigma : ℝ)
    (cfg : Optimization.AdamParams) (R : EuclideanSpace ℝ (Fin D) → ℝ)
    (st : Fin N → Optimization.AdamState (Fin D))
    (d ξ : Fin N → EuclideanSpace ℝ (Fin D)) (n : Fin N) :
    hybridAdamCboStep α lam sigma 1 cfg R st d ξ n =
      Optimization.adamStep cfg (st n) (d n).ofLp := by
  ext i
  · rfl
  · have h := congrArg (fun v : EuclideanSpace ℝ (Fin D) ↦ v i)
      (hybridAdamCboStep_params_eq_affine_comb α lam sigma 1 cfg R st d ξ n)
    simpa using h
  · rfl
  · rfl

/-- Multi-task weighted empirical risk `R̂(θ) = ∑_{p} κ_p R̂(θ, T_p)`. -/
noncomputable def multiTaskWeightedRisk {Θ : Type*} {P : ℕ} (κ : Fin P → ℝ)
    (R : Θ → Fin P → ℝ) (θ : Θ) : ℝ := ∑ p : Fin P, κ p * R θ p

lemma multiTaskWeightedRisk_def {Θ : Type*} {P : ℕ} (κ : Fin P → ℝ) (R : Θ → Fin P → ℝ) (θ : Θ) :
    multiTaskWeightedRisk κ R θ = ∑ p : Fin P, κ p * R θ p := rfl

theorem multiTaskWeightedRisk_nonneg {Θ : Type*} {P : ℕ} {κ : Fin P → ℝ} {R : Θ → Fin P → ℝ}
    {θ : Θ} (hκ : ∀ p : Fin P, 0 ≤ κ p) (hR : ∀ p : Fin P, 0 ≤ R θ p) :
    0 ≤ multiTaskWeightedRisk κ R θ :=
  Finset.sum_nonneg fun p _ ↦ mul_nonneg (hκ p) (hR p)

/-- Task-specific consensus point `V(T) = ∑_{n} β(θ_n, T) • θ_n` computed from the shared
`N`-particle ensemble `θ` evaluated on task `T`. -/
noncomputable def multiTaskConsensusPoint {D N : ℕ} {Task : Type*} (α : ℝ)
    (R : EuclideanSpace ℝ (Fin D) → Task → ℝ)
    (θ : Fin N → EuclideanSpace ℝ (Fin D)) (T : Task) : EuclideanSpace ℝ (Fin D) :=
  cboConsensusPoint α (fun x ↦ R x T) θ

lemma multiTaskConsensusPoint_def {D N : ℕ} {Task : Type*} (α : ℝ)
    (R : EuclideanSpace ℝ (Fin D) → Task → ℝ)
    (θ : Fin N → EuclideanSpace ℝ (Fin D)) (T : Task) :
    multiTaskConsensusPoint α R θ T = cboConsensusPoint α (fun x ↦ R x T) θ := rfl

theorem multiTaskConsensusPoint_eq_empirical_ratio {D N : ℕ} {Task : Type*} (hN : 0 < N)
    (α : ℝ) (R : EuclideanSpace ℝ (Fin D) → Task → ℝ)
    (θ : Fin N → EuclideanSpace ℝ (Fin D)) (T : Task) :
    multiTaskConsensusPoint α R θ T =
      ((N : ℝ)⁻¹ * ∑ m : Fin N, Real.exp (-α * R (θ m) T))⁻¹ •
        ((N : ℝ)⁻¹ • ∑ n : Fin N, Real.exp (-α * R (θ n) T) • θ n) :=
  cboConsensusPoint_eq_empirical_ratio hN α (fun x ↦ R x T) θ

theorem multiTaskConsensusPoint_mem_convexHull {D N : ℕ} {Task : Type*} (hN : 0 < N)
    (α : ℝ) (R : EuclideanSpace ℝ (Fin D) → Task → ℝ)
    (θ : Fin N → EuclideanSpace ℝ (Fin D)) (T : Task) :
    multiTaskConsensusPoint α R θ T ∈ convexHull ℝ (Set.range θ) :=
  cboConsensusPoint_mem_convexHull hN α (fun x ↦ R x T) θ

/-- Equal-count Multi-Task CBO update (`N = P`) on particle-task pairs `(θ, tasks)`: updates each
particle `n` toward `V(tasks n)` while keeping the task parameter vector `tasks` invariant. -/
noncomputable def multiTaskCboStep {D N : ℕ} {Task : Type*} (α dt lam sigma : ℝ)
    (R : EuclideanSpace ℝ (Fin D) → Task → ℝ)
    (state : (Fin N → EuclideanSpace ℝ (Fin D)) × (Fin N → Task))
    (ξ : Fin N → EuclideanSpace ℝ (Fin D)) :
    (Fin N → EuclideanSpace ℝ (Fin D)) × (Fin N → Task) :=
  (fun n : Fin N ↦ cboParticleStep dt lam sigma
    (state.1 n) (multiTaskConsensusPoint α R state.1 (state.2 n)) (ξ n), state.2)

lemma multiTaskCboStep_def {D N : ℕ} {Task : Type*} (α dt lam sigma : ℝ)
    (R : EuclideanSpace ℝ (Fin D) → Task → ℝ)
    (state : (Fin N → EuclideanSpace ℝ (Fin D)) × (Fin N → Task))
    (ξ : Fin N → EuclideanSpace ℝ (Fin D)) :
    multiTaskCboStep α dt lam sigma R state ξ =
      (fun n : Fin N ↦ cboParticleStep dt lam sigma (state.1 n)
        (multiTaskConsensusPoint α R state.1 (state.2 n)) (ξ n), state.2) := rfl

@[simp, grind =] theorem multiTaskCboStep_snd {D N : ℕ} {Task : Type*} (α dt lam sigma : ℝ)
    (R : EuclideanSpace ℝ (Fin D) → Task → ℝ)
    (state : (Fin N → EuclideanSpace ℝ (Fin D)) × (Fin N → Task))
    (ξ : Fin N → EuclideanSpace ℝ (Fin D)) :
    (multiTaskCboStep α dt lam sigma R state ξ).2 = state.2 := rfl

/-- Multi-step Multi-Task CBO trajectory `k ↦ (θ^k, T^k)`. -/
noncomputable def multiTaskCboIterates {D N : ℕ} {Task : Type*} (α dt lam sigma : ℝ)
    (R : EuclideanSpace ℝ (Fin D) → Task → ℝ)
    (θ₀ : Fin N → EuclideanSpace ℝ (Fin D)) (tasks : Fin N → Task)
    (ξ : ℕ → Fin N → EuclideanSpace ℝ (Fin D)) :
    ℕ → (Fin N → EuclideanSpace ℝ (Fin D)) × (Fin N → Task)
  | 0 => (θ₀, tasks)
  | k + 1 => multiTaskCboStep α dt lam sigma R
      (multiTaskCboIterates α dt lam sigma R θ₀ tasks ξ k) (ξ k)

@[simp] lemma multiTaskCboIterates_zero {D N : ℕ} {Task : Type*} (α dt lam sigma : ℝ)
    (R : EuclideanSpace ℝ (Fin D) → Task → ℝ) (θ₀ : Fin N → EuclideanSpace ℝ (Fin D))
    (tasks : Fin N → Task) (ξ : ℕ → Fin N → EuclideanSpace ℝ (Fin D)) :
    multiTaskCboIterates α dt lam sigma R θ₀ tasks ξ 0 = (θ₀, tasks) := rfl
@[simp] lemma multiTaskCboIterates_succ {D N : ℕ} {Task : Type*} (α dt lam sigma : ℝ)
    (R : EuclideanSpace ℝ (Fin D) → Task → ℝ) (θ₀ : Fin N → EuclideanSpace ℝ (Fin D))
    (tasks : Fin N → Task) (ξ : ℕ → Fin N → EuclideanSpace ℝ (Fin D)) (k : ℕ) :
    multiTaskCboIterates α dt lam sigma R θ₀ tasks ξ (k + 1) =
      multiTaskCboStep α dt lam sigma R
        (multiTaskCboIterates α dt lam sigma R θ₀ tasks ξ k) (ξ k) := rfl

@[simp] theorem multiTaskCboIterates_snd {D N : ℕ} {Task : Type*} (α dt lam sigma : ℝ)
    (R : EuclideanSpace ℝ (Fin D) → Task → ℝ) (θ₀ : Fin N → EuclideanSpace ℝ (Fin D))
    (tasks : Fin N → Task) (ξ : ℕ → Fin N → EuclideanSpace ℝ (Fin D)) (k : ℕ) :
    (multiTaskCboIterates α dt lam sigma R θ₀ tasks ξ k).2 = tasks := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ih]

theorem multiTaskCboStep_const_task {D N : ℕ} {Task : Type*} (α dt lam sigma : ℝ)
    (R : EuclideanSpace ℝ (Fin D) → Task → ℝ) (θ : Fin N → EuclideanSpace ℝ (Fin D))
    (T₀ : Task) (ξ : Fin N → EuclideanSpace ℝ (Fin D)) :
    (multiTaskCboStep α dt lam sigma R (θ, fun _ ↦ T₀) ξ).1 =
      cboStep α dt lam sigma (fun x ↦ R x T₀) θ ξ := rfl

/-- Contiguous block particle-to-task assignment `n ↦ ⌊n / m⌋` assigning `m` particles per task
across `m * P` particles and `P` tasks. -/
def blockTaskAssign {P m : ℕ} (n : Fin (m * P)) : Fin P := ⟨n.1 / m, Nat.div_lt_of_lt_mul n.2⟩

lemma blockTaskAssign_def {P m : ℕ} (n : Fin (m * P)) :
    blockTaskAssign n = ⟨n.1 / m, Nat.div_lt_of_lt_mul n.2⟩ := rfl

/-- Exactly `m` particles in `Fin (m * P)` are assigned to each task `p : Fin P` under
`blockTaskAssign` (`0 < m`). -/
theorem card_fiber_blockTaskAssign {P m : ℕ} (hm : 0 < m) (p : Fin P) :
    ((Finset.univ : Finset (Fin (m * P))).filter (fun n ↦ blockTaskAssign n = p)).card = m := by
  have hbij :
      ((Finset.univ : Finset (Fin (m * P))).filter (fun n ↦ blockTaskAssign n = p)).card =
        (Finset.univ : Finset (Fin m)).card := by
    refine Finset.card_bij
      (fun n _ ↦ ⟨n.1 % m, Nat.mod_lt n.1 hm⟩)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro n₁ h₁ n₂ h₂ heq
      have hdiv₁ : n₁.1 / m = p.1 := congrArg Fin.val (Finset.mem_filter.mp h₁).2
      have hdiv₂ : n₂.1 / m = p.1 := congrArg Fin.val (Finset.mem_filter.mp h₂).2
      have hmod : n₁.1 % m = n₂.1 % m := congrArg Fin.val heq
      ext
      rw [← Nat.div_add_mod n₁.1 m, ← Nat.div_add_mod n₂.1 m, hdiv₁, hdiv₂, hmod]
    · intro r _
      have hlt : m * p.1 + r.1 < m * P := by
        calc
          m * p.1 + r.1 < m * p.1 + m := Nat.add_lt_add_left r.2 (m * p.1)
          _ = m * (p.1 + 1) := by ring
          _ ≤ m * P := Nat.mul_le_mul_left m p.2
      refine ⟨⟨m * p.1 + r.1, hlt⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        ext
        simp only [blockTaskAssign_def, Nat.mul_add_div hm, Nat.div_eq_of_lt r.2, add_zero]
      · ext
        simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
  rw [hbij, Finset.card_univ, Fintype.card_fin]

/-- General Multi-Task CBO update for `N` particles and `P` tasks via assignment map
`assign : Fin N → Fin P`: all `N` particles are recycled to form each task's consensus point,
and particle `n` moves toward `V(tasks (assign n))`. -/
noncomputable def multiTaskAssignedCboStep {D N P : ℕ} {Task : Type*} (α dt lam sigma : ℝ)
    (R : EuclideanSpace ℝ (Fin D) → Task → ℝ) (assign : Fin N → Fin P)
    (state : (Fin N → EuclideanSpace ℝ (Fin D)) × (Fin P → Task))
    (ξ : Fin N → EuclideanSpace ℝ (Fin D)) :
    (Fin N → EuclideanSpace ℝ (Fin D)) × (Fin P → Task) :=
  (fun n : Fin N ↦ cboParticleStep dt lam sigma (state.1 n)
    (multiTaskConsensusPoint α R state.1 (state.2 (assign n))) (ξ n), state.2)

lemma multiTaskAssignedCboStep_def {D N P : ℕ} {Task : Type*} (α dt lam sigma : ℝ)
    (R : EuclideanSpace ℝ (Fin D) → Task → ℝ) (assign : Fin N → Fin P)
    (state : (Fin N → EuclideanSpace ℝ (Fin D)) × (Fin P → Task))
    (ξ : Fin N → EuclideanSpace ℝ (Fin D)) :
    multiTaskAssignedCboStep α dt lam sigma R assign state ξ =
      (fun n : Fin N ↦ cboParticleStep dt lam sigma (state.1 n)
        (multiTaskConsensusPoint α R state.1 (state.2 (assign n))) (ξ n), state.2) := rfl

@[simp, grind =] theorem multiTaskAssignedCboStep_snd {D N P : ℕ} {Task : Type*}
    (α dt lam sigma : ℝ) (R : EuclideanSpace ℝ (Fin D) → Task → ℝ) (assign : Fin N → Fin P)
    (state : (Fin N → EuclideanSpace ℝ (Fin D)) × (Fin P → Task))
    (ξ : Fin N → EuclideanSpace ℝ (Fin D)) :
    (multiTaskAssignedCboStep α dt lam sigma R assign state ξ).2 = state.2 := rfl

theorem multiTaskAssignedCboStep_const_task {D N P : ℕ} {Task : Type*} (α dt lam sigma : ℝ)
    (R : EuclideanSpace ℝ (Fin D) → Task → ℝ) (assign : Fin N → Fin P)
    (θ : Fin N → EuclideanSpace ℝ (Fin D)) (T₀ : Task) (ξ : Fin N → EuclideanSpace ℝ (Fin D)) :
    (multiTaskAssignedCboStep α dt lam sigma R assign (θ, fun _ ↦ T₀) ξ).1 =
      cboStep α dt lam sigma (fun x ↦ R x T₀) θ ξ := rfl

end CboVariations

end Papers.arxiv_2511_21466
