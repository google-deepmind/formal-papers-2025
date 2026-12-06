module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization)
from: Qifan Chen, Zhongshu Xu, Jinjin Zhang, Dongbin Xiu, "Targeted Digital Twin via Flow
Map Learning and Its Application to Fluid Dynamics", arXiv:2510.07549 (v1),
https://arxiv.org/abs/2510.07549v1. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2510_07549.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Dynamics.Flow

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Targeted Digital Twin Discrete Mathematical Framework (`arXiv:2510.07549v1`)

Formalization of Sections 1 and 2 of Qifan Chen, Zhongshu Xu, Jinjin Zhang, and Dongbin Xiu,
*Targeted Digital Twin via Flow Map Learning and Its Application to Fluid Dynamics*
(`arXiv:2510.07549v1`), establishing the mathematical properties of full digital twins,
quantities of interest (QoIs), memory-based flow map learning (FML), and synchronized targeted
digital twins (tDTs) within the physical-to-digital-digital-to-physical (PDDP) framework.

## Main declarations

* `Papers.arxiv_2510_07549.timeGrid_zero`, `Papers.arxiv_2510_07549.timeGrid_succ`,
  `Papers.arxiv_2510_07549.timeGrid_strictMono`: properties of the uniform discrete time grid
  $t_n = n \Delta t$.
* `Papers.arxiv_2510_07549.isContinuousTrajectory_shift`: autonomous time-shift invariance for
  the continuous-time full digital twin $u_t = \mathcal{F}(u; \alpha)$.
* `Papers.arxiv_2510_07549.DiscreteFullTwin.orbit_zero`,
  `Papers.arxiv_2510_07549.DiscreteFullTwin.orbit_succ`,
  `Papers.arxiv_2510_07549.discreteFullTwin_orbit_eq_flow`: discrete full digital twin
  $U_{n+1} = F(U_n; p)$ recurrence and stroboscopic flow-sampling bridge.
* `Papers.arxiv_2510_07549.inducedQoISequence_zero`,
  `Papers.arxiv_2510_07549.inducedQoISequence_succ`: induced QoI trajectory
  $V_{n+1} = H(F(U_n; p); q)$.
* `Papers.arxiv_2510_07549.exists_nonCommuting_qoi_propagator`,
  `Papers.arxiv_2510_07549.exists_distinct_qoi_next_of_same_present`,
  `Papers.arxiv_2510_07549.exists_twin_no_memoryless_qoi_propagator`: non-commutativity of $H$ and
  $F$ and failure of memoryless 1-step QoI closures on `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2510_07549.MemoryForecaster.rollout_of_le`,
  `Papers.arxiv_2510_07549.MemoryForecaster.rollout_add_one`: memory-based FML forecaster
  $V_{n+1} = G(V_n, \dots, V_{n - n_M}; \gamma)$.
* `Papers.arxiv_2510_07549.SynchronizedTDT.isSynchronizedWith_syncWindow`,
  `Papers.arxiv_2510_07549.synchronized_rollout_eq_inducedQoI`,
  `Papers.arxiv_2510_07549.synchronized_closedLoopControl_eq`: synchronized targeted digital twin
  (`Definition 2.1`) exact rollout and closed-loop PDDP equivalence theorems.
* `Papers.arxiv_2510_07549.flowMap_iterate_eq`,
  `Papers.arxiv_2510_07549.autonomousFMLLoss_nonneg`,
  `Papers.arxiv_2510_07549.autonomousFMLLoss_eq_zero_iff`,
  `Papers.arxiv_2510_07549.memoryForecaster_zero_eq_autonomous`: autonomous FML,
  semigroup flow-map iteration $\Phi_{k \Delta t}(x) = \Phi_{\Delta t}^{[k]}(x)$, one-step squared
  loss, and reduction of memory $n_M = 0$ in Eq. (8) (`main.tex:307`) to Eq. (7)
  (`main.tex:294`).
* `Papers.arxiv_2510_07549.oscillatorContinuousTwin`,
  `Papers.arxiv_2510_07549.oscillatorContinuousQoI`, `Papers.arxiv_2510_07549.oscillatorFlow`,
  `Papers.arxiv_2510_07549.oscillatorDiscreteTwin`,
  `Papers.arxiv_2510_07549.oscillatorDiscreteQoI`,
  `Papers.arxiv_2510_07549.oscillatorForecaster`, `Papers.arxiv_2510_07549.oscillatorTDT`,
  `Papers.arxiv_2510_07549.oscillatorAutonomousFlowMap`,
  `Papers.arxiv_2510_07549.oscillatorWitness_nondegenerate`: concrete non-degenerate $n = 2$
  damped rotational linear oscillator witness ($N_U = 2, N_p = 2, N_v = 1$) inhabiting every
  custom structure and demonstrating exact Mori-Zwanzig memory-$1$ closure.

## Source correspondence

* Section 1, Fig. 1 (`PDDP_time.pdf`) and Section 2.3 (`Definition 2.1`): `SynchronizedTDT`,
  `Papers.arxiv_2510_07549.IsSynchronizedWith`,
  `Papers.arxiv_2510_07549.synchronized_rollout_eq_inducedQoI`.
* Section 2.1: `Papers.arxiv_2510_07549.timeGrid`,
  `Papers.arxiv_2510_07549.ContinuousFullTwin`,
  `Papers.arxiv_2510_07549.isContinuousTrajectory_shift`,
  `Papers.arxiv_2510_07549.DiscreteFullTwin`,
  `Papers.arxiv_2510_07549.discreteFullTwin_orbit_eq_flow`.
* Section 2.2:
  `Papers.arxiv_2510_07549.ContinuousQoIMap`, `Papers.arxiv_2510_07549.DiscreteQoIMap`,
  `Papers.arxiv_2510_07549.inducedQoISequence`,
  `Papers.arxiv_2510_07549.exists_nonCommuting_qoi_propagator`,
  `Papers.arxiv_2510_07549.exists_distinct_qoi_next_of_same_present`.
* Section 2.3–2.4:
  `Papers.arxiv_2510_07549.MemoryForecaster`,
  `Papers.arxiv_2510_07549.MemoryForecaster.rollout`,
  `Papers.arxiv_2510_07549.AutonomousFlowMap`, `Papers.arxiv_2510_07549.flowMap_iterate_eq`,
  `Papers.arxiv_2510_07549.autonomousFMLLoss`,
  `Papers.arxiv_2510_07549.memoryForecaster_zero_eq_autonomous`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_07549

/-! ### 1. Discrete Time Grid and Full Digital Twin -/

theorem timeGrid_def (dt : ℝ) (n : ℕ) : timeGrid dt n = (n : ℝ) * dt := rfl

@[simp, grind =]
theorem timeGrid_apply (dt : ℝ) (n : ℕ) : timeGrid dt n = (n : ℝ) * dt := rfl

/-- At step `0`, the discrete time grid starts at `0`. -/
theorem timeGrid_zero (dt : ℝ) : timeGrid dt 0 = 0 := by
  simp

/-- Advancing one step shifts the discrete time grid by `dt`. -/
theorem timeGrid_succ (dt : ℝ) (n : ℕ) : timeGrid dt (n + 1) = timeGrid dt n + dt := by
  simp [add_mul]

/-- For positive step size `0 < dt`, `timeGrid dt` is strictly monotone. -/
theorem timeGrid_strictMono {dt : ℝ} (hdt : 0 < dt) : StrictMono (timeGrid dt) := by
  intro m n hmn
  simp only [timeGrid_apply]
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hmn) hdt

theorem isContinuousTrajectory_def {U P : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (twin : ContinuousFullTwin U P) (α : P) (u : ℝ → U) :
    IsContinuousTrajectory twin α u ↔ ∀ t : ℝ, HasDerivAt u (twin.rhs (u t) α) t :=
  Iff.rfl

@[grind =]
theorem isContinuousTrajectory_iff {U P : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (twin : ContinuousFullTwin U P) (α : P) (u : ℝ → U) :
    IsContinuousTrajectory twin α u ↔ ∀ t : ℝ, HasDerivAt u (twin.rhs (u t) α) t :=
  Iff.rfl

/-- Autonomous time-shift invariance for `Eq. (1)` (`main.tex:188`): if `u` solves the
continuous full twin equation at parameter `α`, then `t ↦ u (t + s)` also solves it for any
shift `s : ℝ`. -/
theorem isContinuousTrajectory_shift {U P : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (twin : ContinuousFullTwin U P) (α : P) {u : ℝ → U}
    (hu : IsContinuousTrajectory twin α u) (s : ℝ) :
    IsContinuousTrajectory twin α (fun t ↦ u (t + s)) := by
  rw [isContinuousTrajectory_iff] at hu ⊢
  intro t
  convert (hu (t + s)).scomp_of_eq t ((hasDerivAt_id t).add_const s) (by simp) using 1 <;>
    first | rfl | simp

theorem DiscreteFullTwin.sampleTime_def {N_U N_p : ℕ} (twin : DiscreteFullTwin N_U N_p)
    (n : ℕ) : twin.sampleTime n = timeGrid twin.dt n := rfl

@[simp, grind =]
theorem DiscreteFullTwin.sampleTime_apply {N_U N_p : ℕ} (twin : DiscreteFullTwin N_U N_p)
    (n : ℕ) : twin.sampleTime n = timeGrid twin.dt n := rfl

/-- At step `0`, the discrete orbit equals the initial state `u₀`. -/
@[simp, grind =]
theorem DiscreteFullTwin.orbit_zero {N_U N_p : ℕ} (twin : DiscreteFullTwin N_U N_p)
    (u₀ : EuclideanSpace ℝ (Fin N_U)) (p : EuclideanSpace ℝ (Fin N_p)) :
    twin.orbit u₀ p 0 = u₀ := rfl

/-- One-step recurrence $U_{n+1} = F(U_n; p)$ for `DiscreteFullTwin.orbit`. -/
@[simp, grind =]
theorem DiscreteFullTwin.orbit_succ {N_U N_p : ℕ} (twin : DiscreteFullTwin N_U N_p)
    (u₀ : EuclideanSpace ℝ (Fin N_U)) (p : EuclideanSpace ℝ (Fin N_p)) (n : ℕ) :
    twin.orbit u₀ p (n + 1) = twin.step (twin.orbit u₀ p n) p := rfl

theorem DiscreteFullTwin.orbit_def {N_U N_p : ℕ} (twin : DiscreteFullTwin N_U N_p)
    (u₀ : EuclideanSpace ℝ (Fin N_U)) (p : EuclideanSpace ℝ (Fin N_p)) (n : ℕ) :
    twin.orbit u₀ p n = (fun u ↦ twin.step u p)^[n] u₀ := by
  induction n with
  | zero => exact twin.orbit_zero u₀ p
  | succ n ih => rw [twin.orbit_succ u₀ p n, ih, Function.iterate_succ_apply']

/-! ### 2. Quantities of Interest and Non-Commutativity -/

theorem inducedQoISequence_def {N_U N_v N_p N_q : ℕ} (twin : DiscreteFullTwin N_U N_p)
    (qoi : DiscreteQoIMap N_U N_v N_q) (u₀ : EuclideanSpace ℝ (Fin N_U))
    (p : EuclideanSpace ℝ (Fin N_p)) (q : EuclideanSpace ℝ (Fin N_q)) (n : ℕ) :
    inducedQoISequence twin qoi u₀ p q n = qoi.eval (twin.orbit u₀ p n) q := rfl

@[simp, grind =]
theorem inducedQoISequence_apply {N_U N_v N_p N_q : ℕ} (twin : DiscreteFullTwin N_U N_p)
    (qoi : DiscreteQoIMap N_U N_v N_q) (u₀ : EuclideanSpace ℝ (Fin N_U))
    (p : EuclideanSpace ℝ (Fin N_p)) (q : EuclideanSpace ℝ (Fin N_q)) (n : ℕ) :
    inducedQoISequence twin qoi u₀ p q n = qoi.eval (twin.orbit u₀ p n) q := rfl

/-- At step `0`, `inducedQoISequence` evaluates `qoi` at the initial state `u₀`. -/
theorem inducedQoISequence_zero {N_U N_v N_p N_q : ℕ} (twin : DiscreteFullTwin N_U N_p)
    (qoi : DiscreteQoIMap N_U N_v N_q) (u₀ : EuclideanSpace ℝ (Fin N_U))
    (p : EuclideanSpace ℝ (Fin N_p)) (q : EuclideanSpace ℝ (Fin N_q)) :
    inducedQoISequence twin qoi u₀ p q 0 = qoi.eval u₀ q := by
  rw [inducedQoISequence_apply twin, twin.orbit_zero]

/-- One-step QoI dynamics $V_{n+1} = H(U_{n+1}; q) = H(F(U_n; p); q)$. -/
theorem inducedQoISequence_succ {N_U N_v N_p N_q : ℕ} (twin : DiscreteFullTwin N_U N_p)
    (qoi : DiscreteQoIMap N_U N_v N_q) (u₀ : EuclideanSpace ℝ (Fin N_U))
    (p : EuclideanSpace ℝ (Fin N_p)) (q : EuclideanSpace ℝ (Fin N_q)) (n : ℕ) :
    inducedQoISequence twin qoi u₀ p q (n + 1) =
      qoi.eval (twin.step (twin.orbit u₀ p n) p) q := by
  rw [inducedQoISequence_apply twin, twin.orbit_succ]

/-- Non-commutativity of the QoI observation operator $H$ and the full-state propagator $F$ on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_nonCommuting_qoi_propagator (N_p N_q : ℕ) :
    ∃ (twin : DiscreteFullTwin 2 N_p) (qoi : DiscreteQoIMap 2 2 N_q)
      (p : EuclideanSpace ℝ (Fin N_p)) (q : EuclideanSpace ℝ (Fin N_q))
      (u : EuclideanSpace ℝ (Fin 2)),
      qoi.eval (twin.step u p) q ≠ twin.step (qoi.eval u q) p := by
  let twin : DiscreteFullTwin 2 N_p :=
    ⟨1, zero_lt_one, fun u _ ↦ !₂[3 / 10 * u 0 - 2 / 5 * u 1, 2 / 5 * u 0 + 3 / 10 * u 1]⟩
  let qoi : DiscreteQoIMap 2 2 N_q := ⟨fun u _ ↦ !₂[u 0, 0]⟩
  refine ⟨twin, qoi, 0, 0, !₂[1, 0], fun h ↦ ?_⟩
  have h1 : (qoi.eval (twin.step !₂[1, 0] 0) 0) 1 = (twin.step (qoi.eval !₂[1, 0] 0) 0) 1 := by
    rw [h]
  simp [twin, qoi] at h1
  norm_num at h1

/-- Failure of a direct 1-step relationship between $V_n$ and $V_{n+1}$: two
initial states `u₀` and `u₀'` in `EuclideanSpace ℝ (Fin 2)` can share the exact same present QoI
`V₀` while producing distinct next-step QoIs `V₁`. -/
theorem exists_distinct_qoi_next_of_same_present (N_p N_q : ℕ) :
    ∃ (twin : DiscreteFullTwin 2 N_p) (qoi : DiscreteQoIMap 2 1 N_q)
      (p : EuclideanSpace ℝ (Fin N_p)) (q : EuclideanSpace ℝ (Fin N_q))
      (u₀ u₀' : EuclideanSpace ℝ (Fin 2)),
      inducedQoISequence twin qoi u₀ p q 0 = inducedQoISequence twin qoi u₀' p q 0 ∧
      inducedQoISequence twin qoi u₀ p q 1 ≠ inducedQoISequence twin qoi u₀' p q 1 := by
  refine ⟨⟨1, zero_lt_one,
      fun u _ ↦ !₂[3 / 10 * u 0 - 2 / 5 * u 1, 2 / 5 * u 0 + 3 / 10 * u 1]⟩,
    ⟨fun u _ ↦ !₂[u 0]⟩, 0, 0, !₂[1, 0], !₂[1, 1], ?_, ?_⟩
  · ext i
    simp
  · intro h
    have h0 :
        (inducedQoISequence
          ⟨1, zero_lt_one, fun u _ ↦ !₂[3 / 10 * u 0 - 2 / 5 * u 1, 2 / 5 * u 0 + 3 / 10 * u 1]⟩
          ⟨fun u _ ↦ !₂[u 0]⟩ !₂[1, 0] (0 : EuclideanSpace ℝ (Fin N_p))
          (0 : EuclideanSpace ℝ (Fin N_q)) 1) 0 =
        (inducedQoISequence
          ⟨1, zero_lt_one, fun u _ ↦ !₂[3 / 10 * u 0 - 2 / 5 * u 1, 2 / 5 * u 0 + 3 / 10 * u 1]⟩
          ⟨fun u _ ↦ !₂[u 0]⟩ !₂[1, 1] (0 : EuclideanSpace ℝ (Fin N_p))
          (0 : EuclideanSpace ℝ (Fin N_q)) 1) 0 := by
      rw [h]
    simp at h0
    norm_num at h0

/-- Non-existence of a memoryless 1-step QoI propagator $V_{n+1} = g(V_n)$ for the 2D rotational
full digital twin across all initial states. -/
theorem exists_twin_no_memoryless_qoi_propagator (N_p N_q : ℕ) :
    ∃ (twin : DiscreteFullTwin 2 N_p) (qoi : DiscreteQoIMap 2 1 N_q)
      (p : EuclideanSpace ℝ (Fin N_p)) (q : EuclideanSpace ℝ (Fin N_q)),
      ¬ ∃ g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1),
        ∀ (u₀ : EuclideanSpace ℝ (Fin 2)) (n : ℕ),
          inducedQoISequence twin qoi u₀ p q (n + 1) =
            g (inducedQoISequence twin qoi u₀ p q n) := by
  obtain ⟨twin, qoi, p, q, u₀, u₀', h0, h1⟩ := exists_distinct_qoi_next_of_same_present N_p N_q
  refine ⟨twin, qoi, p, q, fun ⟨g, hg⟩ ↦ h1 ?_⟩
  calc
    inducedQoISequence twin qoi u₀ p q 1
      = g (inducedQoISequence twin qoi u₀ p q 0) := hg u₀ 0
    _ = g (inducedQoISequence twin qoi u₀' p q 0) := by rw [h0]
    _ = inducedQoISequence twin qoi u₀' p q 1 := (hg u₀' 0).symm

/-! ### 3. Memory-Based Targeted Digital Twin and PDDP Synchronization -/

theorem MemoryForecaster.rollout_def {n_v n_M n_γ : ℕ} (fc : MemoryForecaster n_v n_M n_γ)
    (init : Fin (n_M + 1) → EuclideanSpace ℝ (Fin n_v))
    (γ : EuclideanSpace ℝ (Fin n_γ)) (m : ℕ) :
    fc.rollout init γ m =
      if h : m ≤ n_M then
        init ⟨m, Nat.lt_succ_of_le h⟩
      else
        fc.step (fun k : Fin (n_M + 1) ↦ fc.rollout init γ (m - 1 - k.val)) γ := by
  have hfix (k : ℕ) :
      fc.rollout init γ k =
        WellFounded.Nat.fix (fun x ↦ x)
          (fun a a_1 ↦
            (match (motive :=
                (x : ℕ) →
                  ((y : ℕ) →
                    InvImage (fun x1 x2 ↦ x1 < x2) (fun x ↦ x) y x →
                    EuclideanSpace ℝ (Fin n_v)) →
                  EuclideanSpace ℝ (Fin n_v))
                a with
              | 0 => fun _ ↦ init ⟨0, Nat.zero_lt_succ n_M⟩
              | r + 1 => fun x ↦
                if h : r < n_M then init ⟨r + 1, Nat.succ_lt_succ h⟩
                else
                  fc.step (fun j : Fin (n_M + 1) ↦ x (r - j.val) (Nat.sub_lt_succ r j.val)) γ)
              a_1)
          k := by
    with_unfolding_all rfl
  cases m with
  | zero =>
    rw [hfix 0, WellFounded.Nat.fix_eq, dite_eq_left (Nat.zero_le n_M)]
  | succ n =>
    rw [hfix (n + 1), WellFounded.Nat.fix_eq]
    dsimp only
    simp_rw [← hfix]
    by_cases h : n < n_M
    · have hle : n + 1 ≤ n_M := h
      rw [dite_eq_left h, dite_eq_left hle]
    · have hnle : ¬ (n + 1 ≤ n_M) := by omega
      rw [dite_eq_right h, dite_eq_right hnle]
      rfl

/-- Within the initial synchronization window `k ≤ n_M`, `fc.rollout` returns `init k`. -/
@[simp, grind =]
theorem MemoryForecaster.rollout_of_le {n_v n_M n_γ : ℕ} (fc : MemoryForecaster n_v n_M n_γ)
    (init : Fin (n_M + 1) → EuclideanSpace ℝ (Fin n_v))
    (γ : EuclideanSpace ℝ (Fin n_γ)) {k : ℕ} (hk : k ≤ n_M) :
    fc.rollout init γ k = init ⟨k, Nat.lt_succ_of_le hk⟩ := by
  rw [MemoryForecaster.rollout_def]
  split_ifs
  rfl

/-- For `n_M ≤ n`, `fc.rollout` advances by applying `fc.step` to the descending history window
`(V_n, V_{n-1}, ..., V_{n - n_M})`. -/
@[simp, grind =]
theorem MemoryForecaster.rollout_add_one {n_v n_M n_γ : ℕ} (fc : MemoryForecaster n_v n_M n_γ)
    (init : Fin (n_M + 1) → EuclideanSpace ℝ (Fin n_v))
    (γ : EuclideanSpace ℝ (Fin n_γ)) {n : ℕ} (hn : n_M ≤ n) :
    fc.rollout init γ (n + 1) =
      fc.step (fun k : Fin (n_M + 1) ↦ fc.rollout init γ (n - k.val)) γ := by
  rw [MemoryForecaster.rollout_def]
  split_ifs
  · omega
  · simp

theorem SynchronizedTDT.syncWindow_def {N_phys N_U N_p N_v N_q n_M n_γ N_ctrl : ℕ}
    (tdt : SynchronizedTDT N_phys N_U N_p N_v N_q n_M n_γ N_ctrl)
    (u₀ : EuclideanSpace ℝ (Fin N_U)) (p : EuclideanSpace ℝ (Fin N_p))
    (q : EuclideanSpace ℝ (Fin N_q)) (k : Fin (n_M + 1)) :
    tdt.syncWindow u₀ p q k = inducedQoISequence tdt.fullTwin tdt.qoiMap u₀ p q k.val := rfl

@[simp, grind =]
theorem SynchronizedTDT.syncWindow_apply {N_phys N_U N_p N_v N_q n_M n_γ N_ctrl : ℕ}
    (tdt : SynchronizedTDT N_phys N_U N_p N_v N_q n_M n_γ N_ctrl)
    (u₀ : EuclideanSpace ℝ (Fin N_U)) (p : EuclideanSpace ℝ (Fin N_p))
    (q : EuclideanSpace ℝ (Fin N_q)) (k : Fin (n_M + 1)) :
    tdt.syncWindow u₀ p q k = inducedQoISequence tdt.fullTwin tdt.qoiMap u₀ p q k.val := rfl

theorem SynchronizedTDT.closedLoopControl_def {N_phys N_U N_p N_v N_q n_M n_γ N_ctrl : ℕ}
    (tdt : SynchronizedTDT N_phys N_U N_p N_v N_q n_M n_γ N_ctrl)
    (yPhys : EuclideanSpace ℝ (Fin N_phys)) (uPrior : EuclideanSpace ℝ (Fin N_U))
    (p : EuclideanSpace ℝ (Fin N_p)) (q : EuclideanSpace ℝ (Fin N_q))
    (γ : EuclideanSpace ℝ (Fin n_γ)) (n : ℕ) :
    tdt.closedLoopControl yPhys uPrior p q γ n =
      tdt.d2p (tdt.forecaster.rollout (tdt.syncWindow (tdt.p2d yPhys uPrior) p q) γ n) := rfl

@[simp, grind =]
theorem SynchronizedTDT.closedLoopControl_apply {N_phys N_U N_p N_v N_q n_M n_γ N_ctrl : ℕ}
    (tdt : SynchronizedTDT N_phys N_U N_p N_v N_q n_M n_γ N_ctrl)
    (yPhys : EuclideanSpace ℝ (Fin N_phys)) (uPrior : EuclideanSpace ℝ (Fin N_U))
    (p : EuclideanSpace ℝ (Fin N_p)) (q : EuclideanSpace ℝ (Fin N_q))
    (γ : EuclideanSpace ℝ (Fin n_γ)) (n : ℕ) :
    tdt.closedLoopControl yPhys uPrior p q γ n =
      tdt.d2p (tdt.forecaster.rollout (tdt.syncWindow (tdt.p2d yPhys uPrior) p q) γ n) := rfl

theorem isSynchronizedWith_def {N_phys N_U N_p N_v N_q n_M n_γ N_ctrl : ℕ}
    (tdt : SynchronizedTDT N_phys N_U N_p N_v N_q n_M n_γ N_ctrl)
    (init : Fin (n_M + 1) → EuclideanSpace ℝ (Fin N_v))
    (u₀ : EuclideanSpace ℝ (Fin N_U)) (p : EuclideanSpace ℝ (Fin N_p))
    (q : EuclideanSpace ℝ (Fin N_q)) :
    IsSynchronizedWith tdt init u₀ p q ↔
      ∀ k : Fin (n_M + 1), init k = inducedQoISequence tdt.fullTwin tdt.qoiMap u₀ p q k.val := by
  have _ := tdt.fullTwin
  exact Iff.rfl

@[grind =]
theorem isSynchronizedWith_iff {N_phys N_U N_p N_v N_q n_M n_γ N_ctrl : ℕ}
    (tdt : SynchronizedTDT N_phys N_U N_p N_v N_q n_M n_γ N_ctrl)
    (init : Fin (n_M + 1) → EuclideanSpace ℝ (Fin N_v))
    (u₀ : EuclideanSpace ℝ (Fin N_U)) (p : EuclideanSpace ℝ (Fin N_p))
    (q : EuclideanSpace ℝ (Fin N_q)) :
    IsSynchronizedWith tdt init u₀ p q ↔
      ∀ k : Fin (n_M + 1), init k = inducedQoISequence tdt.fullTwin tdt.qoiMap u₀ p q k.val :=
  isSynchronizedWith_def tdt init u₀ p q

/-- The canonical synchronization window `tdt.syncWindow u₀ p q` satisfies `IsSynchronizedWith`. -/
theorem SynchronizedTDT.isSynchronizedWith_syncWindow
    {N_phys N_U N_p N_v N_q n_M n_γ N_ctrl : ℕ}
    (tdt : SynchronizedTDT N_phys N_U N_p N_v N_q n_M n_γ N_ctrl)
    (u₀ : EuclideanSpace ℝ (Fin N_U)) (p : EuclideanSpace ℝ (Fin N_p))
    (q : EuclideanSpace ℝ (Fin N_q)) :
    IsSynchronizedWith tdt (tdt.syncWindow u₀ p q) u₀ p q := by
  rw [isSynchronizedWith_iff tdt]
  intro k
  exact tdt.syncWindow_apply u₀ p q k

/-- Strong-induction exact rollout theorem for `SynchronizedTDT`: if `init` is synchronized with
`(u₀, p, q)` and `tdt.forecaster.step`
reproduces the induced QoI transition for all `n ≥ n_M`, then `tdt.forecaster.rollout init γ n`
matches `inducedQoISequence tdt.fullTwin tdt.qoiMap u₀ p q n` for all `n : ℕ`. -/
theorem synchronized_rollout_eq_inducedQoI {N_phys N_U N_p N_v N_q n_M n_γ N_ctrl : ℕ}
    (tdt : SynchronizedTDT N_phys N_U N_p N_v N_q n_M n_γ N_ctrl)
    (init : Fin (n_M + 1) → EuclideanSpace ℝ (Fin N_v))
    (γ : EuclideanSpace ℝ (Fin n_γ))
    (u₀ : EuclideanSpace ℝ (Fin N_U)) (p : EuclideanSpace ℝ (Fin N_p))
    (q : EuclideanSpace ℝ (Fin N_q))
    (hsync : IsSynchronizedWith tdt init u₀ p q)
    (hstep : ∀ n : ℕ, n_M ≤ n →
      tdt.forecaster.step
        (fun k : Fin (n_M + 1) ↦
          inducedQoISequence tdt.fullTwin tdt.qoiMap u₀ p q (n - k.val)) γ =
      inducedQoISequence tdt.fullTwin tdt.qoiMap u₀ p q (n + 1))
    (n : ℕ) :
    tdt.forecaster.rollout init γ n = inducedQoISequence tdt.fullTwin tdt.qoiMap u₀ p q n := by
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm : m ≤ n_M
    · rw [MemoryForecaster.rollout_of_le _ _ _ hm]
      exact (isSynchronizedWith_iff tdt init u₀ p q).mp hsync ⟨m, Nat.lt_succ_of_le hm⟩
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      have hk : n_M ≤ k := by omega
      rw [MemoryForecaster.rollout_add_one _ _ _ hk]
      have hwin :
          (fun j : Fin (n_M + 1) ↦ tdt.forecaster.rollout init γ (k - j.val)) =
          (fun j : Fin (n_M + 1) ↦
            inducedQoISequence tdt.fullTwin tdt.qoiMap u₀ p q (k - j.val)) := by
        funext j
        exact ih (k - j.val) (by omega)
      rw [hwin]
      exact hstep k hk

/-- Closed-loop PDDP equivalence: when `tdt` is synchronized from the P2D-updated digital state
`tdt.p2d yPhys uPrior` and `tdt.forecaster.step` matches the induced QoI transition,
`tdt.closedLoopControl` equals `tdt.d2p` applied to the full digital twin's QoI sequence. -/
theorem synchronized_closedLoopControl_eq {N_phys N_U N_p N_v N_q n_M n_γ N_ctrl : ℕ}
    (tdt : SynchronizedTDT N_phys N_U N_p N_v N_q n_M n_γ N_ctrl)
    (yPhys : EuclideanSpace ℝ (Fin N_phys)) (uPrior : EuclideanSpace ℝ (Fin N_U))
    (p : EuclideanSpace ℝ (Fin N_p)) (q : EuclideanSpace ℝ (Fin N_q))
    (γ : EuclideanSpace ℝ (Fin n_γ))
    (hstep : ∀ n : ℕ, n_M ≤ n →
      tdt.forecaster.step
        (fun k : Fin (n_M + 1) ↦
          inducedQoISequence tdt.fullTwin tdt.qoiMap (tdt.p2d yPhys uPrior) p q (n - k.val))
        γ =
      inducedQoISequence tdt.fullTwin tdt.qoiMap (tdt.p2d yPhys uPrior) p q (n + 1))
    (n : ℕ) :
    tdt.closedLoopControl yPhys uPrior p q γ n =
      tdt.d2p (inducedQoISequence tdt.fullTwin tdt.qoiMap (tdt.p2d yPhys uPrior) p q n) := by
  rw [SynchronizedTDT.closedLoopControl_apply]
  congr 1
  exact synchronized_rollout_eq_inducedQoI tdt
    (tdt.syncWindow (tdt.p2d yPhys uPrior) p q) γ (tdt.p2d yPhys uPrior) p q
    (tdt.isSynchronizedWith_syncWindow (tdt.p2d yPhys uPrior) p q) hstep n

/-! ### 4. Autonomous Flow Map Learning and Zero-Memory Reduction -/

theorem AutonomousFlowMap.orbit_def {d : ℕ} (fm : AutonomousFlowMap d)
    (x₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    fm.orbit x₀ n = fm.step^[n] x₀ := rfl

@[simp, grind =]
theorem AutonomousFlowMap.orbit_apply {d : ℕ} (fm : AutonomousFlowMap d)
    (x₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    fm.orbit x₀ n = fm.step^[n] x₀ := rfl

/-- At step `0`, `fm.orbit` starts at `x₀`. -/
theorem AutonomousFlowMap.orbit_zero {d : ℕ} (fm : AutonomousFlowMap d)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    fm.orbit x₀ 0 = x₀ := by
  simp

/-- One-step recurrence $x_{n+1} = N(x_n)$ for `AutonomousFlowMap.orbit`. -/
theorem AutonomousFlowMap.orbit_succ {d : ℕ} (fm : AutonomousFlowMap d)
    (x₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    fm.orbit x₀ (n + 1) = fm.step (fm.orbit x₀ n) := by
  simp [Function.iterate_succ_apply']

/-- Semigroup iteration property of a continuous autonomous flow `Φ`: evaluating `Φ` at
`timeGrid dt k = k * dt` equals `k`-fold iteration of the one-step flow map `Φ dt`
($\Phi_{k \Delta t}(x) = \Phi_{\Delta t}^{[k]}(x)$). -/
theorem flowMap_iterate_eq {d : ℕ} (Φ : Flow ℝ (EuclideanSpace ℝ (Fin d))) (dt : ℝ) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Φ (timeGrid dt k) x = (Φ dt)^[k] x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [timeGrid_succ, add_comm, Φ.map_add, ih, Function.iterate_succ_apply']

/-- Stroboscopic flow-sampling bridge between continuous and discrete full digital twins: if
`twin.step · p` equals the time-`twin.dt` flow map
`Φ twin.dt`, then the `n`-th discrete state `twin.orbit u₀ p n` coincides with
`Φ (twin.sampleTime n) u₀`. -/
theorem discreteFullTwin_orbit_eq_flow {N_U N_p : ℕ}
    (Φ : Flow ℝ (EuclideanSpace ℝ (Fin N_U)))
    (twin : DiscreteFullTwin N_U N_p) (p : EuclideanSpace ℝ (Fin N_p))
    (hstep : ∀ u : EuclideanSpace ℝ (Fin N_U), twin.step u p = Φ twin.dt u)
    (u₀ : EuclideanSpace ℝ (Fin N_U)) (n : ℕ) :
    twin.orbit u₀ p n = Φ (twin.sampleTime n) u₀ := by
  have hfun : (fun u ↦ twin.step u p) = Φ twin.dt := funext hstep
  rw [DiscreteFullTwin.orbit_def, DiscreteFullTwin.sampleTime_apply, hfun, flowMap_iterate_eq]

theorem trajectoryPairs_def {d n_samples : ℕ}
    (trajs : Fin n_samples → ℝ → EuclideanSpace ℝ (Fin d)) (dt : ℝ) (j : Fin n_samples) :
    trajectoryPairs trajs dt j = (trajs j 0, trajs j dt) := rfl

@[simp, grind =]
theorem trajectoryPairs_apply {d n_samples : ℕ}
    (trajs : Fin n_samples → ℝ → EuclideanSpace ℝ (Fin d)) (dt : ℝ) (j : Fin n_samples) :
    trajectoryPairs trajs dt j = (trajs j 0, trajs j dt) := rfl

theorem autonomousFMLLoss_def {d n_samples : ℕ} (fm : AutonomousFlowMap d)
    (pairs : Fin n_samples → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    autonomousFMLLoss fm pairs =
      ∑ j : Fin n_samples, ‖(pairs j).2 - fm.step (pairs j).1‖ ^ 2 := rfl

@[simp, grind =]
theorem autonomousFMLLoss_apply {d n_samples : ℕ} (fm : AutonomousFlowMap d)
    (pairs : Fin n_samples → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    autonomousFMLLoss fm pairs =
      ∑ j : Fin n_samples, ‖(pairs j).2 - fm.step (pairs j).1‖ ^ 2 := rfl

/-- Non-negativity of `autonomousFMLLoss`. -/
theorem autonomousFMLLoss_nonneg {d n_samples : ℕ} (fm : AutonomousFlowMap d)
    (pairs : Fin n_samples → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    0 ≤ autonomousFMLLoss fm pairs := by
  rw [autonomousFMLLoss_apply]
  exact Finset.sum_nonneg fun j _ ↦ sq_nonneg _

/-- `autonomousFMLLoss` vanishes if and only if `fm.step` interpolates every snapshot pair
`(x^{(j)}(0), x^{(j)}(dt))`. -/
theorem autonomousFMLLoss_eq_zero_iff {d n_samples : ℕ} (fm : AutonomousFlowMap d)
    (pairs : Fin n_samples → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    autonomousFMLLoss fm pairs = 0 ↔
      ∀ j : Fin n_samples, fm.step (pairs j).1 = (pairs j).2 := by
  rw [autonomousFMLLoss_apply, Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)]
  refine ⟨fun h j ↦ ?_, fun h j _ ↦ ?_⟩
  · have hj : ‖(pairs j).2 - fm.step (pairs j).1‖ = 0 :=
      sq_eq_zero_iff.mp (h j (Finset.mem_univ j))
    exact (sub_eq_zero.mp (norm_eq_zero.mp hj)).symm
  · rw [h j, sub_self, norm_zero, sq, mul_zero]

/-- Exact zero loss when `fm.step` equals the time-`dt` map `Φ dt` of a continuous flow `Φ` on
trajectory pairs generated by `Φ`. -/
theorem autonomousFMLLoss_flow_eq_zero {d n_samples : ℕ}
    (Φ : Flow ℝ (EuclideanSpace ℝ (Fin d))) (dt : ℝ)
    (x₀ : Fin n_samples → EuclideanSpace ℝ (Fin d)) :
    autonomousFMLLoss ⟨Φ dt⟩ (trajectoryPairs (fun j t ↦ Φ t (x₀ j)) dt) = 0 := by
  rw [autonomousFMLLoss_eq_zero_iff]
  intro j
  simp

/-- Reduction of the memory-based FML formulation (`Eq. (8)`, `main.tex:307`) with memory
`n_M = 0` to the autonomous FML formulation (`Eq. (7)`, `main.tex:294`): for any zero-memory
forecaster `fc : MemoryForecaster d 0 n_γ`, its rollout from `init` equals the orbit of the
induced `AutonomousFlowMap d` starting at `init 0`. -/
theorem memoryForecaster_zero_eq_autonomous {d n_γ : ℕ} (fc : MemoryForecaster d 0 n_γ)
    (init : Fin 1 → EuclideanSpace ℝ (Fin d)) (γ : EuclideanSpace ℝ (Fin n_γ)) (n : ℕ) :
    fc.rollout init γ n =
      AutonomousFlowMap.orbit ⟨fun x ↦ fc.step (fun _ ↦ x) γ⟩ (init 0) n := by
  induction n with
  | zero =>
    rw [MemoryForecaster.rollout_of_le _ _ _ le_rfl, AutonomousFlowMap.orbit_zero]
    rfl
  | succ n ih =>
    rw [MemoryForecaster.rollout_add_one _ _ _ (Nat.zero_le n), AutonomousFlowMap.orbit_succ]
    have hwin :
        (fun k : Fin 1 ↦ fc.rollout init γ (n - k.val)) =
        (fun _ ↦ fc.rollout init γ n) := by
      funext k
      rw [Fin.eq_zero k]
      rfl
    rw [hwin, ih]

/-! ### 5. Non-Degenerate 2D Damped Rotational Oscillator Witness -/

/-- Concrete non-degenerate `n = 2` damped rotational linear oscillator continuous full twin
(`N_U = 2, N_p = 2`) with state `(u₀, u₁)` and parameters `α = (λ, ω)`. -/
@[expose] def oscillatorContinuousTwin :
    ContinuousFullTwin (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) where
  rhs u α := !₂[-α 0 * u 0 - α 1 * u 1, α 1 * u 0 - α 0 * u 1]

theorem oscillatorContinuousTwin_def :
    oscillatorContinuousTwin =
      ⟨fun u α ↦ !₂[-α 0 * u 0 - α 1 * u 1, α 1 * u 0 - α 0 * u 1]⟩ := rfl

@[simp, grind =]
theorem oscillatorContinuousTwin_rhs (u α : EuclideanSpace ℝ (Fin 2)) :
    oscillatorContinuousTwin.rhs u α =
      !₂[-α 0 * u 0 - α 1 * u 1, α 1 * u 0 - α 0 * u 1] := rfl

/-- Concrete continuous scalar QoI map (`N_U = 2, N_v = 1`) observing the first oscillator
coordinate `u 0`. -/
@[expose] def oscillatorContinuousQoI :
    ContinuousQoIMap (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1))
      (EuclideanSpace ℝ (Fin 1)) where
  eval u _ := !₂[u 0]

theorem oscillatorContinuousQoI_def :
    oscillatorContinuousQoI = ⟨fun u _ ↦ !₂[u 0]⟩ := rfl

@[simp, grind =]
theorem oscillatorContinuousQoI_eval (u : EuclideanSpace ℝ (Fin 2))
    (β : EuclideanSpace ℝ (Fin 1)) :
    oscillatorContinuousQoI.eval u β = !₂[u 0] := rfl

/-- Exact global flow $\Phi(t, x)$ of the 2D damped rotational linear oscillator with damping rate
`lam` and angular frequency `omega`. -/
@[expose] noncomputable def oscillatorFlow (lam omega : ℝ) : Flow ℝ (EuclideanSpace ℝ (Fin 2)) where
  toFun t x :=
    !₂[Real.exp (-lam * t) * (x 0 * Real.cos (omega * t) - x 1 * Real.sin (omega * t)),
       Real.exp (-lam * t) * (x 0 * Real.sin (omega * t) + x 1 * Real.cos (omega * t))]
  cont' := by fun_prop
  map_add' t₁ t₂ x := by
    have hexp : -lam * (t₁ + t₂) = -lam * t₁ + -lam * t₂ := mul_add (-lam) t₁ t₂
    have harg : omega * (t₁ + t₂) = omega * t₁ + omega * t₂ := mul_add omega t₁ t₂
    ext i
    fin_cases i <;> simp [hexp, harg, Real.exp_add, Real.cos_add, Real.sin_add] <;> ring
  map_zero' x := by
    ext i
    fin_cases i <;> simp

theorem oscillatorFlow_def (lam omega t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    oscillatorFlow lam omega t x =
      !₂[Real.exp (-lam * t) * (x 0 * Real.cos (omega * t) - x 1 * Real.sin (omega * t)),
         Real.exp (-lam * t) * (x 0 * Real.sin (omega * t) + x 1 * Real.cos (omega * t))] := rfl

@[simp, grind =]
theorem oscillatorFlow_apply (lam omega t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    oscillatorFlow lam omega t x =
      !₂[Real.exp (-lam * t) * (x 0 * Real.cos (omega * t) - x 1 * Real.sin (omega * t)),
         Real.exp (-lam * t) * (x 0 * Real.sin (omega * t) + x 1 * Real.cos (omega * t))] := rfl

/-- Every orbit `t ↦ oscillatorFlow lam omega t x₀` is a global classical trajectory of
`oscillatorContinuousTwin` at parameter `!₂[lam, omega]`. -/
theorem isContinuousTrajectory_oscillatorFlow (lam omega : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    IsContinuousTrajectory oscillatorContinuousTwin !₂[lam, omega]
      (fun t ↦ oscillatorFlow lam omega t x₀) := by
  rw [isContinuousTrajectory_iff]
  intro t
  have hexp : HasDerivAt (fun s ↦ Real.exp (-lam * s)) (Real.exp (-lam * t) * -lam) t := by
    convert (Real.hasDerivAt_exp (-lam * t)).comp_of_eq t
      ((hasDerivAt_id t).const_mul (-lam)) (by simp) using 1 <;> first | rfl | simp
  have hcos : HasDerivAt (fun s ↦ Real.cos (omega * s)) (-Real.sin (omega * t) * omega) t := by
    convert (Real.hasDerivAt_cos (omega * t)).comp_of_eq t
      ((hasDerivAt_id t).const_mul omega) (by simp) using 1 <;> first | rfl | simp
  have hsin : HasDerivAt (fun s ↦ Real.sin (omega * s)) (Real.cos (omega * t) * omega) t := by
    convert (Real.hasDerivAt_sin (omega * t)).comp_of_eq t
      ((hasDerivAt_id t).const_mul omega) (by simp) using 1 <;> first | rfl | simp
  let g₀ : ℝ → ℝ := fun s ↦
    Real.exp (-lam * s) * (x₀ 0 * Real.cos (omega * s) - x₀ 1 * Real.sin (omega * s))
  let g₁ : ℝ → ℝ := fun s ↦
    Real.exp (-lam * s) * (x₀ 0 * Real.sin (omega * s) + x₀ 1 * Real.cos (omega * s))
  have hg₀ : HasDerivAt g₀ (-lam * g₀ t - omega * g₁ t) t := by
    convert hexp.mul ((hcos.const_mul (x₀ 0)).sub (hsin.const_mul (x₀ 1))) using 1
    dsimp only [g₀, g₁]
    simp only [Pi.sub_apply]
    ring
  have hg₁ : HasDerivAt g₁ (omega * g₀ t - lam * g₁ t) t := by
    convert hexp.mul ((hsin.const_mul (x₀ 0)).add (hcos.const_mul (x₀ 1))) using 1
    dsimp only [g₀, g₁]
    simp only [Pi.add_apply]
    ring
  have hvec :
      HasDerivAt (fun s ↦ g₀ s • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) +
          g₁ s • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)))
        ((-lam * g₀ t - omega * g₁ t) • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) +
          (omega * g₀ t - lam * g₁ t) • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))) t :=
    (hg₀.smul_const (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))).add
      (hg₁.smul_const (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)))
  convert hvec using 1
  · funext s
    ext i
    fin_cases i <;> simp [g₀, g₁]
  · ext i
    fin_cases i <;> simp [g₀, g₁]

/-- Concrete non-degenerate `n = 2` damped rotational linear oscillator discrete full twin
(`N_U = 2, N_p = 2`) with time step `1 / 10`. -/
@[expose] noncomputable def oscillatorDiscreteTwin : DiscreteFullTwin 2 2 where
  dt := 1 / 10
  dt_pos := by norm_num
  step u p := !₂[p 0 * u 0 - p 1 * u 1, p 1 * u 0 + p 0 * u 1]

theorem oscillatorDiscreteTwin_def :
    oscillatorDiscreteTwin =
      ⟨1 / 10, by norm_num, fun u p ↦ !₂[p 0 * u 0 - p 1 * u 1, p 1 * u 0 + p 0 * u 1]⟩ := rfl

@[simp, grind =]
theorem oscillatorDiscreteTwin_dt : oscillatorDiscreteTwin.dt = 1 / 10 := rfl

@[simp, grind =]
theorem oscillatorDiscreteTwin_step (u p : EuclideanSpace ℝ (Fin 2)) :
    oscillatorDiscreteTwin.step u p =
      !₂[p 0 * u 0 - p 1 * u 1, p 1 * u 0 + p 0 * u 1] := rfl

/-- Concrete discrete scalar QoI map (`N_U = 2, N_v = 1`) extracting the first coordinate
`u 0` of the 2D oscillator state. -/
@[expose] def oscillatorDiscreteQoI : DiscreteQoIMap 2 1 1 where
  eval u _ := !₂[u 0]

theorem oscillatorDiscreteQoI_def :
    oscillatorDiscreteQoI = ⟨fun u _ ↦ !₂[u 0]⟩ := rfl

@[simp, grind =]
theorem oscillatorDiscreteQoI_eval (u : EuclideanSpace ℝ (Fin 2))
    (q : EuclideanSpace ℝ (Fin 1)) :
    oscillatorDiscreteQoI.eval u q = !₂[u 0] := rfl

/-- Stroboscopic sampling bridge: the continuous flow `oscillatorFlow lam omega` at discrete
sample times `oscillatorDiscreteTwin.sampleTime n` equals the discrete orbit of
`oscillatorDiscreteTwin` with parameter `p = !₂[e^{-λ Δt} cos(ω Δt), e^{-λ Δt} sin(ω Δt)]`. -/
theorem oscillatorFlow_sampleTime_eq_orbit (lam omega : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (n : ℕ) :
    oscillatorFlow lam omega (oscillatorDiscreteTwin.sampleTime n) x₀ =
      oscillatorDiscreteTwin.orbit x₀
        !₂[Real.exp (-lam * (1 / 10)) * Real.cos (omega * (1 / 10)),
           Real.exp (-lam * (1 / 10)) * Real.sin (omega * (1 / 10))] n := by
  rw [DiscreteFullTwin.sampleTime_apply, DiscreteFullTwin.orbit_def, flowMap_iterate_eq]
  simp only [oscillatorDiscreteTwin_dt]
  congr 1
  funext x
  ext i
  fin_cases i <;> simp <;> ring

/-- Concrete memory-`1` targeted digital twin forecaster (`n_v = 1, n_M = 1, n_γ = 2`)
implementing the exact Mori-Zwanzig closure
$V_{n+1} = 2 \gamma_0 V_n - (\gamma_0^2 + \gamma_1^2) V_{n-1}$. -/
@[expose] def oscillatorForecaster : MemoryForecaster 1 1 2 where
  step hist γ := !₂[2 * γ 0 * (hist 0) 0 - (γ 0 ^ 2 + γ 1 ^ 2) * (hist 1) 0]

theorem oscillatorForecaster_def :
    oscillatorForecaster =
      ⟨fun hist γ ↦ !₂[2 * γ 0 * (hist 0) 0 - (γ 0 ^ 2 + γ 1 ^ 2) * (hist 1) 0]⟩ := rfl

@[simp, grind =]
theorem oscillatorForecaster_step
    (hist : Fin 2 → EuclideanSpace ℝ (Fin 1)) (γ : EuclideanSpace ℝ (Fin 2)) :
    oscillatorForecaster.step hist γ =
      !₂[2 * γ 0 * (hist 0) 0 - (γ 0 ^ 2 + γ 1 ^ 2) * (hist 1) 0] := rfl

/-- Concrete synchronized targeted digital twin (`N_U = 2, N_p = 2, N_v = 1, n_M = 1`) for the
2D damped rotational oscillator, bundling `P2D` state synchronization, `D2P` proportional feedback
control, and `D2D` offline memory-`1` forecaster construction. -/
@[expose] noncomputable def oscillatorTDT : SynchronizedTDT 1 2 2 1 1 1 2 1 where
  fullTwin := oscillatorDiscreteTwin
  qoiMap := oscillatorDiscreteQoI
  p2d y u := !₂[y 0, u 1]
  d2p v := !₂[-v 0]
  d2d _ _ := oscillatorForecaster
  forecaster := oscillatorForecaster

theorem oscillatorTDT_def :
    oscillatorTDT =
      ⟨oscillatorDiscreteTwin, oscillatorDiscreteQoI,
       fun y u ↦ !₂[y 0, u 1], fun v ↦ !₂[-v 0],
       fun _ _ ↦ oscillatorForecaster, oscillatorForecaster⟩ := rfl

@[simp, grind =]
theorem oscillatorTDT_fullTwin : oscillatorTDT.fullTwin = oscillatorDiscreteTwin := rfl

@[simp, grind =]
theorem oscillatorTDT_qoiMap : oscillatorTDT.qoiMap = oscillatorDiscreteQoI := rfl

@[simp, grind =]
theorem oscillatorTDT_forecaster : oscillatorTDT.forecaster = oscillatorForecaster := rfl

/-- Concrete non-degenerate parameter `p = !₂[3 / 10, 2 / 5]` for the damped rotational oscillator
(`p 1 = 2 / 5 ≠ 0` rotational part and `‖p‖ ^ 2 = 1 / 4 < 1` strict contraction). -/
@[expose] noncomputable def oscillatorWitnessParam : EuclideanSpace ℝ (Fin 2) := !₂[3 / 10, 2 / 5]

theorem oscillatorWitnessParam_def :
    oscillatorWitnessParam = !₂[3 / 10, 2 / 5] := rfl

@[simp, grind =]
theorem oscillatorWitnessParam_apply :
    oscillatorWitnessParam = !₂[3 / 10, 2 / 5] := rfl

/-- Concrete autonomous FML operator (`d = 2`) for the damped rotational oscillator at
`oscillatorWitnessParam`. -/
@[expose] noncomputable def oscillatorAutonomousFlowMap : AutonomousFlowMap 2 where
  step u := oscillatorDiscreteTwin.step u oscillatorWitnessParam

theorem oscillatorAutonomousFlowMap_def :
    oscillatorAutonomousFlowMap =
      ⟨fun u ↦ oscillatorDiscreteTwin.step u oscillatorWitnessParam⟩ := rfl

@[simp, grind =]
theorem oscillatorAutonomousFlowMap_step (u : EuclideanSpace ℝ (Fin 2)) :
    oscillatorAutonomousFlowMap.step u =
      oscillatorDiscreteTwin.step u oscillatorWitnessParam := rfl

/-- Exact Mori-Zwanzig memory-`1` recurrence satisfied by the induced scalar QoI sequence of
`oscillatorDiscreteTwin` for all initial states `u₀` and all parameters `p`. -/
theorem oscillator_inducedQoISequence_recurrence
    (u₀ p : EuclideanSpace ℝ (Fin 2)) (q : EuclideanSpace ℝ (Fin 1)) (n : ℕ) :
    (inducedQoISequence oscillatorDiscreteTwin oscillatorDiscreteQoI u₀ p q (n + 2)) 0 =
      2 * p 0 *
        (inducedQoISequence oscillatorDiscreteTwin oscillatorDiscreteQoI u₀ p q (n + 1)) 0 -
      (p 0 ^ 2 + p 1 ^ 2) *
        (inducedQoISequence oscillatorDiscreteTwin oscillatorDiscreteQoI u₀ p q n) 0 := by
  simp only [inducedQoISequence_apply, DiscreteFullTwin.orbit_succ,
    oscillatorDiscreteQoI_eval, oscillatorDiscreteTwin_step, PiLp.toLp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Exact rollout identity for `oscillatorTDT`: synchronized with the first two QoI values of
`oscillatorDiscreteTwin`, `oscillatorTDT.forecaster` reproduces `inducedQoISequence` at every
step `n : ℕ`. -/
theorem oscillatorTDT_rollout_eq_inducedQoI
    (u₀ p : EuclideanSpace ℝ (Fin 2)) (q : EuclideanSpace ℝ (Fin 1)) (n : ℕ) :
    oscillatorTDT.forecaster.rollout (oscillatorTDT.syncWindow u₀ p q) p n =
      inducedQoISequence oscillatorDiscreteTwin oscillatorDiscreteQoI u₀ p q n := by
  refine synchronized_rollout_eq_inducedQoI oscillatorTDT
    (oscillatorTDT.syncWindow u₀ p q) p u₀ p q
    (oscillatorTDT.isSynchronizedWith_syncWindow u₀ p q) ?_ n
  intro k hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  ext i
  fin_cases i
  simp only [oscillatorTDT_forecaster, oscillatorForecaster_step, oscillatorTDT_fullTwin,
    oscillatorTDT_qoiMap, Fin.zero_eta, Fin.isValue, Fin.val_zero, Nat.sub_zero, Fin.val_one,
    Nat.add_one_sub_one, PiLp.toLp_apply, Matrix.cons_val_zero]
  exact (oscillator_inducedQoISequence_recurrence u₀ p q m).symm

/-- Joint non-vacuity witness on the `n = 2` damped rotational oscillator (`N_U = 2, N_p = 2,
N_v = 1`): establishes continuous-time trajectory well-posedness, strict time-step positivity,
non-degenerate rotation and contraction (`p 1 ≠ 0` and `‖p‖ ^ 2 < 1`), 1-step Markov failure
(`V₀ = V₀'` with `V₁ ≠ V₁'`), zero autonomous FML loss, and exact global rollout of
`oscillatorTDT`. -/
theorem oscillatorWitness_nondegenerate :
    IsContinuousTrajectory oscillatorContinuousTwin !₂[1, 1]
      (fun t ↦ oscillatorFlow 1 1 t !₂[1, 0]) ∧
    0 < oscillatorDiscreteTwin.dt ∧
    oscillatorWitnessParam 1 ≠ 0 ∧
    ‖oscillatorWitnessParam‖ ^ 2 < 1 ∧
    (inducedQoISequence oscillatorDiscreteTwin oscillatorDiscreteQoI
      !₂[1, 0] oscillatorWitnessParam 0 0 =
     inducedQoISequence oscillatorDiscreteTwin oscillatorDiscreteQoI
      !₂[1, 1] oscillatorWitnessParam 0 0 ∧
     inducedQoISequence oscillatorDiscreteTwin oscillatorDiscreteQoI
      !₂[1, 0] oscillatorWitnessParam 0 1 ≠
     inducedQoISequence oscillatorDiscreteTwin oscillatorDiscreteQoI
      !₂[1, 1] oscillatorWitnessParam 0 1) ∧
    autonomousFMLLoss oscillatorAutonomousFlowMap
      (fun j : Fin 2 ↦
        if j = 0 then (!₂[1, 0], oscillatorDiscreteTwin.step !₂[1, 0] oscillatorWitnessParam)
        else (!₂[0, 1], oscillatorDiscreteTwin.step !₂[0, 1] oscillatorWitnessParam)) = 0 ∧
    (∀ n : ℕ,
      oscillatorTDT.forecaster.rollout
        (oscillatorTDT.syncWindow !₂[1, 0] oscillatorWitnessParam 0) oscillatorWitnessParam n =
      inducedQoISequence oscillatorDiscreteTwin oscillatorDiscreteQoI
        !₂[1, 0] oscillatorWitnessParam 0 n) := by
  refine ⟨isContinuousTrajectory_oscillatorFlow 1 1 !₂[1, 0],
    oscillatorDiscreteTwin.dt_pos, ?_, ?_, ⟨?_, ?_⟩, ?_,
    oscillatorTDT_rollout_eq_inducedQoI !₂[1, 0] oscillatorWitnessParam 0⟩
  · simp
  · rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]
    norm_num
  · rfl
  · intro h
    have h0 :
        (inducedQoISequence oscillatorDiscreteTwin oscillatorDiscreteQoI
          !₂[1, 0] oscillatorWitnessParam 0 1) 0 =
        (inducedQoISequence oscillatorDiscreteTwin oscillatorDiscreteQoI
          !₂[1, 1] oscillatorWitnessParam 0 1) 0 := by
      rw [h]
    simp at h0
    norm_num at h0
  · rw [autonomousFMLLoss_eq_zero_iff]
    intro j
    fin_cases j <;> simp

attribute [nolint defsWithUnderscore]
  oscillatorContinuousTwin oscillatorContinuousQoI oscillatorFlow
  oscillatorDiscreteTwin oscillatorDiscreteQoI oscillatorForecaster
  oscillatorTDT oscillatorWitnessParam oscillatorAutonomousFlowMap

end Papers.arxiv_2510_07549

end
