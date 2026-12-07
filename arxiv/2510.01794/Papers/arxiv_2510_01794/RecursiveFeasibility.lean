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

public import Papers.arxiv_2510_01794.PontryaginPolyhedra
public import Papers.arxiv_2510_01794.DRMPCFormulation

/-!
# Recursive Feasibility and Robust Positive Invariance of the DRMPC Feasible Set

This module formalizes Section 4.3, Theorem 14 and the robust
positive invariance (RPI) of the DRMPC feasible set $\mathcal{X}_N$ in Georg Schildbach,
*Robust MPC for Large-scale Linear Systems* (`arXiv:2510.01794v2`):

1. **Shifted and deadbeat-compensated candidate sequence (`shiftedDRMPCInput`)**:
   given a feasible nominal input sequence $u_{0|0}, \dots, u_{N-1|0}$ at $x_0$ and realized
   disturbance $d_0 \in \mathbb{D}$, constructs the step-$1$ candidate nominal sequence
   $\tilde{u}_{j|1} = u_{j+1|0} + K_j d_0$ ($j < M$) and $\tilde{u}_{j|1} = u_{j+1|0}$ ($j \ge M$,
   padded with $u_{N|0} = 0$), together with its exact nominal state trajectory identity
   $\tilde{x}_{j|1} = x_{j+1|0} + \Phi_{j-1} d_0$ ($1 \le j < M$) and $\tilde{x}_{j|1} = x_{j+1|0}$
   ($M \le j \le N$, with $\tilde{x}_{N|1} = 0$).
2. **One-step recursive feasibility (`IsDRMPCFeasible.step`)**:
   shows that for any $1 \le M \le N$, deadbeat gain sequence $K$, $0 \in \mathbb{D}$, and
   $0 \in \mathbb{U}_M$, feasibility at $x_0$ implies $x_1 = A x_0 + B u_{0|0} + d_0 \in \mathbb{X}$
   and feasibility of `shiftedDRMPCInput K u d₀` at $x_1$.
3. **Closed-loop recursive feasibility (`drmpc_recursive_feasibility`) and RPI invariance
   (`isFeedbackRPISet_drmpcFeasibleSet`)**:
   proves Theorem 14 for all $k \in \mathbb{N}$ under any admissible disturbance sequence
   $d : \mathbb{N} \to \mathbb{D}$ and establishes that $\mathcal{X}_N$ is a feedback RPI set on
   which the DRMPC control law $\kappa_N : \mathcal{X}_N \to \mathbb{U}$ is well-defined.
4. **Sharpness counterexample without $0 \in \mathbb{U}_M$**:
   exhibits a 1D controllable system satisfying all standing assumptions ($N = 2 > M = 1$,
   polytopic $\mathbb{X}, \mathbb{U}, \mathbb{D}$ with $0$ in their interiors,
   $0 \in \mathrm{int}(\mathbb{X}_1)$, $\mathbb{U}_1 \ne \emptyset$, and continuous quadratically
   bounded stage cost $\ell$), yet $0 \notin \mathbb{U}_1$, where $x_0 = -2 \in \mathcal{X}_2$
   loses feasibility at $k = 1$ under every DRMPC feedback law $\kappa$.
5. **Candidate cost decomposition (`drmpcObjective_shiftedDRMPCInput_add`)**:
   exact finite-horizon cost identity relating `drmpcObjective ℓ A B x₁ (shiftedDRMPCInput K u d₀)`
   and `drmpcObjective ℓ A B x₀ u` for the Lyapunov analysis in `InputToStateStability.lean`.

## Main declarations

- `Papers.arxiv_2510_01794.shiftedDRMPCInput`,
  `Papers.arxiv_2510_01794.controlTrajectory_shiftedDRMPCInput_eq`.
- `Papers.arxiv_2510_01794.IsDRMPCFeasible.step`,
  `Papers.arxiv_2510_01794.dtStep_mem_drmpcFeasibleSet`.
- `Papers.arxiv_2510_01794.closedLoopState`,
  `Papers.arxiv_2510_01794.closedLoopState_eq_dtTrajectory`,
  `Papers.arxiv_2510_01794.isFeedbackRPISet_drmpcFeasibleSet`,
  `Papers.arxiv_2510_01794.isRobustPositiveInvariantSet_drmpcFeasibleSet`,
  `Papers.arxiv_2510_01794.drmpc_recursive_feasibility`.
- `Papers.arxiv_2510_01794.exists_not_recursive_feasible_of_zero_not_mem_tightenedInputSet`,
  `Papers.arxiv_2510_01794.exists_not_isFeedbackRPISet_of_zero_not_mem_tightenedInputSet`.
- `Papers.arxiv_2510_01794.drmpcObjective_shiftedDRMPCInput_add`.

## Source correspondence

In `RMPCforLSLinear_vs.tex` (`arXiv:2510.01794v2`):
- Section 4.3, Theorem 14 (`RMPCforLSLinear_vs.tex:524`):
  `shiftedDRMPCInput`, `controlTrajectory_shiftedDRMPCInput_eq`, `IsDRMPCFeasible.step`,
  `dtStep_mem_drmpcFeasibleSet`, `closedLoopState`, `drmpc_recursive_feasibility`,
  `exists_not_recursive_feasible_of_zero_not_mem_tightenedInputSet`,
  `exists_not_isFeedbackRPISet_of_zero_not_mem_tightenedInputSet`.
- Section 4.3, RPI characterization of $\mathcal{X}_N$ (Definition 7, `RMPCforLSLinear_vs.tex:325`):
  `isFeedbackRPISet_drmpcFeasibleSet`, `isRobustPositiveInvariantSet_drmpcFeasibleSet`.

## Formalization notes

- Theorem 14 (`RMPCforLSLinear_vs.tex:524`) omits the assumption $0 \in \mathbb{U}_M$ (also
  inherited by Theorem 17, `RMPCforLSLinear_vs.tex:553`, via the Definition 15 RPI requirement on
  $\mathcal{X}_N$); `IsDRMPCFeasible.step`, `isFeedbackRPISet_drmpcFeasibleSet`, and
  `drmpc_recursive_feasibility` formalize the repaired statement under $0 \in \mathbb{U}_M$, while
  `exists_not_recursive_feasible_of_zero_not_mem_tightenedInputSet` and
  `exists_not_isFeedbackRPISet_of_zero_not_mem_tightenedInputSet` construct a counterexample
  satisfying all standing assumptions of the paper when $0 \notin \mathbb{U}_M$.
-/

public section

namespace Papers.arxiv_2510_01794

open scoped Matrix

/-! ### 1. Shifted and deadbeat-compensated candidate nominal input sequence -/

section ShiftedCandidate

/-- Candidate nominal input sequence $\tilde{u}_{0|1}, \dots, \tilde{u}_{N-1|1}$ at step $1$
formed by shifting $u_{1|0}, \dots, u_{N-1|0}$ (padded with $u_{N|0} = 0$) and adding the
deadbeat disturbance feedback correction $K_j d_0$ for $j < M$. -/
@[expose]
def shiftedDRMPCInput {n m : Type*} [Fintype n] {M N : ℕ}
    (K : Fin M → Matrix m n ℝ) (u : Fin N → m → ℝ) (d₀ : n → ℝ) (j : Fin N) : m → ℝ :=
  extendInputZero u (j.1 + 1) +
    if h : j.1 < M then K ⟨j.1, h⟩ *ᵥ d₀ else 0

/-- Definitional characterization of `shiftedDRMPCInput`. -/
theorem shiftedDRMPCInput_def {n m : Type*} [Fintype n] {M N : ℕ}
    (K : Fin M → Matrix m n ℝ) (u : Fin N → m → ℝ) (d₀ : n → ℝ) (j : Fin N) :
    shiftedDRMPCInput K u d₀ j =
      extendInputZero u (j.1 + 1) +
        if h : j.1 < M then K ⟨j.1, h⟩ *ᵥ d₀ else 0 :=
  rfl

/-- Evaluation of `shiftedDRMPCInput` for $j < M$. -/
lemma shiftedDRMPCInput_of_lt {n m : Type*} [Fintype n] {M N : ℕ}
    (K : Fin M → Matrix m n ℝ) (u : Fin N → m → ℝ) (d₀ : n → ℝ)
    {j : Fin N} (hj : j.1 < M) :
    shiftedDRMPCInput K u d₀ j = extendInputZero u (j.1 + 1) + K ⟨j.1, hj⟩ *ᵥ d₀ := by
  simp [shiftedDRMPCInput, hj]

/-- Evaluation of `shiftedDRMPCInput` for $M \le j$. -/
lemma shiftedDRMPCInput_of_ge {n m : Type*} [Fintype n] {M N : ℕ}
    (K : Fin M → Matrix m n ℝ) (u : Fin N → m → ℝ) (d₀ : n → ℝ)
    {j : Fin N} (hj : M ≤ j.1) :
    shiftedDRMPCInput K u d₀ j = extendInputZero u (j.1 + 1) := by
  simp [shiftedDRMPCInput, Nat.not_lt.mpr hj]

/-- Under zero disturbance $d_0 = 0$, `shiftedDRMPCInput` reduces to the pure time-shift
`j ↦ extendInputZero u (j.1 + 1)`. -/
@[simp, grind =]
lemma shiftedDRMPCInput_zero {n m : Type*} [Fintype n] {M N : ℕ}
    (K : Fin M → Matrix m n ℝ) (u : Fin N → m → ℝ) (j : Fin N) :
    shiftedDRMPCInput K u 0 j = extendInputZero u (j.1 + 1) := by
  simp [shiftedDRMPCInput]

/-- Once `Matrix.controlTrajectory A B x₀ (extendInputZero u)` reaches $0$ at step $N$, it stays at
$0$ for all subsequent steps $r \ge N$. -/
lemma controlTrajectory_extendInputZero_eq_zero_of_ge {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : n → ℝ) {N : ℕ}
    (u : Fin N → m → ℝ) (hN : Matrix.controlTrajectory A B x₀ (extendInputZero u) N = 0)
    {r : ℕ} (hr : N ≤ r) :
    Matrix.controlTrajectory A B x₀ (extendInputZero u) r = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  clear hr
  induction k with
  | zero => simpa using hN
  | succ k ih =>
    rw [← Nat.add_assoc, Matrix.controlTrajectory_succ, ih,
      extendInputZero_of_ge u (Nat.le_add_right N k),
      Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]

/-- **Exact shifted nominal state trajectory identity**: under a deadbeat gain sequence `K` of
horizon $1 \le M \le N$, starting from $x_1 = \mathrm{dtStep}\ A\ B\ x_0\ u_0\ d_0$, the nominal
state trajectory of `shiftedDRMPCInput K u d₀` satisfies
$\tilde{x}_{0|1} = x_{1|0} + d_0$,
$\tilde{x}_{j|1} = x_{j+1|0} + \Phi_{j-1} d_0$ for $1 \le j < M$, and
$\tilde{x}_{j|1} = x_{j+1|0}$ for $M \le j \le N$. -/
theorem controlTrajectory_shiftedDRMPCInput_eq {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] {A : Matrix n n ℝ} {B : Matrix n m ℝ} {M N : ℕ}
    {K : Fin M → Matrix m n ℝ} (hK : IsDeadbeatGainSeq A B M K) (hM1 : 1 ≤ M) (hMN : M ≤ N)
    (x₀ : n → ℝ) (u : Fin N → m → ℝ) (d₀ : n → ℝ) {j : ℕ} (hj : j ≤ N) :
    Matrix.controlTrajectory A B
        (dtStep A B x₀ (u ⟨0, by omega⟩) d₀)
        (extendInputZero (shiftedDRMPCInput K u d₀)) j =
      Matrix.controlTrajectory A B x₀ (extendInputZero u) (j + 1) +
        if hj0 : j = 0 then d₀
        else if hjM : j < M then auxSensMatrix A B K ⟨j - 1, by omega⟩ *ᵥ d₀
        else 0 := by
  have hN_pos : 0 < N := by omega
  induction j with
  | zero =>
    simp only [Matrix.controlTrajectory_zero, Matrix.controlTrajectory_succ, dtStep_def,
      extendInputZero_of_lt u hN_pos, ↓reduceDIte]
  | succ j ih =>
    have hjN : j < N := Nat.lt_of_succ_le hj
    rw [Matrix.controlTrajectory_succ, ih (Nat.le_of_lt hjN), extendInputZero_of_lt _ hjN]
    have hstep0 :
        Matrix.controlTrajectory A B x₀ (extendInputZero u) (j + 1 + 1) =
          A *ᵥ Matrix.controlTrajectory A B x₀ (extendInputZero u) (j + 1) +
            B *ᵥ extendInputZero u (j + 1) :=
      Matrix.controlTrajectory_succ A B x₀ (extendInputZero u) (j + 1)
    rw [hstep0]
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · have h0M : 0 < M := hM1
      simp only [Nat.zero_add, ↓reduceDIte,
        shiftedDRMPCInput_of_lt K u d₀ (j := ⟨0, hjN⟩) h0M,
        Matrix.mulVec_add, Nat.succ_ne_zero]
      have hlin :
          A *ᵥ Matrix.controlTrajectory A B x₀ (extendInputZero u) 1 + A *ᵥ d₀ +
            (B *ᵥ extendInputZero u 1 + B *ᵥ (K ⟨0, h0M⟩ *ᵥ d₀)) =
          (A *ᵥ Matrix.controlTrajectory A B x₀ (extendInputZero u) 1 +
            B *ᵥ extendInputZero u 1) +
            (A + B * K ⟨0, h0M⟩) *ᵥ d₀ := by
        rw [Matrix.add_mulVec, Matrix.mulVec_mulVec]
        abel
      rw [hlin]
      congr 1
      by_cases h1M : 1 < M
      · simp [h1M, auxSensMatrix_zero]
      · have hMeq1 : M = 1 := by omega
        subst hMeq1
        simp only [lt_self_iff_false, ↓reduceDIte]
        rw [← auxSensMatrix_zero A B K zero_lt_one]
        have hlast := auxSensMatrix_last_eq_zero hK zero_lt_one
        simpa using congrArg (· *ᵥ d₀) hlast
    · have hj0 : ¬ (j = 0) := Nat.ne_of_gt hjpos
      have hsj0 : ¬ (j + 1 = 0) := Nat.succ_ne_zero j
      simp only [hj0, hsj0, ↓reduceDIte]
      by_cases hjM : j < M
      · simp only [hjM, ↓reduceDIte, shiftedDRMPCInput_of_lt K u d₀ (j := ⟨j, hjN⟩) hjM]
        have hlin :
            A *ᵥ (Matrix.controlTrajectory A B x₀ (extendInputZero u) (j + 1) +
              auxSensMatrix A B K ⟨j - 1, by omega⟩ *ᵥ d₀) +
              B *ᵥ (extendInputZero u (j + 1) + K ⟨j, hjM⟩ *ᵥ d₀) =
            (A *ᵥ Matrix.controlTrajectory A B x₀ (extendInputZero u) (j + 1) +
              B *ᵥ extendInputZero u (j + 1)) +
              (A * auxSensMatrix A B K ⟨j - 1, by omega⟩ + B * K ⟨j, hjM⟩) *ᵥ d₀ := by
          rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.add_mulVec,
            Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
          abel
        rw [hlin]
        congr 1
        by_cases hsjM : j + 1 < M
        · simp only [hsjM, ↓reduceDIte]
          have hsucc := auxSensMatrix_succ A B K (j := j - 1) (by omega)
          have heq1 : (⟨j - 1 + 1, by omega⟩ : Fin M) = ⟨j, hjM⟩ := by
            ext; simp; omega
          have heq2 : (⟨j - 1, Nat.lt_of_succ_lt (by omega)⟩ : Fin M) =
              ⟨j - 1, by omega⟩ := rfl
          have heq3 : (⟨j + 1 - 1, by omega⟩ : Fin M) = ⟨j, hjM⟩ := by
            ext; simp
          rw [heq1, heq2] at hsucc
          rw [heq3, ← hsucc]
        · simp only [hsjM, ↓reduceDIte]
          have hsucc := auxSensMatrix_succ A B K (j := j - 1) (by omega)
          have heq1 : (⟨j - 1 + 1, by omega⟩ : Fin M) = ⟨M - 1, Nat.sub_lt hM1 zero_lt_one⟩ := by
            ext; simp; omega
          have heq2 : (⟨j - 1, Nat.lt_of_succ_lt (by omega)⟩ : Fin M) =
              ⟨j - 1, by omega⟩ := rfl
          have heq3 : (⟨j, hjM⟩ : Fin M) = ⟨M - 1, Nat.sub_lt hM1 zero_lt_one⟩ := by
            ext; simp; omega
          rw [heq1, heq2, auxSensMatrix_last_eq_zero hK hM1] at hsucc
          rw [heq3, ← hsucc, Matrix.zero_mulVec]
      · have hsjM : ¬ (j + 1 < M) := by omega
        simp only [hjM, hsjM, ↓reduceDIte,
          shiftedDRMPCInput_of_ge K u d₀ (j := ⟨j, hjN⟩) (Nat.not_lt.mp hjM), add_zero]

/-- In particular, at the terminal step $j = N$, `shiftedDRMPCInput K u d₀` steers $x_1$ to $0$. -/
theorem controlTrajectory_shiftedDRMPCInput_terminal {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] {A : Matrix n n ℝ} {B : Matrix n m ℝ} {M N : ℕ}
    {K : Fin M → Matrix m n ℝ} (hK : IsDeadbeatGainSeq A B M K) (hM1 : 1 ≤ M) (hMN : M ≤ N)
    {x₀ : n → ℝ} {u : Fin N → m → ℝ}
    (hN : Matrix.controlTrajectory A B x₀ (extendInputZero u) N = 0) (d₀ : n → ℝ) :
    Matrix.controlTrajectory A B
        (dtStep A B x₀ (u ⟨0, by omega⟩) d₀)
        (extendInputZero (shiftedDRMPCInput K u d₀)) N = 0 := by
  rw [controlTrajectory_shiftedDRMPCInput_eq hK hM1 hMN x₀ u d₀ le_rfl]
  have hN0 : ¬ (N = 0) := by omega
  have hNM : ¬ (N < M) := by omega
  simp only [hN0, hNM, ↓reduceDIte, add_zero]
  exact controlTrajectory_extendInputZero_eq_zero_of_ge A B x₀ u hN (Nat.le_succ N)

end ShiftedCandidate

/-! ### 2. One-step recursive feasibility -/

section OneStepFeasibility

/-- **One-step recursive feasibility**: if $u$ is DRMPC-feasible at $x_0$, $1 \le M \le N$,
$0 \in \mathbb{D}$, and $0 \in \mathbb{U}_M$, then for any disturbance $d_0 \in \mathbb{D}$,
the realized next state $x_1 = A x_0 + B u_{0|0} + d_0$ lies in $\mathbb{X}$ and
`shiftedDRMPCInput K u d₀` is DRMPC-feasible at $x_1$. -/
theorem IsDRMPCFeasible.step {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {𝕏 : Set (n → ℝ)} {𝕌 : Set (m → ℝ)}
    {𝔻 : Set (n → ℝ)} {M N : ℕ} {K : Fin M → Matrix m n ℝ}
    (hK : IsDeadbeatGainSeq A B M K) (hM1 : 1 ≤ M) (hMN : M ≤ N)
    (h0D : (0 : n → ℝ) ∈ 𝔻) (h0U : (0 : m → ℝ) ∈ tightenedInputSet 𝕌 𝔻 K M)
    {x₀ : n → ℝ} {u : Fin N → m → ℝ}
    (hfeas : IsDRMPCFeasible A B 𝕏 𝕌 𝔻 K N x₀ u) {d₀ : n → ℝ} (hd₀ : d₀ ∈ 𝔻) :
    dtStep A B x₀ (u ⟨0, by omega⟩) d₀ ∈ 𝕏 ∧
      IsDRMPCFeasible A B 𝕏 𝕌 𝔻 K N
        (dtStep A B x₀ (u ⟨0, by omega⟩) d₀) (shiftedDRMPCInput K u d₀) := by
  rcases hfeas with ⟨hu_in, hx_in, hx_term⟩
  have h0N : 0 < N := by omega
  refine ⟨?_, ?_, ?_, controlTrajectory_shiftedDRMPCInput_terminal hK hM1 hMN hx_term d₀⟩
  · have hx1 : Matrix.controlTrajectory A B x₀ (extendInputZero u) 1 ∈
        tightenedStateSet 𝕏 𝔻 A B K 1 := hx_in ⟨0, h0N⟩
    rw [tightenedStateSet_one, Set.mem_pontryaginDiff_iff] at hx1
    have hstep1 : dtStep A B x₀ (u ⟨0, h0N⟩) d₀ =
        Matrix.controlTrajectory A B x₀ (extendInputZero u) 1 + d₀ := by
      simp [dtStep_def, Matrix.controlTrajectory_succ, extendInputZero_of_lt u h0N]
    rw [hstep1]
    exact hx1 d₀ hd₀
  · intro j
    by_cases hjM : j.1 < M
    · rw [shiftedDRMPCInput_of_lt K u d₀ hjM]
      by_cases hj1N : j.1 + 1 < N
      · rw [extendInputZero_of_lt u hj1N]
        have hu_next : u ⟨j.1 + 1, hj1N⟩ ∈ tightenedInputSet 𝕌 𝔻 K (j.1 + 1) :=
          hu_in ⟨j.1 + 1, hj1N⟩
        rw [tightenedInputSet_succ_of_lt 𝕌 𝔻 K hjM, Set.mem_pontryaginDiff_iff] at hu_next
        exact hu_next (K ⟨j.1, hjM⟩ *ᵥ d₀) ⟨d₀, hd₀, rfl⟩
      · have hj_eq : j.1 + 1 = N := by omega
        have hNM_eq : N = M := by omega
        rw [extendInputZero_of_ge u (by omega : N ≤ j.1 + 1), zero_add]
        have h0M' : (0 : m → ℝ) ∈ tightenedInputSet 𝕌 𝔻 K (j.1 + 1) := by
          rwa [hj_eq, hNM_eq]
        rw [tightenedInputSet_succ_of_lt 𝕌 𝔻 K hjM, Set.mem_pontryaginDiff_iff] at h0M'
        simpa using h0M' (K ⟨j.1, hjM⟩ *ᵥ d₀) ⟨d₀, hd₀, rfl⟩
    · have hMle : M ≤ j.1 := Nat.not_lt.mp hjM
      rw [shiftedDRMPCInput_of_ge K u d₀ hMle]
      by_cases hj1N : j.1 + 1 < N
      · rw [extendInputZero_of_lt u hj1N, ← tightenedInputSet_succ_of_ge 𝕌 𝔻 K hMle]
        exact hu_in ⟨j.1 + 1, hj1N⟩
      · rw [extendInputZero_of_ge u (by omega : N ≤ j.1 + 1)]
        exact zero_mem_tightenedInputSet_of_mem_M h0D h0U j.1
  · intro j
    have hj1_le_N : j.1 + 1 ≤ N := Nat.succ_le_of_lt j.2
    rw [controlTrajectory_shiftedDRMPCInput_eq hK hM1 hMN x₀ u d₀ hj1_le_N]
    have hj1_ne_0 : ¬ (j.1 + 1 = 0) := Nat.succ_ne_zero j.1
    simp only [hj1_ne_0, ↓reduceDIte]
    by_cases hj1M : j.1 + 1 < M
    · simp only [hj1M, ↓reduceDIte, Nat.add_sub_cancel]
      have hx_next : Matrix.controlTrajectory A B x₀ (extendInputZero u) (j.1 + 1 + 1) ∈
          tightenedStateSet 𝕏 𝔻 A B K (j.1 + 1 + 1) :=
        hx_in ⟨j.1 + 1, by omega⟩
      rw [tightenedStateSet_succ_succ_of_lt 𝕏 𝔻 A B K (by omega : j.1 < M - 1),
        Set.mem_pontryaginDiff_iff] at hx_next
      have hidx : (⟨j.1, Nat.lt_of_lt_pred (by omega : j.1 < M - 1)⟩ : Fin M) =
          ⟨j.1, by omega⟩ := rfl
      rw [hidx] at hx_next
      exact hx_next (auxSensMatrix A B K ⟨j.1, by omega⟩ *ᵥ d₀) ⟨d₀, hd₀, rfl⟩
    · have hMle : M ≤ j.1 + 1 := Nat.not_lt.mp hj1M
      simp only [hj1M, ↓reduceDIte, add_zero]
      by_cases hj1N : j.1 + 1 < N
      · rw [← tightenedStateSet_succ_succ_of_ge 𝕏 𝔻 A B K (by omega : M - 1 ≤ j.1)]
        exact hx_in ⟨j.1 + 1, hj1N⟩
      · have hj_eq : j.1 + 1 = N := by omega
        rw [hj_eq, controlTrajectory_extendInputZero_eq_zero_of_ge A B x₀ u hx_term
          (Nat.le_succ N), ← hx_term]
        have hlast := hx_in ⟨N - 1, by omega⟩
        rwa [Nat.sub_add_cancel (by omega : 1 ≤ N)] at hlast

/-- Membership form of `IsDRMPCFeasible.step`: if $x_0 \in \mathcal{X}_N$ and $u$ is feasible at
$x_0$, then $x_1 = \mathrm{dtStep}\ A\ B\ x_0\ u_0\ d_0 \in \mathcal{X}_N$ for every
$d_0 \in \mathbb{D}$. -/
theorem dtStep_mem_drmpcFeasibleSet {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {𝕏 : Set (n → ℝ)} {𝕌 : Set (m → ℝ)}
    {𝔻 : Set (n → ℝ)} {M N : ℕ} {K : Fin M → Matrix m n ℝ}
    (hK : IsDeadbeatGainSeq A B M K) (hM1 : 1 ≤ M) (hMN : M ≤ N)
    (h0D : (0 : n → ℝ) ∈ 𝔻) (h0U : (0 : m → ℝ) ∈ tightenedInputSet 𝕌 𝔻 K M)
    {x₀ : n → ℝ} {u : Fin N → m → ℝ}
    (hfeas : IsDRMPCFeasible A B 𝕏 𝕌 𝔻 K N x₀ u) {d₀ : n → ℝ} (hd₀ : d₀ ∈ 𝔻) :
    dtStep A B x₀ (u ⟨0, by omega⟩) d₀ ∈ drmpcFeasibleSet A B 𝕏 𝕌 𝔻 K N := by
  obtain ⟨hx1, hfeas1⟩ := hfeas.step hK hM1 hMN h0D h0U hd₀
  exact ⟨hx1, shiftedDRMPCInput K u d₀, hfeas1⟩

end OneStepFeasibility

/-! ### 3. Closed-loop recursive feasibility (Theorem 14) and RPI invariance -/

section ClosedLoopRecursiveFeasibility

/-- Closed-loop state trajectory $x_{k+1} = A x_k + B \kappa(x_k) + d_k$ starting from $x_0$
under a static state-feedback law $\kappa : \mathbb{R}^n \to \mathbb{R}^m$ and disturbance
sequence $d : \mathbb{N} \to \mathbb{R}^n$. -/
@[expose]
def closedLoopState {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (κ : (n → ℝ) → (m → ℝ))
    (x₀ : n → ℝ) (d : ℕ → n → ℝ) : ℕ → n → ℝ
  | 0 => x₀
  | k + 1 => dtStep A B (closedLoopState A B κ x₀ d k) (κ (closedLoopState A B κ x₀ d k)) (d k)

/-- At time step $k = 0$, `closedLoopState` equals $x_0$. -/
@[simp, grind =]
lemma closedLoopState_zero {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (κ : (n → ℝ) → (m → ℝ))
    (x₀ : n → ℝ) (d : ℕ → n → ℝ) :
    closedLoopState A B κ x₀ d 0 = x₀ :=
  rfl

/-- One-step transition of `closedLoopState`. -/
@[simp, grind =]
lemma closedLoopState_succ {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (κ : (n → ℝ) → (m → ℝ))
    (x₀ : n → ℝ) (d : ℕ → n → ℝ) (k : ℕ) :
    closedLoopState A B κ x₀ d (k + 1) =
      dtStep A B (closedLoopState A B κ x₀ d k) (κ (closedLoopState A B κ x₀ d k)) (d k) :=
  rfl

/-- Exact identification of `closedLoopState` with `dtTrajectory` evaluated at the realized
closed-loop input sequence $k \mapsto \kappa(x_k)$. -/
theorem closedLoopState_eq_dtTrajectory {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (κ : (n → ℝ) → (m → ℝ))
    (x₀ : n → ℝ) (d : ℕ → n → ℝ) :
    closedLoopState A B κ x₀ d =
      dtTrajectory A B x₀ (fun k ↦ κ (closedLoopState A B κ x₀ d k)) d := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [closedLoopState_succ, dtTrajectory_succ_eq_dtStep, ih]

/-- **RPI invariance of the DRMPC feasible set $\mathcal{X}_N$** (Definition 7): under any DRMPC
feedback law $\kappa_N$ (`IsDRMPCFeedbackLaw`),
$\mathcal{X}_N$ is a feedback robust positively invariant set (`IsFeedbackRPISet`). -/
theorem isFeedbackRPISet_drmpcFeasibleSet {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {𝕏 : Set (n → ℝ)} {𝕌 : Set (m → ℝ)}
    {𝔻 : Set (n → ℝ)} {M N : ℕ} {K : Fin M → Matrix m n ℝ}
    (hK : IsDeadbeatGainSeq A B M K) (hM1 : 1 ≤ M) (hMN : M ≤ N)
    (h0D : (0 : n → ℝ) ∈ 𝔻) (h0U : (0 : m → ℝ) ∈ tightenedInputSet 𝕌 𝔻 K M)
    {ℓ : (n → ℝ) → (m → ℝ) → ℝ} {κ : (n → ℝ) → (m → ℝ)}
    (hκ : IsDRMPCFeedbackLaw A B 𝕏 𝕌 𝔻 K N ℓ κ) :
    IsFeedbackRPISet A B κ 𝕏 𝕌 𝔻 (drmpcFeasibleSet A B 𝕏 𝕌 𝔻 K N) := by
  refine ⟨drmpcFeasibleSet_subset A B 𝕏 𝕌 𝔻 K N, fun x hx ↦ ?_⟩
  obtain ⟨u, hopt, hκ_eq⟩ := hκ x hx
  have h0N : 0 < N := by omega
  have hκx : κ x = u ⟨0, h0N⟩ := hκ_eq h0N
  refine ⟨?_, fun d hd ↦ ?_⟩
  · rw [hκx]
    have hu0 : u ⟨0, h0N⟩ ∈ tightenedInputSet 𝕌 𝔻 K 0 := hopt.1.1 ⟨0, h0N⟩
    rwa [tightenedInputSet_zero] at hu0
  · have hstep_eq : A *ᵥ x + B *ᵥ κ x + d = dtStep A B x (u ⟨0, h0N⟩) d := by
      rw [hκx]; rfl
    rw [hstep_eq]
    exact dtStep_mem_drmpcFeasibleSet hK hM1 hMN h0D h0U hopt.1 hd

/-- Bridge from `isFeedbackRPISet_drmpcFeasibleSet` to `Dynamics.IsRobustPositiveInvariantSet`. -/
theorem isRobustPositiveInvariantSet_drmpcFeasibleSet {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] {A : Matrix n n ℝ} {B : Matrix n m ℝ} {𝕏 : Set (n → ℝ)} {𝕌 : Set (m → ℝ)}
    {𝔻 : Set (n → ℝ)} {M N : ℕ} {K : Fin M → Matrix m n ℝ}
    (hK : IsDeadbeatGainSeq A B M K) (hM1 : 1 ≤ M) (hMN : M ≤ N)
    (h0D : (0 : n → ℝ) ∈ 𝔻) (h0U : (0 : m → ℝ) ∈ tightenedInputSet 𝕌 𝔻 K M)
    {ℓ : (n → ℝ) → (m → ℝ) → ℝ} {κ : (n → ℝ) → (m → ℝ)}
    (hκ : IsDRMPCFeedbackLaw A B 𝕏 𝕌 𝔻 K N ℓ κ) :
    Dynamics.IsRobustPositiveInvariantSet
      (fun x d ↦ A *ᵥ x + B *ᵥ κ x + d) 𝕏 𝔻 (drmpcFeasibleSet A B 𝕏 𝕌 𝔻 K N) :=
  ((isFeedbackRPISet_iff_isRobustPositiveInvariantSet A B κ 𝕏 𝕌 𝔻 _).mp
    (isFeedbackRPISet_drmpcFeasibleSet hK hM1 hMN h0D h0U hκ)).2

/-- **Theorem 14 (`RMPCforLSLinear_vs.tex:524`, recursive feasibility)**: if the DRMPC problem is
feasible at $k = 0$ for $x_0 \in \mathcal{X}_N$, then under any DRMPC feedback law $\kappa_N$ and
any admissible disturbance sequence $d_k \in \mathbb{D}$ ($k \in \mathbb{N}$), the DRMPC problem
remains feasible for all future closed-loop states $x_k \in \mathcal{X}_N \subseteq \mathbb{X}$
and all realized control inputs satisfy $\kappa_N(x_k) \in \mathbb{U}$. -/
theorem drmpc_recursive_feasibility {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {𝕏 : Set (n → ℝ)} {𝕌 : Set (m → ℝ)}
    {𝔻 : Set (n → ℝ)} {M N : ℕ} {K : Fin M → Matrix m n ℝ}
    (hK : IsDeadbeatGainSeq A B M K) (hM1 : 1 ≤ M) (hMN : M ≤ N)
    (h0D : (0 : n → ℝ) ∈ 𝔻) (h0U : (0 : m → ℝ) ∈ tightenedInputSet 𝕌 𝔻 K M)
    {ℓ : (n → ℝ) → (m → ℝ) → ℝ} {κ : (n → ℝ) → (m → ℝ)}
    (hκ : IsDRMPCFeedbackLaw A B 𝕏 𝕌 𝔻 K N ℓ κ)
    {x₀ : n → ℝ} (hx₀ : x₀ ∈ drmpcFeasibleSet A B 𝕏 𝕌 𝔻 K N)
    {d : ℕ → n → ℝ} (hd : ∀ k, d k ∈ 𝔻) (k : ℕ) :
    closedLoopState A B κ x₀ d k ∈ drmpcFeasibleSet A B 𝕏 𝕌 𝔻 K N ∧
      closedLoopState A B κ x₀ d k ∈ 𝕏 ∧
      κ (closedLoopState A B κ x₀ d k) ∈ 𝕌 := by
  have hrpi := isFeedbackRPISet_drmpcFeasibleSet hK hM1 hMN h0D h0U hκ
  have hmem : ∀ j : ℕ, closedLoopState A B κ x₀ d j ∈ drmpcFeasibleSet A B 𝕏 𝕌 𝔻 K N := by
    intro j
    induction j with
    | zero => exact hx₀
    | succ j ih =>
      rw [closedLoopState_succ, dtStep_def]
      exact (hrpi.2 _ ih).2 (d j) (hd j)
  exact ⟨hmem k, hrpi.1 (hmem k), (hrpi.2 _ (hmem k)).1⟩

end ClosedLoopRecursiveFeasibility

/-! ### 4. Sharpness counterexample when $0 \notin \mathbb{U}_M$ -/

section SharpnessCounterexample

private def ceIntervalMatrix : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i.1 = 0 then 1 else -1

private def ceIntervalRhs (a b : ℝ) : Fin 2 → ℝ :=
  fun i ↦ if i.1 = 0 then b else -a

private lemma mem_ceInterval_iff {a b : ℝ} {x : Fin 1 → ℝ} :
    x ∈ Matrix.matrixPolyhedron ceIntervalMatrix (ceIntervalRhs a b) ↔
      a ≤ x 0 ∧ x 0 ≤ b := by
  simp only [Matrix.mem_matrixPolyhedron_iff, Pi.le_def, Matrix.mulVec, dotProduct,
    Fin.sum_univ_one, ceIntervalMatrix, ceIntervalRhs, Matrix.of_apply]
  constructor
  · intro h
    have h0 : x 0 ≤ b := by simpa using h 0
    have h1 : -x 0 ≤ -a := by simpa using h 1
    exact ⟨by linarith, h0⟩
  · rintro ⟨ha, hb⟩ i
    fin_cases i
    · simpa using hb
    · simp; linarith

private lemma isPolytope_ceInterval (a b : ℝ) :
    Convex.IsPolytope (Matrix.matrixPolyhedron ceIntervalMatrix (ceIntervalRhs a b)) := by
  rw [isPolytope_iff_isConvexPolyhedron_and_isBounded]
  refine ⟨(isConvexPolyhedron_iff_exists_matrixPolyhedron _).mpr
      ⟨2, ceIntervalMatrix, ceIntervalRhs a b, rfl⟩, ?_⟩
  rw [Metric.isBounded_iff_subset_closedBall (0 : Fin 1 → ℝ)]
  refine ⟨max |a| |b|, fun x hx ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := mem_ceInterval_iff.mp hx
  rw [Metric.mem_closedBall, dist_pi_le_iff (le_trans (abs_nonneg a) (le_max_left |a| |b|))]
  intro i
  fin_cases i
  have h0 : |x 0| ≤ max |a| |b| := abs_le.mpr
    ⟨by linarith [neg_abs_le a, le_max_left |a| |b|],
      by linarith [le_abs_self b, le_max_right |a| |b|]⟩
  simpa [Real.dist_eq] using h0

private lemma zero_mem_interior_ceInterval {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    (0 : Fin 1 → ℝ) ∈
      interior (Matrix.matrixPolyhedron ceIntervalMatrix (ceIntervalRhs a b)) :=
  mem_interior.mpr
    ⟨(fun x : Fin 1 → ℝ ↦ x 0) ⁻¹' Set.Ioo a b,
      fun _ hx ↦ mem_ceInterval_iff.mpr ⟨hx.1.le, hx.2.le⟩,
      isOpen_Ioo.preimage (continuous_apply 0), ⟨ha, hb⟩⟩

private lemma norm_fin_one_eq_abs (x : Fin 1 → ℝ) : ‖x‖ = |x 0| := by
  refine le_antisymm ?_ ?_
  · have hpi : dist x 0 ≤ |x 0| := (dist_pi_le_iff (abs_nonneg (x 0))).mpr fun i ↦ by
      fin_cases i; simp
    simpa [dist_zero_right] using hpi
  · have hpi : dist x 0 ≤ dist x 0 := le_rfl
    rw [dist_pi_le_iff dist_nonneg] at hpi
    simpa [dist_zero_right] using hpi 0

private lemma ce_isControllable :
    Matrix.IsControllable (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [Matrix.isControllable_iff_reachableSubmoduleUpTo_card, Fintype.card_fin,
    ← surjective_controllabilityBlockMatrix_iff]
  intro y
  refine ⟨fun _ ↦ y 0, ?_⟩
  rw [Matrix.mulVecLin_apply, controllabilityBlockMatrix_mulVec, Fin.sum_univ_one]
  ext i
  fin_cases i
  simp

private lemma ce_deadbeatHorizon :
    deadbeatHorizon (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      ce_isControllable = 1 := by
  apply le_antisymm
  · simpa [Fintype.card_fin] using
      deadbeatHorizon_le_card (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 ce_isControllable
  · refine Nat.one_le_iff_ne_zero.mpr fun h0 ↦ ?_
    have htop := reachableSubmoduleUpTo_deadbeatHorizon
      (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 ce_isControllable
    rw [h0, Matrix.reachableSubmoduleUpTo_zero] at htop
    have hmem : (fun _ : Fin 1 ↦ (1 : ℝ)) ∈ (⊥ : Submodule ℝ (Fin 1 → ℝ)) := by
      rw [htop]; exact Submodule.mem_top
    rw [Submodule.mem_bot] at hmem
    exact one_ne_zero (congr_fun hmem 0)

private lemma ce_traj_one (x : Fin 1 → ℝ) (v : Fin 2 → Fin 1 → ℝ) :
    Matrix.controlTrajectory (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 x (extendInputZero v) 1 =
      x + v 0 := by
  rw [Matrix.controlTrajectory_succ, Matrix.controlTrajectory_zero,
    extendInputZero_of_lt v (by omega : 0 < 2), Matrix.one_mulVec, Matrix.one_mulVec]
  rfl

private lemma ce_traj_two (x : Fin 1 → ℝ) (v : Fin 2 → Fin 1 → ℝ) :
    Matrix.controlTrajectory (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 x (extendInputZero v) 2 =
      x + v 0 + v 1 := by
  rw [Matrix.controlTrajectory_succ, ce_traj_one,
    extendInputZero_of_lt v (by omega : 1 < 2), Matrix.one_mulVec, Matrix.one_mulVec]
  rfl

private lemma ce_objective_two (ℓ : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ)
    (x : Fin 1 → ℝ) (v : Fin 2 → Fin 1 → ℝ) :
    drmpcObjective ℓ (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 x v = ℓ x (v 0) + ℓ (x + v 0) (v 1) := by
  rw [drmpcObjective_def, Fin.sum_univ_two]
  change ℓ (Matrix.controlTrajectory 1 1 x (extendInputZero v) 0) (v 0) +
      ℓ (Matrix.controlTrajectory 1 1 x (extendInputZero v) 1) (v 1) = _
  rw [Matrix.controlTrajectory_zero, ce_traj_one]

/-- **Sharpness of $0 \in \mathbb{U}_M$ for Theorem 14**:
on `Fin 1 → ℝ` with $A = 1$, $B = 1$, minimal deadbeat horizon $M = 1$, prediction horizon
$N = 2 > M$, $K_0 = -1$, polytopic constraint sets $\mathbb{X} = [-10, 10]$,
$\mathbb{U} = [-1, 5]$, and $\mathbb{D} = [-1, 3]$ (so $0 \in \mathrm{int}(\mathbb{X}),
\mathrm{int}(\mathbb{U}), \mathrm{int}(\mathbb{D}), \mathrm{int}(\mathbb{X}_1)$ and
$\mathbb{U}_1 = [2, 4] \ne \emptyset$, while $0 \notin \mathbb{U}_1$), and the continuous
quadratically bounded stage cost $\ell(x, u) = \|x\|^2 (1 + \|u\|^2 / (1 + \|u\|^2))$, an optimal
DRMPC feedback law $\kappa$ exists, yet for every DRMPC feedback law $\kappa$, the feasible
initial state $x_0 = -2 \in \mathcal{X}_2$ and disturbance $d_0 = 3 \in \mathbb{D}$ drive the
closed-loop state to $x_1 = 1 \notin \mathcal{X}_2$. -/
theorem exists_not_recursive_feasible_of_zero_not_mem_tightenedInputSet :
    ∃ (A B : Matrix (Fin 1) (Fin 1) ℝ) (hctrl : Matrix.IsControllable A B)
      (K : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ)
      (𝕏 𝕌 𝔻 : Set (Fin 1 → ℝ)) (ℓ : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ)
      (x₀ d₀ : Fin 1 → ℝ),
      deadbeatHorizon A B hctrl = 1 ∧
        IsDeadbeatGainSeq A B 1 K ∧
        Convex.IsPolytope 𝕏 ∧ Convex.IsPolytope 𝕌 ∧ Convex.IsPolytope 𝔻 ∧
        (0 : Fin 1 → ℝ) ∈ interior 𝕏 ∧
        (0 : Fin 1 → ℝ) ∈ interior 𝕌 ∧
        (0 : Fin 1 → ℝ) ∈ interior 𝔻 ∧
        (0 : Fin 1 → ℝ) ∈ interior (tightenedStateSet 𝕏 𝔻 A B K 1) ∧
        (tightenedInputSet 𝕌 𝔻 K 1).Nonempty ∧
        (0 : Fin 1 → ℝ) ∉ tightenedInputSet 𝕌 𝔻 K 1 ∧
        (∀ x ∈ 𝕏, ∀ u ∈ 𝕌, ‖x‖ ^ 2 ≤ ℓ x u ∧ ℓ x u ≤ 2 * ‖x‖ ^ 2) ∧
        Continuous (Function.uncurry ℓ) ∧
        (∃ κ : (Fin 1 → ℝ) → (Fin 1 → ℝ), IsDRMPCFeedbackLaw A B 𝕏 𝕌 𝔻 K 2 ℓ κ) ∧
        x₀ ∈ drmpcFeasibleSet A B 𝕏 𝕌 𝔻 K 2 ∧
        d₀ ∈ 𝔻 ∧
        ∀ κ : (Fin 1 → ℝ) → (Fin 1 → ℝ),
          IsDRMPCFeedbackLaw A B 𝕏 𝕌 𝔻 K 2 ℓ κ →
          dtStep A B x₀ (κ x₀) d₀ ∉ drmpcFeasibleSet A B 𝕏 𝕌 𝔻 K 2 := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1
  let B : Matrix (Fin 1) (Fin 1) ℝ := 1
  let K : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ -1
  let 𝕏 : Set (Fin 1 → ℝ) := Matrix.matrixPolyhedron ceIntervalMatrix (ceIntervalRhs (-10) 10)
  let 𝕌 : Set (Fin 1 → ℝ) := Matrix.matrixPolyhedron ceIntervalMatrix (ceIntervalRhs (-1) 5)
  let 𝔻 : Set (Fin 1 → ℝ) := Matrix.matrixPolyhedron ceIntervalMatrix (ceIntervalRhs (-1) 3)
  let ℓ : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ :=
    fun x u ↦ ‖x‖ ^ 2 * (1 + ‖u‖ ^ 2 / (1 + ‖u‖ ^ 2))
  let x₀ : Fin 1 → ℝ := fun _ ↦ -2
  let d₀ : Fin 1 → ℝ := fun _ ↦ 3
  have hK : IsDeadbeatGainSeq A B 1 K := by
    rw [isDeadbeatGainSeq_iff]
    ext i j
    fin_cases i; fin_cases j
    simp [A, B, K]
  have hX_poly : Convex.IsPolytope 𝕏 := isPolytope_ceInterval (-10) 10
  have hU_poly : Convex.IsPolytope 𝕌 := isPolytope_ceInterval (-1) 5
  have hD_poly : Convex.IsPolytope 𝔻 := isPolytope_ceInterval (-1) 3
  have h0X_int : (0 : Fin 1 → ℝ) ∈ interior 𝕏 :=
    zero_mem_interior_ceInterval (by norm_num) (by norm_num)
  have h0U_int : (0 : Fin 1 → ℝ) ∈ interior 𝕌 :=
    zero_mem_interior_ceInterval (by norm_num) (by norm_num)
  have h0D_int : (0 : Fin 1 → ℝ) ∈ interior 𝔻 :=
    zero_mem_interior_ceInterval (by norm_num) (by norm_num)
  have hX1_sub :
      Matrix.matrixPolyhedron ceIntervalMatrix (ceIntervalRhs (-9) 7) ⊆
        tightenedStateSet 𝕏 𝔻 A B K 1 := by
    intro x hx
    obtain ⟨hxlo, hxhi⟩ := mem_ceInterval_iff.mp hx
    rw [tightenedStateSet_one, Set.mem_pontryaginDiff_iff]
    intro d hd
    obtain ⟨hdlo, hdhi⟩ := mem_ceInterval_iff.mp hd
    rw [mem_ceInterval_iff, Pi.add_apply]
    exact ⟨by linarith, by linarith⟩
  have h0X1_int : (0 : Fin 1 → ℝ) ∈ interior (tightenedStateSet 𝕏 𝔻 A B K 1) :=
    interior_mono hX1_sub (zero_mem_interior_ceInterval (by norm_num) (by norm_num))
  have hU1_iff : ∀ u : Fin 1 → ℝ, u ∈ tightenedInputSet 𝕌 𝔻 K 1 ↔ 2 ≤ u 0 ∧ u 0 ≤ 4 := by
    intro u
    rw [tightenedInputSet_succ_of_lt 𝕌 𝔻 K Nat.zero_lt_one, tightenedInputSet_zero,
      Set.mem_pontryaginDiff_iff]
    constructor
    · intro hu
      have hhi := hu (K ⟨0, Nat.zero_lt_one⟩ *ᵥ (fun _ ↦ 3))
        ⟨fun _ ↦ 3, mem_ceInterval_iff.mpr (by norm_num), rfl⟩
      have hlo := hu (K ⟨0, Nat.zero_lt_one⟩ *ᵥ (fun _ ↦ -1))
        ⟨fun _ ↦ -1, mem_ceInterval_iff.mpr (by norm_num), rfl⟩
      rw [mem_ceInterval_iff] at hhi hlo
      simp [K, Matrix.mulVec, dotProduct] at hhi hlo
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hu2, hu4⟩ _ ⟨d, hd, rfl⟩
      obtain ⟨hdlo, hdhi⟩ := mem_ceInterval_iff.mp hd
      rw [mem_ceInterval_iff]
      simp only [Pi.add_apply, K, Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply]
      exact ⟨by linarith, by linarith⟩
  have hU1_ne : (tightenedInputSet 𝕌 𝔻 K 1).Nonempty :=
    ⟨fun _ ↦ 2, (hU1_iff _).mpr (by norm_num)⟩
  have h0_not_U1 : (0 : Fin 1 → ℝ) ∉ tightenedInputSet 𝕌 𝔻 K 1 := fun h ↦ by
    have := ((hU1_iff 0).mp h).1
    norm_num at this
  have hℓ_formula : ∀ x u : Fin 1 → ℝ,
      ℓ x u = (x 0) ^ 2 * (1 + (u 0) ^ 2 / (1 + (u 0) ^ 2)) := by
    intro x u
    dsimp [ℓ]
    rw [norm_fin_one_eq_abs x, norm_fin_one_eq_abs u, sq_abs, sq_abs]
  have hℓ_bounds : ∀ x ∈ 𝕏, ∀ u ∈ 𝕌, ‖x‖ ^ 2 ≤ ℓ x u ∧ ℓ x u ≤ 2 * ‖x‖ ^ 2 := by
    intro x _ u _
    have hx0 : 0 ≤ ‖x‖ ^ 2 := sq_nonneg ‖x‖
    have hu0 : 0 ≤ ‖u‖ ^ 2 := sq_nonneg ‖u‖
    have hfrac0 : 0 ≤ ‖u‖ ^ 2 / (1 + ‖u‖ ^ 2) := div_nonneg hu0 (by linarith)
    have hfrac1 : ‖u‖ ^ 2 / (1 + ‖u‖ ^ 2) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    dsimp [ℓ]
    exact ⟨by nlinarith, by nlinarith⟩
  have hℓ_cont : Continuous (Function.uncurry ℓ) := by
    change Continuous fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
      ‖p.1‖ ^ 2 * (1 + ‖p.2‖ ^ 2 / (1 + ‖p.2‖ ^ 2))
    fun_prop (disch := intro p; positivity)
  have hκ_ex : ∃ κ : (Fin 1 → ℝ) → (Fin 1 → ℝ), IsDRMPCFeedbackLaw A B 𝕏 𝕌 𝔻 K 2 ℓ κ :=
    exists_isDRMPCFeedbackLaw A B (Matrix.isClosed_matrixPolyhedron ceIntervalMatrix _)
      hU_poly.isCompact (interior_subset h0D_int) K 2 hℓ_cont.continuousOn
  let u_opt : Fin 2 → Fin 1 → ℝ := fun j _ ↦ if j.1 = 0 then 0 else 2
  have hu_opt_feas : IsDRMPCFeasible A B 𝕏 𝕌 𝔻 K 2 x₀ u_opt := by
    refine ⟨fun j ↦ ?_, fun j ↦ ?_, ?_⟩
    · fin_cases j
      · change u_opt 0 ∈ tightenedInputSet 𝕌 𝔻 K 0
        rw [tightenedInputSet_zero, mem_ceInterval_iff]
        simp [u_opt]
      · change u_opt 1 ∈ tightenedInputSet 𝕌 𝔻 K 1
        rw [hU1_iff]
        simp [u_opt]
        norm_num
    · fin_cases j
      · change Matrix.controlTrajectory A B x₀ (extendInputZero u_opt) 1 ∈
          tightenedStateSet 𝕏 𝔻 A B K 1
        rw [ce_traj_one]
        exact hX1_sub (mem_ceInterval_iff.mpr (by simp [x₀, u_opt]; norm_num))
      · change Matrix.controlTrajectory A B x₀ (extendInputZero u_opt) 2 ∈
          tightenedStateSet 𝕏 𝔻 A B K 2
        rw [ce_traj_two, tightenedStateSet_of_ge 𝕏 𝔻 A B K le_rfl (by omega : 1 ≤ 2)]
        exact hX1_sub (mem_ceInterval_iff.mpr (by simp [x₀, u_opt]))
    · rw [ce_traj_two]
      ext i
      fin_cases i
      simp [x₀, u_opt]
  have hx₀_mem : x₀ ∈ drmpcFeasibleSet A B 𝕏 𝕌 𝔻 K 2 :=
    ⟨mem_ceInterval_iff.mpr (by simp [x₀]; norm_num), u_opt, hu_opt_feas⟩
  have hd₀_mem : d₀ ∈ 𝔻 := mem_ceInterval_iff.mpr (by simp [d₀]; norm_num)
  have hobj_u_opt : drmpcObjective ℓ A B x₀ u_opt = 56 / 5 := by
    rw [ce_objective_two, hℓ_formula, hℓ_formula]
    simp [x₀, u_opt]
    norm_num
  refine ⟨A, B, ce_isControllable, K, 𝕏, 𝕌, 𝔻, ℓ, x₀, d₀,
    ce_deadbeatHorizon, hK, hX_poly, hU_poly, hD_poly,
    h0X_int, h0U_int, h0D_int, h0X1_int, hU1_ne, h0_not_U1,
    hℓ_bounds, hℓ_cont, hκ_ex, hx₀_mem, hd₀_mem, fun κ hκ hx₁_mem ↦ ?_⟩
  obtain ⟨v, hv_opt, hκ_eq⟩ := hκ x₀ hx₀_mem
  have hv1_ge : 2 ≤ v 1 0 := ((hU1_iff (v 1)).mp (hv_opt.1.1 1)).1
  have hv_term := congr_fun hv_opt.1.2.2 0
  rw [ce_traj_two] at hv_term
  have hv1_eq : v 1 0 = 2 - v 0 0 := by
    have h0 : (-2 : ℝ) + v 0 0 + v 1 0 = 0 := by simpa [x₀] using hv_term
    linarith
  have hv0_nonpos : v 0 0 ≤ 0 := by linarith
  have hv0_eq_zero : v 0 0 = 0 := by
    by_contra hne
    have ha_neg : v 0 0 < 0 := lt_of_le_of_ne hv0_nonpos hne
    have hterm1 : 4 < ℓ x₀ (v 0) := by
      rw [hℓ_formula]
      have ha2 : 0 < (v 0 0) ^ 2 := sq_pos_of_neg ha_neg
      have hfrac : 0 < (v 0 0) ^ 2 / (1 + (v 0 0) ^ 2) := div_pos ha2 (by positivity)
      have hx00 : x₀ 0 = -2 := rfl
      rw [hx00]
      nlinarith
    have hterm2 : 36 / 5 < ℓ (x₀ + v 0) (v 1) := by
      rw [hℓ_formula]
      have hx10 : (x₀ + v 0) 0 = -(2 - v 0 0) := by simp [x₀]; ring
      rw [hx10, hv1_eq, neg_sq]
      set t : ℝ := (2 - v 0 0) ^ 2
      have ht4 : 4 < t := by dsimp [t]; nlinarith
      have h1t : 0 < 1 + t := by linarith
      have hdiff : t * (1 + t / (1 + t)) - 36 / 5 =
          ((t - 4) * (10 * t + 9)) / (5 * (1 + t)) := by
        field_simp
        ring
      have hpos : 0 < ((t - 4) * (10 * t + 9)) / (5 * (1 + t)) := by
        have ht4_pos : 0 < t - 4 := by linarith
        have ht10_pos : 0 < 10 * t + 9 := by linarith
        positivity
      linarith
    have hle := hv_opt.2 u_opt hu_opt_feas
    rw [ce_objective_two, hobj_u_opt] at hle
    linarith
  have hv0_vec : v 0 = 0 := by
    ext i; fin_cases i; exact hv0_eq_zero
  have hκx₀ : κ x₀ = 0 := by
    rw [hκ_eq Nat.zero_lt_two]
    exact hv0_vec
  rcases hx₁_mem with ⟨_, w, hw_in, _, hw_term⟩
  have hw0_in : w 0 ∈ 𝕌 := by simpa [tightenedInputSet_zero] using hw_in 0
  have hw0_ge : -1 ≤ w 0 0 := (mem_ceInterval_iff.mp hw0_in).1
  have hw1_ge : 2 ≤ w 1 0 := ((hU1_iff (w 1)).mp (hw_in 1)).1
  have hw_term0 := congr_fun hw_term 0
  rw [ce_traj_two] at hw_term0
  simp only [dtStep_def, A, B, Matrix.one_mulVec, hκx₀, Matrix.mulVec_zero, add_zero,
    Pi.add_apply, Pi.zero_apply, x₀, d₀] at hw_term0
  linarith

/-- **Sharpness of $0 \in \mathbb{U}_M$ for RPI invariance (Theorem 14 and Theorem 17)**:
under the counterexample `exists_not_recursive_feasible_of_zero_not_mem_tightenedInputSet`,
$\mathcal{X}_2$ fails to be a feedback RPI set under every DRMPC feedback law $\kappa$, showing that
$0 \in \mathbb{U}_M$ is also strictly necessary for Theorem 17 (`RMPCforLSLinear_vs.tex:553`). -/
theorem exists_not_isFeedbackRPISet_of_zero_not_mem_tightenedInputSet :
    ∃ (A B : Matrix (Fin 1) (Fin 1) ℝ) (hctrl : Matrix.IsControllable A B)
      (K : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ)
      (𝕏 𝕌 𝔻 : Set (Fin 1 → ℝ)) (ℓ : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ),
      deadbeatHorizon A B hctrl = 1 ∧
        IsDeadbeatGainSeq A B 1 K ∧
        Convex.IsPolytope 𝕏 ∧ Convex.IsPolytope 𝕌 ∧ Convex.IsPolytope 𝔻 ∧
        (0 : Fin 1 → ℝ) ∈ interior 𝕏 ∧
        (0 : Fin 1 → ℝ) ∈ interior 𝕌 ∧
        (0 : Fin 1 → ℝ) ∈ interior 𝔻 ∧
        (0 : Fin 1 → ℝ) ∈ interior (tightenedStateSet 𝕏 𝔻 A B K 1) ∧
        (tightenedInputSet 𝕌 𝔻 K 1).Nonempty ∧
        (0 : Fin 1 → ℝ) ∉ tightenedInputSet 𝕌 𝔻 K 1 ∧
        (∀ x ∈ 𝕏, ∀ u ∈ 𝕌, ‖x‖ ^ 2 ≤ ℓ x u ∧ ℓ x u ≤ 2 * ‖x‖ ^ 2) ∧
        Continuous (Function.uncurry ℓ) ∧
        (∃ κ : (Fin 1 → ℝ) → (Fin 1 → ℝ), IsDRMPCFeedbackLaw A B 𝕏 𝕌 𝔻 K 2 ℓ κ) ∧
        ∀ κ : (Fin 1 → ℝ) → (Fin 1 → ℝ),
          IsDRMPCFeedbackLaw A B 𝕏 𝕌 𝔻 K 2 ℓ κ →
          ¬ IsFeedbackRPISet A B κ 𝕏 𝕌 𝔻 (drmpcFeasibleSet A B 𝕏 𝕌 𝔻 K 2) := by
  obtain ⟨A, B, hctrl, K, 𝕏, 𝕌, 𝔻, ℓ, x₀, d₀, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    h12, h13, h14, hx₀, hd₀, hnot⟩ :=
    exists_not_recursive_feasible_of_zero_not_mem_tightenedInputSet
  refine ⟨A, B, hctrl, K, 𝕏, 𝕌, 𝔻, ℓ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    h14, fun κ hκ hrpi ↦ ?_⟩
  have hmem := (hrpi.2 x₀ hx₀).2 d₀ hd₀
  exact hnot κ hκ hmem

end SharpnessCounterexample

/-! ### 5. One-step candidate objective identity -/

section CandidateObjectiveIdentity

/-- **Exact one-step candidate cost identity**: when $1 \le M \le N$, `K` is a deadbeat gain
sequence, $u$ steers $x_0$ to $x_{N|0} = 0$, and $\ell(0, 0) = 0$, the candidate objective
`drmpcObjective ℓ A B x₁ (shiftedDRMPCInput K u d₀)` satisfies
$$J_N(x_1, \tilde{u}_{\cdot|1}) + \ell(x_0, u_0) +
    \sum_{j=0}^{M-1} \ell(x_{j+1|0}, u_{j+1|0}) =
  J_N(x_0, u) + \sum_{j=0}^{M-1} \ell(\tilde{x}_{j|1}, \tilde{u}_{j|1}),$$
where $u_{N|0} = 0$ and $x_{N|0} = 0$. -/
theorem drmpcObjective_shiftedDRMPCInput_add {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {M N : ℕ}
    {K : Fin M → Matrix m n ℝ} (hK : IsDeadbeatGainSeq A B M K) (hM1 : 1 ≤ M) (hMN : M ≤ N)
    {ℓ : (n → ℝ) → (m → ℝ) → ℝ} (hℓ0 : ℓ 0 0 = 0)
    {x₀ : n → ℝ} {u : Fin N → m → ℝ}
    (hN : Matrix.controlTrajectory A B x₀ (extendInputZero u) N = 0) (d₀ : n → ℝ) :
    drmpcObjective ℓ A B (dtStep A B x₀ (u ⟨0, by omega⟩) d₀) (shiftedDRMPCInput K u d₀) +
        ℓ x₀ (u ⟨0, by omega⟩) +
        ∑ j : Fin M,
          ℓ (Matrix.controlTrajectory A B x₀ (extendInputZero u) (j.1 + 1))
            (extendInputZero u (j.1 + 1)) =
      drmpcObjective ℓ A B x₀ u +
        ∑ j : Fin M,
          ℓ (Matrix.controlTrajectory A B
              (dtStep A B x₀ (u ⟨0, by omega⟩) d₀)
              (extendInputZero (shiftedDRMPCInput K u d₀)) j.1)
            (shiftedDRMPCInput K u d₀ ⟨j.1, by omega⟩) := by
  have hN_pos : 0 < N := by omega
  let x₁ := dtStep A B x₀ (u ⟨0, hN_pos⟩) d₀
  let u₁ := shiftedDRMPCInput K u d₀
  let f₀ : ℕ → ℝ := fun j ↦
    ℓ (Matrix.controlTrajectory A B x₀ (extendInputZero u) j) (extendInputZero u j)
  let f₁ : ℕ → ℝ := fun j ↦
    ℓ (Matrix.controlTrajectory A B x₁ (extendInputZero u₁) j) (extendInputZero u₁ j)
  have hf₀_N : f₀ N = 0 := by
    dsimp [f₀]
    rw [hN, extendInputZero_of_ge u le_rfl, hℓ0]
  have hf₁_eq_f₀ : ∀ j ∈ Finset.Ico M N, f₁ j = f₀ (j + 1) := by
    intro j hj
    rcases Finset.mem_Ico.mp hj with ⟨hlo, hhi⟩
    have hj0 : ¬ (j = 0) := by omega
    have hjM : ¬ (j < M) := Nat.not_lt.mpr hlo
    have htraj_eq :
        Matrix.controlTrajectory A B x₁ (extendInputZero u₁) j =
          Matrix.controlTrajectory A B x₀ (extendInputZero u) (j + 1) := by
      rw [controlTrajectory_shiftedDRMPCInput_eq hK hM1 hMN x₀ u d₀ (Nat.le_of_lt hhi)]
      simp [hj0, hjM]
    have hu_eq : extendInputZero u₁ j = extendInputZero u (j + 1) := by
      rw [extendInputZero_of_lt u₁ hhi]
      exact shiftedDRMPCInput_of_ge K u d₀ (j := ⟨j, hhi⟩) hlo
    dsimp [f₁]
    rw [htraj_eq, hu_eq]
  have hobj₁ :
      drmpcObjective ℓ A B x₁ u₁ =
        (∑ j ∈ Finset.range M, f₁ j) + ∑ j ∈ Finset.Ico M N, f₀ (j + 1) := by
    have hfin_eq : drmpcObjective ℓ A B x₁ u₁ = ∑ j ∈ Finset.range N, f₁ j := by
      rw [drmpcObjective_def]
      have hcongr :
          (∑ j : Fin N,
            ℓ (Matrix.controlTrajectory A B x₁ (extendInputZero u₁) j.1) (u₁ j)) =
          ∑ j : Fin N, f₁ j.1 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [f₁]; rw [extendInputZero_of_lt u₁ j.2]
      rw [hcongr, Fin.sum_univ_eq_sum_range f₁ N]
    rw [hfin_eq, ← Finset.sum_range_add_sum_Ico f₁ hMN]
    exact congrArg _ (Finset.sum_congr rfl hf₁_eq_f₀)
  have hobj₀ :
      drmpcObjective ℓ A B x₀ u =
        f₀ 0 + ∑ j ∈ Finset.range (N - 1), f₀ (j + 1) := by
    have hfin_eq : drmpcObjective ℓ A B x₀ u = ∑ j ∈ Finset.range N, f₀ j := by
      rw [drmpcObjective_def]
      have hcongr :
          (∑ j : Fin N,
            ℓ (Matrix.controlTrajectory A B x₀ (extendInputZero u) j.1) (u j)) =
          ∑ j : Fin N, f₀ j.1 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [f₀]; rw [extendInputZero_of_lt u j.2]
      rw [hcongr, Fin.sum_univ_eq_sum_range f₀ N]
    rw [hfin_eq]
    obtain ⟨K', hN_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN_pos)
    rw [hN_eq, Finset.sum_range_succ', add_comm]
    simp
  have htail_shift :
      (∑ j ∈ Finset.Ico M N, f₀ (j + 1)) + f₀ M =
        ∑ j ∈ Finset.Ico (M - 1) (N - 1), f₀ (j + 1) := by
    by_cases hMN_eq : M = N
    · subst hMN_eq
      simp [hf₀_N]
    · have hlt : M < N := lt_of_le_of_ne hMN hMN_eq
      have hIco_lo :
          Finset.Ico (M - 1) (N - 1) = insert (M - 1) (Finset.Ico M (N - 1)) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnotmem_lo : M - 1 ∉ Finset.Ico M (N - 1) := by simp; omega
      have hIco_hi :
          Finset.Ico M N = insert (N - 1) (Finset.Ico M (N - 1)) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnotmem_hi : N - 1 ∉ Finset.Ico M (N - 1) := by simp
      rw [hIco_hi, Finset.sum_insert hnotmem_hi, hIco_lo, Finset.sum_insert hnotmem_lo]
      have hM_idx : M - 1 + 1 = M := Nat.sub_add_cancel hM1
      have hN_idx : N - 1 + 1 = N := Nat.sub_add_cancel hN_pos
      rw [hM_idx, hN_idx, hf₀_N, zero_add]
      ring
  have hrange_split :
      ∑ j ∈ Finset.range (N - 1), f₀ (j + 1) =
        (∑ j ∈ Finset.range (M - 1), f₀ (j + 1)) +
          ∑ j ∈ Finset.Ico (M - 1) (N - 1), f₀ (j + 1) :=
    (Finset.sum_range_add_sum_Ico (fun j ↦ f₀ (j + 1)) (by omega : M - 1 ≤ N - 1)).symm
  have hM_range :
      ∑ j ∈ Finset.range M, f₀ (j + 1) =
        (∑ j ∈ Finset.range (M - 1), f₀ (j + 1)) + f₀ M := by
    obtain ⟨m', hM_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hM1)
    rw [hM_eq, Finset.sum_range_succ]
    simp
  have hf₀_0 : f₀ 0 = ℓ x₀ (u ⟨0, hN_pos⟩) := by
    dsimp [f₀]; rw [extendInputZero_of_lt u hN_pos]
  have hLHS_fin :
      (∑ j : Fin M,
        ℓ (Matrix.controlTrajectory A B x₀ (extendInputZero u) (j.1 + 1))
          (extendInputZero u (j.1 + 1))) =
      ∑ j ∈ Finset.range M, f₀ (j + 1) :=
    Fin.sum_univ_eq_sum_range (fun j ↦ f₀ (j + 1)) M
  have hRHS_fin :
      (∑ j : Fin M,
        ℓ (Matrix.controlTrajectory A B x₁ (extendInputZero u₁) j.1)
          (u₁ ⟨j.1, by omega⟩)) =
      ∑ j ∈ Finset.range M, f₁ j := by
    have hcongr :
        (∑ j : Fin M,
          ℓ (Matrix.controlTrajectory A B x₁ (extendInputZero u₁) j.1)
            (u₁ ⟨j.1, by omega⟩)) =
        ∑ j : Fin M, f₁ j.1 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [f₁]; rw [extendInputZero_of_lt u₁ (by omega : j.1 < N)]
    rw [hcongr, Fin.sum_univ_eq_sum_range f₁ M]
  rw [hobj₁, hobj₀, hLHS_fin, hRHS_fin, hM_range, hrange_split, ← htail_shift, hf₀_0]
  ring

end CandidateObjectiveIdentity

end Papers.arxiv_2510_01794
