module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minh Vu, Konstantinos Slavakis, "Online
   reinforcement learning via sparse Gaussian mixture model Q-functions", arXiv:2509.14585 (v3),
   https://arxiv.org/abs/2509.14585v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_14585.Defs
public import Papers.arxiv_2509_14585.Bellman
public import Papers.arxiv_2509_14585.HadamardSparsity
public import Papers.arxiv_2509_14585.RiemannianGeometry
public import Papers.arxiv_2509_14585.RiemannianOptimization

/-!
# Online Approximate Policy Iteration via Sparse GMM Q-Functions and Numerical Benchmarks

Formalization of Section III ("Online Approximate PI via S-GMM-QFs") and Section IV ("Numerical
tests") of Minh Vu and Konstantinos Slavakis, *Online Reinforcement Learning via Sparse Gaussian
Mixture Model Q-Functions* (`arXiv:2509.14585v3`), under standard Lean axioms.

## Main declarations

* `ExperienceBuffer`, `updateBuffer`: Capacity-bounded FIFO experience buffer $\mathcal{B}_n$.
* `IsValidMinibatchSample`, `IncludesLatestTuple`, `sampleWithLatest`: Minibatch dataset sampling
  $\mathcal{D}_n$ of size $T$ from $\mathcal{B}_{n+1}$ retaining the latest incoming tuple.
* `radamMomentumUpdate`, `radamSecondMomentUpdate`, `radamParamUpdate`, `one_sub_pow_pos`:
  Riemannian Adam update equations (4a)–(4c) and positivity of bias-correction factors.
* `OnlinePIState`, `initOnlinePIState`, `greedyPolicyImprovement`, `onlinePIStep`,
  `onlinePIRollout`: Algorithmic state, greedy policy improvement, single-step transition, and
  multi-step rollout invariants of Algorithm 1.
* `gmmLearnableParamCount_mono`, `gmmLearnableParamCount_activeGaussians_le`, `acrobotReward`,
  `lunarPositionProj`, `exists_onlinePIRollout_nonvacuous`: Active-Gaussian parameter reduction,
  Acrobot and Lunar Lander benchmark specifications and parameter comparisons, and a non-vacuity
  witness for the online PI rollout.
-/

public section

namespace Papers.arxiv_2509_14585

/-! ### Section III.1: FIFO Experience Buffer $\mathcal{B}_n$ -/

/-- Experience buffer $\mathcal{B}_n$ ordered from oldest tuple at the head to newest at the
tail. -/
abbrev ExperienceBuffer (Ds : ℕ) (A : Type*) : Type _ := List (ExperienceTuple Ds A)

/-- Capacity-bounded experience buffer update: appends $e$ to $\mathcal{B}_n$ and evicts oldest
entries whenever the resulting length exceeds $B$. -/
def updateBuffer {Ds : ℕ} {A : Type*} (B : ℕ) (buf : ExperienceBuffer Ds A)
    (e : ExperienceTuple Ds A) : ExperienceBuffer Ds A :=
  let buf' := buf ++ [e]
  if buf'.length > B then buf'.drop (buf'.length - B) else buf'

theorem updateBuffer_def {Ds : ℕ} {A : Type*} (B : ℕ) (buf : ExperienceBuffer Ds A)
    (e : ExperienceTuple Ds A) :
    updateBuffer B buf e =
      if (buf ++ [e]).length > B then (buf ++ [e]).drop ((buf ++ [e]).length - B)
      else buf ++ [e] := by rfl

theorem updateBuffer_of_length_lt {Ds : ℕ} {A : Type*} {B : ℕ} {buf : ExperienceBuffer Ds A}
    (hlt : buf.length < B) (e : ExperienceTuple Ds A) : updateBuffer B buf e = buf ++ [e] := by
  rw [updateBuffer_def]; split_ifs with h
  · simp only [List.length_append, List.length_singleton] at h; omega
  · rfl

theorem length_updateBuffer_of_lt {Ds : ℕ} {A : Type*} {B : ℕ} {buf : ExperienceBuffer Ds A}
    (hlt : buf.length < B) (e : ExperienceTuple Ds A) :
    (updateBuffer B buf e).length = buf.length + 1 := by
  rw [updateBuffer_of_length_lt hlt, List.length_append, List.length_singleton]

theorem updateBuffer_eq_drop_append {Ds : ℕ} {A : Type*} {B : ℕ} (_hB : 0 < B)
    (buf : ExperienceBuffer Ds A) (e : ExperienceTuple Ds A) :
    updateBuffer B buf e =
      (if buf.length + 1 > B then buf.drop (buf.length + 1 - B) else buf) ++ [e] := by
  rw [updateBuffer_def]; simp only [List.length_append, List.length_singleton]
  split_ifs with h
  · rw [List.drop_append_of_le_length (by omega)]
  · rfl

theorem updateBuffer_eq_tail_append_of_length_eq {Ds : ℕ} {A : Type*} {B : ℕ} (hB : 0 < B)
    {buf : ExperienceBuffer Ds A} (heq : buf.length = B) (e : ExperienceTuple Ds A) :
    updateBuffer B buf e = buf.tail ++ [e] := by
  rw [updateBuffer_eq_drop_append hB, heq]; split_ifs with hgt
  · have hsub : B + 1 - B = 1 := by omega
    rw [hsub, List.drop_one]
  · omega

theorem length_updateBuffer_of_eq {Ds : ℕ} {A : Type*} {B : ℕ} (hB : 0 < B)
    {buf : ExperienceBuffer Ds A} (heq : buf.length = B) (e : ExperienceTuple Ds A) :
    (updateBuffer B buf e).length = B := by
  rw [updateBuffer_eq_tail_append_of_length_eq hB heq, List.length_append, List.length_tail,
    List.length_singleton, heq]; omega

theorem length_updateBuffer_le_capacity {Ds : ℕ} {A : Type*} (B : ℕ)
    (buf : ExperienceBuffer Ds A) (e : ExperienceTuple Ds A) :
    (updateBuffer B buf e).length ≤ B := by
  rw [updateBuffer_def]; split_ifs with h
  · rw [List.length_drop]; omega
  · omega

theorem length_updateBuffer_le {Ds : ℕ} {A : Type*} {B : ℕ} (_hB : 0 < B)
    {buf : ExperienceBuffer Ds A} (_hbuf : buf.length ≤ B) (e : ExperienceTuple Ds A) :
    (updateBuffer B buf e).length ≤ B :=
  length_updateBuffer_le_capacity B buf e

theorem mem_updateBuffer_self {Ds : ℕ} {A : Type*} {B : ℕ} (hB : 0 < B)
    (buf : ExperienceBuffer Ds A) (e : ExperienceTuple Ds A) : e ∈ updateBuffer B buf e := by
  rw [updateBuffer_eq_drop_append hB]
  exact List.mem_append_right _ (List.mem_singleton_self e)

theorem updateBuffer_nonempty {Ds : ℕ} {A : Type*} {B : ℕ} (hB : 0 < B)
    (buf : ExperienceBuffer Ds A) (e : ExperienceTuple Ds A) : updateBuffer B buf e ≠ [] :=
  fun h ↦ List.not_mem_nil (h ▸ mem_updateBuffer_self hB buf e)

theorem mem_updateBuffer_subset {Ds : ℕ} {A : Type*} (B : ℕ) (buf : ExperienceBuffer Ds A)
    (e x : ExperienceTuple Ds A) (hx : x ∈ updateBuffer B buf e) : x ∈ buf ∨ x = e := by
  rw [updateBuffer_def] at hx; split_ifs at hx with h
  · simpa using List.mem_of_mem_drop hx
  · simpa using hx

/-! ### Section III.2: Minibatch Dataset Sampling $\mathcal{D}_n$ Retaining Latest Tuple -/

/-- A minibatch dataset $\mathcal{D}_n$ is valid if every tuple belongs to `buf`. -/
def IsValidMinibatchSample {Ds T : ℕ} {A : Type*} (buf : ExperienceBuffer Ds A)
    (D : Fin T → ExperienceTuple Ds A) : Prop :=
  ∀ t : Fin T, D t ∈ buf

/-- Predicate expressing that the latest incoming tuple $e$ appears in $\mathcal{D}_n$. -/
def IncludesLatestTuple {Ds T : ℕ} {A : Type*} (e : ExperienceTuple Ds A)
    (D : Fin T → ExperienceTuple Ds A) : Prop :=
  ∃ t : Fin T, D t = e

/-- Minibatch sampler of size $T > 0$ placing $e$ at index $0$ and drawing remaining entries from
`buf` via `idx` (falling back to $e$ if out of bounds). -/
def sampleWithLatest {Ds T : ℕ} {A : Type*} (_hT : 0 < T) (buf : ExperienceBuffer Ds A)
    (e : ExperienceTuple Ds A) (idx : Fin T → ℕ) (t : Fin T) : ExperienceTuple Ds A :=
  if t.val = 0 then e else if h : idx t < buf.length then buf[idx t] else e

theorem sampleWithLatest_def {Ds T : ℕ} {A : Type*} (hT : 0 < T) (buf : ExperienceBuffer Ds A)
    (e : ExperienceTuple Ds A) (idx : Fin T → ℕ) (t : Fin T) :
    sampleWithLatest hT buf e idx t =
      if t.val = 0 then e else if h : idx t < buf.length then buf[idx t] else e := by rfl

@[simp] theorem sampleWithLatest_zero {Ds T : ℕ} {A : Type*} (hT : 0 < T)
    (buf : ExperienceBuffer Ds A) (e : ExperienceTuple Ds A) (idx : Fin T → ℕ) :
    sampleWithLatest hT buf e idx ⟨0, hT⟩ = e := by simp [sampleWithLatest]

theorem includesLatestTuple_sampleWithLatest {Ds T : ℕ} {A : Type*} (hT : 0 < T)
    (buf : ExperienceBuffer Ds A) (e : ExperienceTuple Ds A) (idx : Fin T → ℕ) :
    IncludesLatestTuple e (sampleWithLatest hT buf e idx) :=
  ⟨⟨0, hT⟩, sampleWithLatest_zero hT buf e idx⟩

theorem isValidMinibatchSample_sampleWithLatest_of_mem {Ds T : ℕ} {A : Type*} (hT : 0 < T)
    {buf : ExperienceBuffer Ds A} {e : ExperienceTuple Ds A} (he : e ∈ buf)
    (idx : Fin T → ℕ) : IsValidMinibatchSample buf (sampleWithLatest hT buf e idx) := by
  intro t; rw [sampleWithLatest_def]; split_ifs with h0 hlt
  · exact he
  · exact List.getElem_mem hlt
  · exact he

theorem isValidMinibatchSample_sampleWithLatest_updateBuffer {Ds T : ℕ} {A : Type*}
    (hT : 0 < T) {B : ℕ} (hB : 0 < B) (buf : ExperienceBuffer Ds A)
    (e : ExperienceTuple Ds A) (idx : Fin T → ℕ) :
    IsValidMinibatchSample (updateBuffer B buf e)
      (sampleWithLatest hT (updateBuffer B buf e) e idx) ∧
      IncludesLatestTuple e (sampleWithLatest hT (updateBuffer B buf e) e idx) :=
  ⟨isValidMinibatchSample_sampleWithLatest_of_mem hT (mem_updateBuffer_self hB buf e) idx,
    includesLatestTuple_sampleWithLatest hT (updateBuffer B buf e) e idx⟩

/-! ### Section III.3: Riemannian Adam (R-Adam) Updates (4a)–(4c) -/

/-- R-Adam first-moment update (Equation (4a)). -/
def radamMomentumUpdate {Ds K J : ℕ} {A : Type*} (geom : SGMMRiemannianStructure Ds K J A)
    (β₁ : ℝ) (Ω_prev Ω_curr : SGMMParams Ds K J A)
    (pi_prev gradL : SGMMTangent Ds K J A) : SGMMTangent Ds K J A :=
  β₁ • geom.parallelTransport Ω_prev Ω_curr pi_prev + (1 - β₁) • gradL

theorem radamMomentumUpdate_def {Ds K J : ℕ} {A : Type*}
    (geom : SGMMRiemannianStructure Ds K J A) (β₁ : ℝ)
    (Ω_prev Ω_curr : SGMMParams Ds K J A) (pi_prev gradL : SGMMTangent Ds K J A) :
    radamMomentumUpdate geom β₁ Ω_prev Ω_curr pi_prev gradL =
      β₁ • geom.parallelTransport Ω_prev Ω_curr pi_prev + (1 - β₁) • gradL := by rfl

@[simp] theorem radamMomentumUpdate_zero_zero {Ds K J : ℕ} {A : Type*}
    (geom : SGMMRiemannianStructure Ds K J A) (β₁ : ℝ)
    (Ω_prev Ω_curr : SGMMParams Ds K J A) :
    radamMomentumUpdate geom β₁ Ω_prev Ω_curr 0 0 = 0 := by simp [radamMomentumUpdate]

/-- R-Adam second-moment update (Equation (4b)). -/
def radamSecondMomentUpdate {Ds K J : ℕ} {A : Type*} (geom : SGMMRiemannianStructure Ds K J A)
    (β₂ : ℝ) (Ω_curr : SGMMParams Ds K J A) (σ_prev : ℝ)
    (gradL : SGMMTangent Ds K J A) : ℝ :=
  β₂ * σ_prev + (1 - β₂) * tangentNormSq geom Ω_curr gradL

theorem radamSecondMomentUpdate_def {Ds K J : ℕ} {A : Type*}
    (geom : SGMMRiemannianStructure Ds K J A) (β₂ : ℝ) (Ω_curr : SGMMParams Ds K J A)
    (σ_prev : ℝ) (gradL : SGMMTangent Ds K J A) :
    radamSecondMomentUpdate geom β₂ Ω_curr σ_prev gradL =
      β₂ * σ_prev + (1 - β₂) * tangentNormSq geom Ω_curr gradL := by rfl

/-- R-Adam bias-corrected parameter retraction update (Equation (4c)). -/
noncomputable def radamParamUpdate {Ds K J : ℕ} {A : Type*}
    (geom : SGMMRiemannianStructure Ds K J A) (β₁ β₂ γ : ℝ) (n : ℕ)
    (Ω_curr : SGMMParams Ds K J A) (pi_n : SGMMTangent Ds K J A) (σ_n : ℝ) :
    SGMMParams Ds K J A :=
  geom.retraction Ω_curr ((- (γ * (1 - β₂ ^ n) / (σ_n * (1 - β₁ ^ n)))) • pi_n)

theorem radamParamUpdate_def {Ds K J : ℕ} {A : Type*}
    (geom : SGMMRiemannianStructure Ds K J A) (β₁ β₂ γ : ℝ) (n : ℕ)
    (Ω_curr : SGMMParams Ds K J A) (pi_n : SGMMTangent Ds K J A) (σ_n : ℝ) :
    radamParamUpdate geom β₁ β₂ γ n Ω_curr pi_n σ_n =
      geom.retraction Ω_curr ((- (γ * (1 - β₂ ^ n) / (σ_n * (1 - β₁ ^ n)))) • pi_n) := by rfl

theorem one_sub_pow_pos {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) {n : ℕ} (hn : 0 < n) :
    0 < 1 - β ^ n := by linarith [pow_lt_one₀ hβ₀ hβ₁ (Nat.ne_of_gt hn)]

theorem radamSecondMomentUpdate_nonneg {Ds K J : ℕ} {A : Type*}
    (geom : SGMMRiemannianStructure Ds K J A) {β₂ : ℝ} (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ ≤ 1)
    (Ω_curr : SGMMParams Ds K J A) {σ_prev : ℝ} (hσ : 0 ≤ σ_prev)
    (gradL : SGMMTangent Ds K J A) : 0 ≤ radamSecondMomentUpdate geom β₂ Ω_curr σ_prev gradL := by
  rw [radamSecondMomentUpdate_def]
  exact add_nonneg (mul_nonneg hβ₂₀ hσ)
    (mul_nonneg (by linarith) (tangentNormSq_nonneg geom Ω_curr gradL))

theorem radamSecondMomentUpdate_pos_of_grad_ne_zero {Ds K J : ℕ} {A : Type*}
    (geom : SGMMRiemannianStructure Ds K J A) {β₂ : ℝ} (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ < 1)
    (Ω_curr : SGMMParams Ds K J A) {σ_prev : ℝ} (hσ : 0 ≤ σ_prev)
    {gradL : SGMMTangent Ds K J A} (hgrad : gradL ≠ 0) :
    0 < radamSecondMomentUpdate geom β₂ Ω_curr σ_prev gradL := by
  rw [radamSecondMomentUpdate_def]
  exact add_pos_of_nonneg_of_pos (mul_nonneg hβ₂₀ hσ)
    (mul_pos (by linarith) (tangentNormSq_pos_of_ne_zero geom Ω_curr hgrad))

theorem radamSecondMomentUpdate_pos_of_prev_pos {Ds K J : ℕ} {A : Type*}
    (geom : SGMMRiemannianStructure Ds K J A) {β₂ : ℝ} (hβ₂₀ : 0 < β₂) (hβ₂₁ : β₂ ≤ 1)
    (Ω_curr : SGMMParams Ds K J A) {σ_prev : ℝ} (hσ : 0 < σ_prev)
    (gradL : SGMMTangent Ds K J A) : 0 < radamSecondMomentUpdate geom β₂ Ω_curr σ_prev gradL := by
  rw [radamSecondMomentUpdate_def]
  exact add_pos_of_pos_of_nonneg (mul_pos hβ₂₀ hσ)
    (mul_nonneg (by linarith) (tangentNormSq_nonneg geom Ω_curr gradL))

theorem radamDenominator_pos {β₁ σ_n : ℝ} (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1)
    {n : ℕ} (hn : 0 < n) (hσ : 0 < σ_n) : 0 < σ_n * (1 - β₁ ^ n) :=
  mul_pos hσ (one_sub_pow_pos hβ₁₀ hβ₁₁ hn)

@[simp] theorem radamParamUpdate_at_zero_momentum {Ds K J : ℕ} {A : Type*}
    (geom : SGMMRiemannianStructure Ds K J A) (β₁ β₂ γ : ℝ) (n : ℕ)
    (Ω_curr : SGMMParams Ds K J A) (σ_n : ℝ) :
    radamParamUpdate geom β₁ β₂ γ n Ω_curr 0 σ_n = Ω_curr := by
  simp [radamParamUpdate, geom.retraction_zero]

@[simp] theorem radamParamUpdate_at_zero_lr {Ds K J : ℕ} {A : Type*}
    (geom : SGMMRiemannianStructure Ds K J A) (β₁ β₂ : ℝ) (n : ℕ)
    (Ω_curr : SGMMParams Ds K J A) (pi_n : SGMMTangent Ds K J A) (σ_n : ℝ) :
    radamParamUpdate geom β₁ β₂ 0 n Ω_curr pi_n σ_n = Ω_curr := by
  simp [radamParamUpdate, geom.retraction_zero]

/-! ### Section III.4: Algorithm 1 — Online Approximate Policy Iteration -/

/-- Algorithmic state of online approximate policy iteration at discrete step $n \in \mathbb{N}$. -/
structure OnlinePIState (Ds K J : ℕ) (A : Type*) where
  /-- Current discrete time step index $n$. -/
  step : ℕ
  /-- Current S-GMM parameter point $\boldsymbol{\Omega}_n \in \mathfrak{M}_K$. -/
  omega : SGMMParams Ds K J A
  /-- Previous S-GMM parameter point $\boldsymbol{\Omega}_{n-1} \in \mathfrak{M}_K$. -/
  prevOmega : SGMMParams Ds K J A
  /-- Current Riemannian first-moment (momentum) vector $\boldsymbol{\Pi}_n$. -/
  momentum : SGMMTangent Ds K J A
  /-- Current Riemannian second-moment scalar accumulator $\sigma_n$. -/
  secondMoment : ℝ
  /-- Current deterministic policy $\mu_n \colon \mathbb{R}^{D_s} \to \mathfrak{A}$. -/
  policy : Policy (StateVec Ds) A
  /-- Current FIFO experience replay buffer $\mathcal{B}_n$. -/
  buffer : ExperienceBuffer Ds A
  /-- Current environment state $\boldsymbol{s}_n \in \mathbb{R}^{D_s}$. -/
  currentState : StateVec Ds

/-- Current S-GMM Q-function $Q_n \coloneqq Q_{\boldsymbol{\Omega}_n}$ of `st`. -/
noncomputable def OnlinePIState.qFun {Ds K J : ℕ} {A : Type*}
    (st : OnlinePIState Ds K J A) : StateVec Ds × A → ℝ :=
  Function.uncurry (evalSGMM st.omega)

@[simp] theorem OnlinePIState.qFun_apply {Ds K J : ℕ} {A : Type*}
    (st : OnlinePIState Ds K J A) (s : StateVec Ds) (a : A) :
    st.qFun (s, a) = evalSGMM st.omega s a := by rfl

theorem OnlinePIState.qFun_mem_sgmmFullClass {Ds K J : ℕ} {A : Type*}
    (st : OnlinePIState Ds K J A) : st.qFun ∈ sgmmFullClass Ds K J A := by
  rw [mem_sgmmFullClass_iff]
  exact ⟨st.omega, rfl⟩

theorem OnlinePIState.evalSGMMOn_mem_sgmmClass {Ds K J : ℕ} {A : Type*}
    (st : OnlinePIState Ds K J A) (S : Set (StateVec Ds)) :
    evalSGMMOn S st.omega ∈ sgmmClass S K J A := by
  rw [mem_sgmmClass_iff]
  exact ⟨st.omega, rfl⟩

/-- Initialization of Algorithm 1: $n \leftarrow 0$, $\boldsymbol{\Pi}_0 \leftarrow \boldsymbol{0}$,
$\sigma_0 \leftarrow 0$, $\mathcal{B}_0 \leftarrow \emptyset$. -/
def initOnlinePIState {Ds K J : ℕ} {A : Type*} (Ω₀ : SGMMParams Ds K J A)
    (μ₀ : Policy (StateVec Ds) A) (s₀ : StateVec Ds) : OnlinePIState Ds K J A where
  step := 0; omega := Ω₀; prevOmega := Ω₀; momentum := 0
  secondMoment := 0; policy := μ₀; buffer := []; currentState := s₀

@[simp] theorem initOnlinePIState_step {Ds K J : ℕ} {A : Type*} (Ω₀ : SGMMParams Ds K J A)
    (μ₀ : Policy (StateVec Ds) A) (s₀ : StateVec Ds) :
    (initOnlinePIState Ω₀ μ₀ s₀).step = 0 := by rfl

@[simp] theorem initOnlinePIState_omega {Ds K J : ℕ} {A : Type*} (Ω₀ : SGMMParams Ds K J A)
    (μ₀ : Policy (StateVec Ds) A) (s₀ : StateVec Ds) :
    (initOnlinePIState Ω₀ μ₀ s₀).omega = Ω₀ := by rfl

@[simp] theorem initOnlinePIState_prevOmega {Ds K J : ℕ} {A : Type*} (Ω₀ : SGMMParams Ds K J A)
    (μ₀ : Policy (StateVec Ds) A) (s₀ : StateVec Ds) :
    (initOnlinePIState Ω₀ μ₀ s₀).prevOmega = Ω₀ := by rfl

@[simp] theorem initOnlinePIState_momentum {Ds K J : ℕ} {A : Type*} (Ω₀ : SGMMParams Ds K J A)
    (μ₀ : Policy (StateVec Ds) A) (s₀ : StateVec Ds) :
    (initOnlinePIState Ω₀ μ₀ s₀).momentum = 0 := by rfl

@[simp] theorem initOnlinePIState_secondMoment {Ds K J : ℕ} {A : Type*}
    (Ω₀ : SGMMParams Ds K J A) (μ₀ : Policy (StateVec Ds) A) (s₀ : StateVec Ds) :
    (initOnlinePIState Ω₀ μ₀ s₀).secondMoment = 0 := by rfl

@[simp] theorem initOnlinePIState_policy {Ds K J : ℕ} {A : Type*} (Ω₀ : SGMMParams Ds K J A)
    (μ₀ : Policy (StateVec Ds) A) (s₀ : StateVec Ds) :
    (initOnlinePIState Ω₀ μ₀ s₀).policy = μ₀ := by rfl

@[simp] theorem initOnlinePIState_buffer {Ds K J : ℕ} {A : Type*} (Ω₀ : SGMMParams Ds K J A)
    (μ₀ : Policy (StateVec Ds) A) (s₀ : StateVec Ds) :
    (initOnlinePIState Ω₀ μ₀ s₀).buffer = [] := by rfl

@[simp] theorem initOnlinePIState_currentState {Ds K J : ℕ} {A : Type*}
    (Ω₀ : SGMMParams Ds K J A) (μ₀ : Policy (StateVec Ds) A) (s₀ : StateVec Ds) :
    (initOnlinePIState Ω₀ μ₀ s₀).currentState = s₀ := by rfl

/-- Greedy policy improvement $\mu(\boldsymbol{s}) \in \arg\max_{a \in \mathfrak{A}}
Q_{\boldsymbol{\Omega}}(\boldsymbol{s}, a)$. -/
noncomputable def greedyPolicyImprovement {Ds K J : ℕ} {A : Type*} [Fintype A] [Nonempty A]
    (Ω : SGMMParams Ds K J A) (s : StateVec Ds) : A :=
  (Finset.exists_max_image Finset.univ (fun a ↦ evalSGMM Ω s a) Finset.univ_nonempty).choose

theorem evalSGMM_le_greedyPolicyImprovement {Ds K J : ℕ} {A : Type*} [Fintype A] [Nonempty A]
    (Ω : SGMMParams Ds K J A) (s : StateVec Ds) (a : A) :
    evalSGMM Ω s a ≤ evalSGMM Ω s (greedyPolicyImprovement Ω s) :=
  (Finset.exists_max_image Finset.univ (fun a' ↦ evalSGMM Ω s a')
    Finset.univ_nonempty).choose_spec.2 a (Finset.mem_univ a)

theorem evalSGMM_greedyPolicyImprovement_eq_maxActionValue {Ds K J : ℕ} {A : Type*}
    [Fintype A] [Nonempty A] (Ω : SGMMParams Ds K J A) (s : StateVec Ds) :
    evalSGMM Ω s (greedyPolicyImprovement Ω s) =
      maxActionValue (Function.uncurry (evalSGMM Ω)) s :=
  le_antisymm
    (le_maxActionValue (Function.uncurry (evalSGMM Ω)) s (greedyPolicyImprovement Ω s))
    (maxActionValue_le (Function.uncurry (evalSGMM Ω)) s (evalSGMM_le_greedyPolicyImprovement Ω s))

/-- Hyperparameter configuration for Algorithm 1. -/
structure OnlinePIHyperparams (Ds K J T : ℕ) (A : Type*) where
  /-- Riemannian structure (metric, parallel transport, retraction) on $\mathfrak{M}_K$. -/
  geom : SGMMRiemannianStructure Ds K J A
  /-- Maximum capacity $B$ of the FIFO experience replay buffer $\mathcal{B}_n$. -/
  bufferCapacity : ℕ
  /-- Discount factor $\alpha \in [0, 1)$. -/
  discount : ℝ
  /-- Hadamard Frobenius regularization weight $\rho > 0$. -/
  rho : ℝ
  /-- R-Adam first-moment exponential decay rate $\beta_1 \in (0, 1)$. -/
  beta1 : ℝ
  /-- R-Adam second-moment exponential decay rate $\beta_2 \in (0, 1)$. -/
  beta2 : ℝ
  /-- R-Adam step-size / learning rate $\gamma > 0$. -/
  learningRate : ℝ
  /-- Environment reset state $\boldsymbol{s}_0 \in \mathbb{R}^{D_s}$ upon episode termination. -/
  initialState : StateVec Ds
  /-- Minibatch sampler producing $\mathcal{D}_n$ of size $T$ from $\mathcal{B}_{n+1}$ and $e_n$. -/
  sampler : ExperienceBuffer Ds A → ExperienceTuple Ds A → (Fin T → ExperienceTuple Ds A)

/-- Single online step of Algorithm 1: updates $\mathcal{B}_{n+1}$, samples $\mathcal{D}_n$,
updates $(\boldsymbol{\Pi}_{n+1}, \sigma_{n+1}, \boldsymbol{\Omega}_{n+1})$ via R-Adam, performs
greedy policy improvement $\mu_{n+1}$, resets to $\boldsymbol{s}_0$ on termination, and
increments $n \leftarrow n + 1$. -/
noncomputable def onlinePIStep {Ds K J T : ℕ} {A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]
    (cfg : OnlinePIHyperparams Ds K J T A) (st : OnlinePIState Ds K J A)
    (e : ExperienceTuple Ds A) (terminated : Bool) : OnlinePIState Ds K J A :=
  let buf_next := updateBuffer cfg.bufferCapacity st.buffer e
  let D_n := cfg.sampler buf_next e
  let gradL := gradRegularizedLoss cfg.rho st.omega st.qFun st.policy cfg.discount D_n
  let pi_next := radamMomentumUpdate cfg.geom cfg.beta1 st.prevOmega st.omega st.momentum gradL
  let σ_next := radamSecondMomentUpdate cfg.geom cfg.beta2 st.omega st.secondMoment gradL
  let Ω_next := radamParamUpdate cfg.geom cfg.beta1 cfg.beta2 cfg.learningRate
    (st.step + 1) st.omega pi_next σ_next
  { step := st.step + 1, omega := Ω_next, prevOmega := st.omega, momentum := pi_next,
    secondMoment := σ_next, policy := greedyPolicyImprovement Ω_next, buffer := buf_next,
    currentState := if terminated then cfg.initialState else e.nextState }

@[simp] theorem onlinePIStep_step {Ds K J T : ℕ} {A : Type*} [Fintype A] [Nonempty A]
    [DecidableEq A] (cfg : OnlinePIHyperparams Ds K J T A) (st : OnlinePIState Ds K J A)
    (e : ExperienceTuple Ds A) (terminated : Bool) :
    (onlinePIStep cfg st e terminated).step = st.step + 1 := by rfl

@[simp] theorem onlinePIStep_omega {Ds K J T : ℕ} {A : Type*} [Fintype A] [Nonempty A]
    [DecidableEq A] (cfg : OnlinePIHyperparams Ds K J T A) (st : OnlinePIState Ds K J A)
    (e : ExperienceTuple Ds A) (terminated : Bool) :
    (onlinePIStep cfg st e terminated).omega =
      radamParamUpdate cfg.geom cfg.beta1 cfg.beta2 cfg.learningRate (st.step + 1) st.omega
        (onlinePIStep cfg st e terminated).momentum
        (onlinePIStep cfg st e terminated).secondMoment := by rfl

@[simp] theorem onlinePIStep_prevOmega {Ds K J T : ℕ} {A : Type*} [Fintype A] [Nonempty A]
    [DecidableEq A] (cfg : OnlinePIHyperparams Ds K J T A) (st : OnlinePIState Ds K J A)
    (e : ExperienceTuple Ds A) (terminated : Bool) :
    (onlinePIStep cfg st e terminated).prevOmega = st.omega := by rfl

@[simp] theorem onlinePIStep_momentum {Ds K J T : ℕ} {A : Type*} [Fintype A] [Nonempty A]
    [DecidableEq A] (cfg : OnlinePIHyperparams Ds K J T A) (st : OnlinePIState Ds K J A)
    (e : ExperienceTuple Ds A) (terminated : Bool) :
    (onlinePIStep cfg st e terminated).momentum =
      radamMomentumUpdate cfg.geom cfg.beta1 st.prevOmega st.omega st.momentum
        (gradRegularizedLoss cfg.rho st.omega st.qFun st.policy cfg.discount
          (cfg.sampler (updateBuffer cfg.bufferCapacity st.buffer e) e)) := by rfl

@[simp] theorem onlinePIStep_secondMoment {Ds K J T : ℕ} {A : Type*} [Fintype A] [Nonempty A]
    [DecidableEq A] (cfg : OnlinePIHyperparams Ds K J T A) (st : OnlinePIState Ds K J A)
    (e : ExperienceTuple Ds A) (terminated : Bool) :
    (onlinePIStep cfg st e terminated).secondMoment =
      radamSecondMomentUpdate cfg.geom cfg.beta2 st.omega st.secondMoment
        (gradRegularizedLoss cfg.rho st.omega st.qFun st.policy cfg.discount
          (cfg.sampler (updateBuffer cfg.bufferCapacity st.buffer e) e)) := by rfl

@[simp] theorem onlinePIStep_buffer {Ds K J T : ℕ} {A : Type*} [Fintype A] [Nonempty A]
    [DecidableEq A] (cfg : OnlinePIHyperparams Ds K J T A) (st : OnlinePIState Ds K J A)
    (e : ExperienceTuple Ds A) (terminated : Bool) :
    (onlinePIStep cfg st e terminated).buffer =
      updateBuffer cfg.bufferCapacity st.buffer e := by rfl

@[simp] theorem onlinePIStep_policy {Ds K J T : ℕ} {A : Type*} [Fintype A] [Nonempty A]
    [DecidableEq A] (cfg : OnlinePIHyperparams Ds K J T A) (st : OnlinePIState Ds K J A)
    (e : ExperienceTuple Ds A) (terminated : Bool) :
    (onlinePIStep cfg st e terminated).policy =
      greedyPolicyImprovement (onlinePIStep cfg st e terminated).omega := by rfl

@[simp] theorem onlinePIStep_currentState_of_terminated {Ds K J T : ℕ} {A : Type*}
    [Fintype A] [Nonempty A] [DecidableEq A] (cfg : OnlinePIHyperparams Ds K J T A)
    (st : OnlinePIState Ds K J A) (e : ExperienceTuple Ds A) :
    (onlinePIStep cfg st e true).currentState = cfg.initialState := by rfl

@[simp] theorem onlinePIStep_currentState_of_not_terminated {Ds K J T : ℕ} {A : Type*}
    [Fintype A] [Nonempty A] [DecidableEq A] (cfg : OnlinePIHyperparams Ds K J T A)
    (st : OnlinePIState Ds K J A) (e : ExperienceTuple Ds A) :
    (onlinePIStep cfg st e false).currentState = e.nextState := by rfl

theorem onlinePIStep_policy_greedy {Ds K J T : ℕ} {A : Type*}
    [Fintype A] [Nonempty A] [DecidableEq A] (cfg : OnlinePIHyperparams Ds K J T A)
    (st : OnlinePIState Ds K J A) (e : ExperienceTuple Ds A) (terminated : Bool)
    (s : StateVec Ds) (a : A) :
    (onlinePIStep cfg st e terminated).qFun (s, a) ≤
      (onlinePIStep cfg st e terminated).qFun
        (s, (onlinePIStep cfg st e terminated).policy s) :=
  evalSGMM_le_greedyPolicyImprovement (onlinePIStep cfg st e terminated).omega s a

/-- Multi-step rollout of Algorithm 1 over a stream of interaction tuples and termination flags. -/
noncomputable def onlinePIRollout {Ds K J T : ℕ} {A : Type*}
    [Fintype A] [Nonempty A] [DecidableEq A] (cfg : OnlinePIHyperparams Ds K J T A)
    (Ω₀ : SGMMParams Ds K J A) (μ₀ : Policy (StateVec Ds) A)
    (stream : ℕ → ExperienceTuple Ds A × Bool) : ℕ → OnlinePIState Ds K J A
  | 0 => initOnlinePIState Ω₀ μ₀ cfg.initialState
  | n + 1 => onlinePIStep cfg (onlinePIRollout cfg Ω₀ μ₀ stream n) (stream n).1 (stream n).2

@[simp] theorem onlinePIRollout_zero {Ds K J T : ℕ} {A : Type*}
    [Fintype A] [Nonempty A] [DecidableEq A] (cfg : OnlinePIHyperparams Ds K J T A)
    (Ω₀ : SGMMParams Ds K J A) (μ₀ : Policy (StateVec Ds) A)
    (stream : ℕ → ExperienceTuple Ds A × Bool) :
    onlinePIRollout cfg Ω₀ μ₀ stream 0 = initOnlinePIState Ω₀ μ₀ cfg.initialState := by rfl

@[simp] theorem onlinePIRollout_succ {Ds K J T : ℕ} {A : Type*}
    [Fintype A] [Nonempty A] [DecidableEq A] (cfg : OnlinePIHyperparams Ds K J T A)
    (Ω₀ : SGMMParams Ds K J A) (μ₀ : Policy (StateVec Ds) A)
    (stream : ℕ → ExperienceTuple Ds A × Bool) (n : ℕ) :
    onlinePIRollout cfg Ω₀ μ₀ stream (n + 1) =
      onlinePIStep cfg (onlinePIRollout cfg Ω₀ μ₀ stream n) (stream n).1 (stream n).2 := by rfl

@[simp] theorem onlinePIRollout_step {Ds K J T : ℕ} {A : Type*}
    [Fintype A] [Nonempty A] [DecidableEq A] (cfg : OnlinePIHyperparams Ds K J T A)
    (Ω₀ : SGMMParams Ds K J A) (μ₀ : Policy (StateVec Ds) A)
    (stream : ℕ → ExperienceTuple Ds A × Bool) (n : ℕ) :
    (onlinePIRollout cfg Ω₀ μ₀ stream n).step = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [onlinePIRollout_succ, onlinePIStep_step, ih]

theorem onlinePIRollout_qFun_mem_sgmmFullClass {Ds K J T : ℕ} {A : Type*}
    [Fintype A] [Nonempty A] [DecidableEq A] (cfg : OnlinePIHyperparams Ds K J T A)
    (Ω₀ : SGMMParams Ds K J A) (μ₀ : Policy (StateVec Ds) A)
    (stream : ℕ → ExperienceTuple Ds A × Bool) (n : ℕ) :
    (onlinePIRollout cfg Ω₀ μ₀ stream n).qFun ∈ sgmmFullClass Ds K J A :=
  (onlinePIRollout cfg Ω₀ μ₀ stream n).qFun_mem_sgmmFullClass

theorem onlinePIRollout_buffer_length_le {Ds K J T : ℕ} {A : Type*}
    [Fintype A] [Nonempty A] [DecidableEq A] (cfg : OnlinePIHyperparams Ds K J T A)
    (Ω₀ : SGMMParams Ds K J A) (μ₀ : Policy (StateVec Ds) A)
    (stream : ℕ → ExperienceTuple Ds A × Bool) (n : ℕ) :
    (onlinePIRollout cfg Ω₀ μ₀ stream n).buffer.length ≤ cfg.bufferCapacity := by
  cases n with
  | zero => simp only [onlinePIRollout_zero, initOnlinePIState_buffer, List.length_nil, Nat.zero_le]
  | succ n => exact length_updateBuffer_le_capacity cfg.bufferCapacity _ _

theorem onlinePIRollout_secondMoment_nonneg {Ds K J T : ℕ} {A : Type*}
    [Fintype A] [Nonempty A] [DecidableEq A] (cfg : OnlinePIHyperparams Ds K J T A)
    (hβ₂₀ : 0 ≤ cfg.beta2) (hβ₂₁ : cfg.beta2 ≤ 1)
    (Ω₀ : SGMMParams Ds K J A) (μ₀ : Policy (StateVec Ds) A)
    (stream : ℕ → ExperienceTuple Ds A × Bool) (n : ℕ) :
    0 ≤ (onlinePIRollout cfg Ω₀ μ₀ stream n).secondMoment := by
  induction n with
  | zero => simp only [onlinePIRollout_zero, initOnlinePIState_secondMoment, le_refl]
  | succ n ih => exact radamSecondMomentUpdate_nonneg cfg.geom hβ₂₀ hβ₂₁ _ ih _

theorem onlinePIRollout_policy_greedy {Ds K J T : ℕ} {A : Type*}
    [Fintype A] [Nonempty A] [DecidableEq A] (cfg : OnlinePIHyperparams Ds K J T A)
    (Ω₀ : SGMMParams Ds K J A) (μ₀ : Policy (StateVec Ds) A)
    (stream : ℕ → ExperienceTuple Ds A × Bool) (n : ℕ) (s : StateVec Ds) (a : A) :
    (onlinePIRollout cfg Ω₀ μ₀ stream (n + 1)).qFun (s, a) ≤
      (onlinePIRollout cfg Ω₀ μ₀ stream (n + 1)).qFun
        (s, (onlinePIRollout cfg Ω₀ μ₀ stream (n + 1)).policy s) :=
  onlinePIStep_policy_greedy cfg (onlinePIRollout cfg Ω₀ μ₀ stream n)
    (stream n).1 (stream n).2 s a

/-! ### Section IV: Active-Gaussian Parameter Reduction and Control Benchmarks -/

theorem gmmLearnableParamCount_mono {Ds K₁ K₂ Na : ℕ} (hK : K₁ ≤ K₂) :
    gmmLearnableParamCount Ds K₁ Na ≤ gmmLearnableParamCount Ds K₂ Na := by
  rw [gmmLearnableParamCount_def, gmmLearnableParamCount_def]
  exact Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_right Na hK) (Nat.mul_le_mul_left Ds hK))
    (Nat.mul_le_mul_right (Ds * (Ds + 1) / 2) hK)

theorem gmmLearnableParamCount_activeGaussians_le {Ds K J : ℕ} {A : Type*}
    (Ω : SGMMParams Ds K J A) (Na : ℕ) :
    gmmLearnableParamCount Ds (activeGaussiansFinset Ω).card Na ≤
      gmmLearnableParamCount Ds K Na := by
  refine gmmLearnableParamCount_mono ?_
  simpa only [Fintype.card_fin] using Finset.card_le_univ (activeGaussiansFinset Ω)

/-! #### Acrobot Benchmark Specification and Parameter Comparison -/

/-- State dimension $D_s = 4$ of the Acrobot benchmark. -/
abbrev acrobotStateDim : ℕ := 4
/-- Action-space cardinality $N_a = 3$ of the Acrobot benchmark. -/
abbrev acrobotActionCard : ℕ := 3
/-- Discrete action space $\mathfrak{A} = \mathrm{Fin}\,3$ of the Acrobot benchmark. -/
abbrev AcrobotAction : Type := Fin 3
/-- Episode horizon ($500$ steps) of the Acrobot benchmark. -/
def acrobotEpisodeHorizon : ℕ := 500
/-- Experience buffer capacity $B = 10^4$ used for the Acrobot benchmark. -/
def acrobotBufferCapacity : ℕ := 10000
/-- Minibatch size $T = 64$ used for the Acrobot benchmark. -/
def acrobotMinibatchSize : ℕ := 64
/-- Number of Hadamard factors $J = 3$ used for the Acrobot benchmark. -/
abbrev acrobotHadamardFactors : ℕ := 3
/-- R-Adam learning rate $\gamma = 10^{-4}$ used for the Acrobot benchmark. -/
noncomputable def acrobotLearningRate : ℝ := 1e-4

/-- Acrobot reward function: $0$ upon reaching the upright goal region and $-1$ otherwise. -/
def acrobotReward (isGoal : StateVec 4 → Prop) [DecidablePred isGoal]
    (s : StateVec 4) (_a : AcrobotAction) : ℝ :=
  if isGoal s then 0 else -1

theorem acrobotReward_def (isGoal : StateVec 4 → Prop) [DecidablePred isGoal]
    (s : StateVec 4) (a : AcrobotAction) :
    acrobotReward isGoal s a = if isGoal s then 0 else -1 := by rfl

theorem acrobotReward_eq_zero_or_neg_one (isGoal : StateVec 4 → Prop) [DecidablePred isGoal]
    (s : StateVec 4) (a : AcrobotAction) :
    acrobotReward isGoal s a = 0 ∨ acrobotReward isGoal s a = -1 := by
  rw [acrobotReward_def]; split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem acrobotReward_nonpos (isGoal : StateVec 4 → Prop) [DecidablePred isGoal]
    (s : StateVec 4) (a : AcrobotAction) : acrobotReward isGoal s a ≤ 0 := by
  rw [acrobotReward_def]; split_ifs <;> norm_num

@[simp] theorem acrobotReward_eq_zero_iff (isGoal : StateVec 4 → Prop) [DecidablePred isGoal]
    (s : StateVec 4) (a : AcrobotAction) :
    acrobotReward isGoal s a = 0 ↔ isGoal s := by
  rw [acrobotReward_def]; split_ifs with h <;> simp [h]

theorem acrobot_gmmParamCount_K50 :
    gmmLearnableParamCount acrobotStateDim 50 acrobotActionCard = 850 := by
  rw [gmmLearnableParamCount_def]; decide

theorem acrobot_gmmParamCount_K500 :
    gmmLearnableParamCount acrobotStateDim 500 acrobotActionCard = 8500 := by
  rw [gmmLearnableParamCount_def]; decide

theorem acrobot_sgmmParamCount_K500 :
    sgmmLearnableParamCount acrobotStateDim 500 acrobotHadamardFactors acrobotActionCard =
      11500 := by
  rw [sgmmLearnableParamCount_def]; decide

theorem acrobot_dqnParamCount :
    twoLayerMLPParamCount acrobotStateDim 512 512 acrobotActionCard = 266755 := by
  rw [twoLayerMLPParamCount_def]; decide

theorem acrobot_sgmm_lt_dqn_params :
    sgmmLearnableParamCount acrobotStateDim 500 acrobotHadamardFactors acrobotActionCard <
      twoLayerMLPParamCount acrobotStateDim 512 512 acrobotActionCard := by
  rw [sgmmLearnableParamCount_def, twoLayerMLPParamCount_def]; decide

/-! #### Lunar Lander Benchmark Specification and Parameter Comparison -/

/-- State dimension $D_s = 8$ of the Lunar Lander benchmark. -/
abbrev lunarLanderStateDim : ℕ := 8
/-- Action-space cardinality $N_a = 4$ of the Lunar Lander benchmark. -/
abbrev lunarLanderActionCard : ℕ := 4
/-- Discrete action space $\mathfrak{A} = \mathrm{Fin}\,4$ of the Lunar Lander benchmark. -/
abbrev LunarLanderAction : Type := Fin 4
/-- Episode horizon ($1000$ steps) of the Lunar Lander benchmark. -/
def lunarLanderEpisodeHorizon : ℕ := 1000
/-- Experience buffer capacity $B = 10^5$ used for the Lunar Lander benchmark. -/
def lunarLanderBufferCapacity : ℕ := 100000
/-- Minibatch size $T = 64$ used for the Lunar Lander benchmark. -/
def lunarLanderMinibatchSize : ℕ := 64
/-- Number of Hadamard factors $J = 3$ used for the Lunar Lander benchmark. -/
def lunarLanderHadamardFactors : ℕ := 3
/-- R-Adam learning rate $\gamma = 10^{-4}$ used for the Lunar Lander benchmark. -/
noncomputable def lunarLanderLearningRate : ℝ := 1e-4
/-- Initial Gaussian component count $K = 500$ used for the Lunar Lander benchmark. -/
def lunarLanderInitialGaussians : ℕ := 500
/-- Sparsity regularization weight $\rho = 0.05$ used for the Lunar Lander benchmark. -/
noncomputable def lunarLanderSparsityRho : ℝ := 0.05

/-- Projection $\mathbb{R}^8 \to \mathbb{R}^2$ extracting spatial coordinates $(s_1, s_2)$. -/
def lunarPositionProj (s : StateVec 8) : StateVec 2 :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ s.ofLp ⟨i.val, by omega⟩)

@[simp] theorem lunarPositionProj_apply (s : StateVec 8) (i : Fin 2) :
    (lunarPositionProj s).ofLp i = s.ofLp ⟨i.val, by omega⟩ := by rfl

theorem lunarDenseActionGaussianPairs :
    lunarLanderActionCard * lunarLanderInitialGaussians = 2000 := by rfl

theorem lunar_gmmParamCount_K500 :
    gmmLearnableParamCount lunarLanderStateDim 500 lunarLanderActionCard = 24000 := by
  rw [gmmLearnableParamCount_def]; decide

theorem lunar_sgmmParamCount_K500 :
    sgmmLearnableParamCount lunarLanderStateDim 500 lunarLanderHadamardFactors
      lunarLanderActionCard = 28000 := by
  rw [sgmmLearnableParamCount_def]; decide

theorem lunar_dqnParamCount :
    twoLayerMLPParamCount lunarLanderStateDim 512 512 lunarLanderActionCard = 269316 := by
  rw [twoLayerMLPParamCount_def]; decide

theorem lunar_sgmm_lt_dqn_params :
    sgmmLearnableParamCount lunarLanderStateDim 500 lunarLanderHadamardFactors
      lunarLanderActionCard <
      twoLayerMLPParamCount lunarLanderStateDim 512 512 lunarLanderActionCard := by
  rw [sgmmLearnableParamCount_def, twoLayerMLPParamCount_def]; decide

/-! #### Non-Vacuity Witness for the Online PI Rollout -/

/-- Non-vacuity witness for `onlinePIRollout` on Acrobot dimensions ($D_s = 4, K = 2, J = 3,
T = 4, \mathfrak{A} = \mathrm{Fin}\,3$) using `canonicalSGMMRiemannianStructure` and
`sampleWithLatest`, exhibiting strictly positive R-Adam second moment $\sigma_1 > 0$ and a valid
minibatch sample containing the latest incoming tuple after one step. -/
theorem exists_onlinePIRollout_nonvacuous :
    ∃ (cfg : OnlinePIHyperparams acrobotStateDim 2 acrobotHadamardFactors 4 AcrobotAction)
      (Ω₀ : SGMMParams acrobotStateDim 2 acrobotHadamardFactors AcrobotAction)
      (μ₀ : Policy (StateVec acrobotStateDim) AcrobotAction)
      (stream : ℕ → ExperienceTuple acrobotStateDim AcrobotAction × Bool),
      cfg.geom = canonicalSGMMRiemannianStructure acrobotStateDim 2
        acrobotHadamardFactors AcrobotAction ∧
      0 < cfg.bufferCapacity ∧ (0 ≤ cfg.discount ∧ cfg.discount < 1) ∧ 0 < cfg.rho ∧
      (0 < cfg.beta1 ∧ cfg.beta1 < 1) ∧ (0 < cfg.beta2 ∧ cfg.beta2 < 1) ∧ 0 < cfg.learningRate ∧
      0 < (onlinePIRollout cfg Ω₀ μ₀ stream 1).secondMoment ∧
      IsValidMinibatchSample (onlinePIRollout cfg Ω₀ μ₀ stream 1).buffer
        (cfg.sampler (onlinePIRollout cfg Ω₀ μ₀ stream 1).buffer (stream 0).1) ∧
      IncludesLatestTuple (stream 0).1
        (cfg.sampler (onlinePIRollout cfg Ω₀ μ₀ stream 1).buffer (stream 0).1) := by
  let e₀ : ExperienceTuple acrobotStateDim AcrobotAction :=
    { state := 0, action := 0, reward := 0, nextState := 0 }
  let Ω₀ : SGMMParams acrobotStateDim 2 acrobotHadamardFactors AcrobotAction :=
    { upsilon := fun _ _ _ ↦ 1, means := fun _ ↦ 0, covs := fun _ ↦ PDMatrix.one acrobotStateDim }
  let μ₀ : Policy (StateVec acrobotStateDim) AcrobotAction := fun _ ↦ 0
  let cfg : OnlinePIHyperparams acrobotStateDim 2 acrobotHadamardFactors 4 AcrobotAction :=
    { geom := canonicalSGMMRiemannianStructure acrobotStateDim 2
        acrobotHadamardFactors AcrobotAction
      bufferCapacity := acrobotBufferCapacity, discount := 0.9, rho := 0.05,
      beta1 := 0.9, beta2 := 0.999, learningRate := acrobotLearningRate, initialState := 0,
      sampler := fun buf e ↦ sampleWithLatest (by decide : 0 < 4) buf e (fun _ ↦ 0) }
  let stream : ℕ → ExperienceTuple acrobotStateDim AcrobotAction × Bool := fun _ ↦ (e₀, false)
  have hB : 0 < cfg.bufferCapacity := by decide
  have hsample :=
    isValidMinibatchSample_sampleWithLatest_updateBuffer (by decide : 0 < 4) hB [] e₀ (fun _ ↦ 0)
  refine ⟨cfg, Ω₀, μ₀, stream, rfl, hB, ?_, ?_, ?_, ?_, ?_, ?_, hsample.1, hsample.2⟩
  · norm_num [cfg]
  · norm_num [cfg]
  · norm_num [cfg]
  · norm_num [cfg]
  · norm_num [cfg, acrobotLearningRate]
  · let st₀ := initOnlinePIState Ω₀ μ₀ cfg.initialState
    let buf₁ := updateBuffer cfg.bufferCapacity [] e₀
    let D₀ := sampleWithLatest (by decide : 0 < 4) buf₁ e₀ (fun _ ↦ 0)
    let gradL := gradRegularizedLoss cfg.rho Ω₀ st₀.qFun μ₀ cfg.discount D₀
    have hgrad_ne : gradL ≠ 0 := by
      intro hzero
      have hentry : gradL.dUpsilon 0 0 0 = 0 := by
        simpa using congrFun (congrFun (congrFun (congrArg SGMMTangent.dUpsilon hzero) 0) 0) 0
      have hbuf : buf₁ = [e₀] :=
        updateBuffer_of_length_lt (by simp [cfg, acrobotBufferCapacity]) e₀
      have hD : ∀ t : Fin 4, D₀ t = e₀ := by
        intro t; dsimp only [D₀]; rw [sampleWithLatest_def]; split_ifs with h0 hlt
        · rfl
        · simp [hbuf] at hlt; simp [hbuf]
        · rfl
      have hq : st₀.qFun (0, 0) = 2 := by
        rw [OnlinePIState.qFun_apply, initOnlinePIState_omega, evalSGMM_def]
        simp only [Ω₀, acrobotHadamardFactors, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, one_pow, gaussianComponent_self, mul_one, Finset.sum_const,
          nsmul_eq_mul]
        norm_num
      have htd : tdErrorSample Ω₀ st₀.qFun μ₀ cfg.discount e₀ = 0.2 := by
        rw [tdErrorSample_def]
        have hq0 : evalSGMM Ω₀ e₀.state e₀.action = 2 := hq
        have hq1 : st₀.qFun (e₀.nextState, μ₀ e₀.nextState) = 2 := hq
        rw [hq0, hq1]; norm_num [e₀, cfg]
      have hemp :
          (gradEmpiricalLoss Ω₀ st₀.qFun μ₀ cfg.discount D₀).dUpsilon 0 0 0 = 0.4 := by
        rw [gradEmpiricalLoss_dUpsilon]; simp_rw [hD]
        simp only [e₀, ↓reduceIte, htd, Ω₀, Finset.prod_const_one, gaussianComponent_self,
          mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num
      have hreg : (gradRegularizer cfg.rho Ω₀).dUpsilon 0 0 0 = 0.1 := by
        rw [gradRegularizer_dUpsilon, Matrix.smul_apply, smul_eq_mul]; norm_num [cfg, Ω₀]
      have hsum : gradL.dUpsilon 0 0 0 = 0.5 := by
        dsimp only [gradL]
        rw [gradRegularizedLoss_eq_add, SGMMTangent.add_dUpsilon, Pi.add_apply, Matrix.add_apply,
          hemp, hreg]
        norm_num
      linarith
    exact radamSecondMomentUpdate_pos_of_grad_ne_zero cfg.geom
      (by norm_num [cfg]) (by norm_num [cfg]) Ω₀ le_rfl hgrad_ne

end Papers.arxiv_2509_14585
