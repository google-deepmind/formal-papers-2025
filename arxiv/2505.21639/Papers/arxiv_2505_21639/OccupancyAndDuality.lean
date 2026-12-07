module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauricio Junca, Esteban Leiva,
   "Apprenticeship learning with prior beliefs using inverse optimization", arXiv:2505.21639
   (v2), https://arxiv.org/abs/2505.21639, DOI: https://doi.org/10.1007/s10994-026-07019-9.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_21639.Defs

/-!
# Occupancy-Measure Bijection and MDP Linear-Programming Duality

This module formalizes Proposition 1 (`prop:puterman`), the primal-dual MDP linear programs
(`eq:MDP-P`, `eq:MDP-D`), Proposition 2 (`prop:complementaryslackness`), strict-positivity dual
uniqueness, and policy-evaluation slack orthogonality for Mauricio Junca and Esteban Leiva,
*"Apprenticeship learning with prior beliefs using inverse optimization"* (`arXiv:2505.21639v2`).

## Main declarations

* `Papers.«arxiv-2505.21639».mdpFlowMatrix_mulVec_apply`, `mdpNormFlowMatrix_mulVec_apply`,
  `transpose_mdpNormFlowMatrix_mulVec_apply`, `mem_occupancyPolyhedron_iff_isMdpCostOccupancyFlow`,
  `isProbDist_of_mem_occupancyPolyhedron`, `isCompact_occupancyPolyhedron`,
  `convex_occupancyPolyhedron`, `inducedPolicy_apply_of_mem_occupancyPolyhedron`,
  `isStochasticMatrix_inducedPolicy`: flow-matrix formulas, simplex containment, compactness and
  convexity of $\mathcal{F}$, and row-stochasticity of induced policies $\pi_\mu$.
* `Papers.«arxiv-2505.21639».occupancyMeasure_eq_inv_mulVec_mul`,
  `occupancyMeasure_mem_occupancyPolyhedron`, `occupancyMeasure_inducedPolicy`,
  `occupancyPolyhedron_eq_image_occupancyMeasure`,
  `expectedDiscountedCost_eq_dotProduct_occupancyMeasure`,
  `optExpectedDiscountedCost_eq_dotProduct_optNormValueFun`,
  `isOptimalPolicy_iff_isMdpPrimalOptimal_occupancyMeasure`, `exists_isOptimalPolicy`:
  Proposition 1 (`prop:puterman`) and discounted cost evaluation.
* `Papers.«arxiv-2505.21639».isMdpDualFeasible_iff_isMdpSubharmonic`,
  `isMdpDualFeasible_optNormValueFun`, `isMdpPrimalOptimal_iff_exists_dual_compSlack`,
  `isMdpPrimalOptimal_occupancyMeasure_iff`,
  `eq_optNormValueFun_of_isMdpDualFeasible_of_compSlack`, `isMdpDualOptimal_iff_eq_optNormValueFun`,
  `normValueFun_bellman_slack`, `dotProduct_slack_normValueFun_inducedPolicy_eq_zero`:
  Proposition 2 (`prop:complementaryslackness`), dual uniqueness under $\nu_0 > 0$, and Bellman
  slack orthogonality.

## Source correspondence

* `main.tex` lines 141–168: occupancy measures, flow matrices, Proposition 1 (`prop:puterman`),
  and primal/dual MDP linear programs (`eq:MDP-P`, `eq:MDP-D`).
* `main.tex` lines 214–217: Proposition 2 (`prop:complementaryslackness`).
* `main.tex` lines 301–306, 502–507: dual uniqueness and policy-evaluation slack orthogonality.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_21639

open MeasureTheory ProbabilityTheory Matrix

section FlowMatrixAndPolyhedron

variable {S A : Type*}

/-- Action of $\bm{T}_\gamma^\top$ on $u : S \to \mathbb{R}$:
$(\bm{T}_\gamma^\top u)(s, a) = (u(s) - \gamma \sum_{s'} P(s' \mid s, a)\,u(s')) / (1 - \gamma)$. -/
theorem transpose_mdpNormFlowMatrix_mulVec_apply [Fintype S] (P : S → A → S → ℝ) (γ : ℝ)
    (u : S → ℝ) (s : S) (a : A) :
    ((mdpNormFlowMatrix P γ)ᵀ *ᵥ u) (s, a) = (u s - γ * ∑ s' : S, P s a s' * u s') / (1 - γ) := by
  classical
  simp only [mulVec, dotProduct, transpose_apply, mdpNormFlowMatrix_apply]
  calc
    ∑ s' : S, ((if s' = s then (1 : ℝ) else 0) - γ * P s a s') / (1 - γ) * u s'
      = (∑ s' : S, ((if s' = s then (1 : ℝ) else 0) * u s' - γ * (P s a s' * u s'))) /
          (1 - γ) := by rw [Finset.sum_div]; exact Finset.sum_congr rfl fun s' _ ↦ by ring
    _ = (u s - γ * ∑ s' : S, P s a s' * u s') / (1 - γ) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; congr 2
        rw [Finset.sum_eq_single s]
        · simp
        · intro s' _ hs'; simp [hs']
        · intro h; exact absurd (Finset.mem_univ s) h

/-- Marginal-conditional factorization $\bigl(\sum_{a'} \mu(x, a')\bigr)\,\pi_\mu(a \mid x) =
\mu(x, a)$ for any nonnegative $\mu : S \times A \to \mathbb{R}$. -/
theorem mul_inducedPolicy_apply [Fintype A] {μ : S × A → ℝ} (hμ : ∀ sa, 0 ≤ μ sa) (x : S) (a : A) :
    (∑ a' : A, μ (x, a')) * inducedPolicy μ x a = μ (x, a) := by
  rw [inducedPolicy_apply]; split_ifs with h0
  · rw [h0, zero_mul]
    exact le_antisymm (hμ (x, a))
      ((Finset.single_le_sum (fun a' _ ↦ hμ (x, a')) (Finset.mem_univ a)).trans_eq h0)
  · exact mul_div_cancel₀ _ h0

/-- For any nonnegative $\mu : S \times A \to \mathbb{R}$ on a nonempty action space $A$, the
induced policy $\pi_\mu$ is row-stochastic. -/
theorem isStochasticMatrix_inducedPolicy [Fintype A] [Nonempty A] {μ : S × A → ℝ}
    (hμ : ∀ sa, 0 ≤ μ sa) : IsStochasticMatrix (inducedPolicy μ) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun x a ↦ ?_, fun x ↦ ?_⟩
  · rw [inducedPolicy_apply]; split_ifs with h0
    · positivity
    · exact div_nonneg (hμ (x, a)) (Finset.sum_nonneg fun a' _ ↦ hμ (x, a'))
  · simp only [inducedPolicy_apply]
    by_cases h0 : ∑ a' : A, μ (x, a') = 0
    · simp [h0, Fintype.card_ne_zero]
    · simp only [h0, ↓reduceIte, ← Finset.sum_div, div_self h0]

/-- Compactness of the finite-dimensional probability simplex `{p : X → ℝ | IsProbDist p}`. -/
theorem isCompact_setOf_isProbDist {X : Type*} [Fintype X] :
    IsCompact {p : X → ℝ | IsProbDist p} := by
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : X → ℝ) 1) ?_ fun p hp ↦ ?_
  · have hsum : Continuous (fun p : X → ℝ ↦ ∑ x : X, p x) := by fun_prop
    have heq : {p : X → ℝ | IsProbDist p} =
        (⋂ x : X, {p : X → ℝ | 0 ≤ p x}) ∩ {p : X → ℝ | ∑ x : X, p x = 1} := by
      ext p; simp [isProbDist_iff]
    rw [heq]
    exact (isClosed_iInter fun x ↦ isClosed_le continuous_const (continuous_apply x)).inter
      (isClosed_eq hsum continuous_const)
  · rw [Metric.mem_closedBall, dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hp.nonneg x)]; exact hp.le_one x

variable [Fintype S] [Fintype A]

/-- Action of the state-incidence matrix $\bm{B}$: $(\bm{B}\mu)(s') = \sum_{a \in A} \mu(s', a)$. -/
theorem mdpSourceMatrix_mulVec_apply (μ : S × A → ℝ) (s' : S) :
    (mdpSourceMatrix *ᵥ μ) s' = ∑ a : A, μ (s', a) := by
  classical
  simp only [mulVec, dotProduct, mdpSourceMatrix_apply, ite_mul, one_mul, zero_mul]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single s']
  · simp
  · intro x _ hx; simp [hx.symm]
  · intro h; exact absurd (Finset.mem_univ s') h

/-- Action of $\bm{P}$: $(\bm{P}\mu)(s') = \sum_{s, a} P(s' \mid s, a)\,\mu(s, a)$. -/
theorem mdpTransMatrix_mulVec_apply (P : S → A → S → ℝ) (μ : S × A → ℝ) (s' : S) :
    (mdpTransMatrix P *ᵥ μ) s' = ∑ s : S, ∑ a : A, P s a s' * μ (s, a) := by
  simp only [mulVec, dotProduct, mdpTransMatrix_apply]; rw [Fintype.sum_prod_type]

/-- Action of the unnormalized Bellman flow matrix $\bm{T} = \bm{B} - \gamma \bm{P}$ on $\mu$. -/
theorem mdpFlowMatrix_mulVec_apply (P : S → A → S → ℝ) (γ : ℝ) (μ : S × A → ℝ) (s' : S) :
    (mdpFlowMatrix P γ *ᵥ μ) s' =
      (∑ a : A, μ (s', a)) - γ * ∑ s : S, ∑ a : A, P s a s' * μ (s, a) := by
  rw [mdpFlowMatrix_def, sub_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    mdpSourceMatrix_mulVec_apply, mdpTransMatrix_mulVec_apply]

/-- Action of the normalized Bellman flow matrix $\bm{T}_\gamma = \frac{1}{1-\gamma}\bm{T}$. -/
theorem mdpNormFlowMatrix_mulVec_apply (P : S → A → S → ℝ) (γ : ℝ) (μ : S × A → ℝ) (s' : S) :
    (mdpNormFlowMatrix P γ *ᵥ μ) s' =
      ((∑ a : A, μ (s', a)) - γ * ∑ s : S, ∑ a : A, P s a s' * μ (s, a)) / (1 - γ) := by
  rw [mdpNormFlowMatrix_def, smul_mulVec, Pi.smul_apply, smul_eq_mul,
    mdpFlowMatrix_mulVec_apply, one_div_mul_eq_div]

/-- Adjoint identity $\langle \mu, \bm{T}_\gamma^\top u \rangle = \langle \nu_0, u \rangle$ for
$\mu \in \mathcal{F}$. -/
theorem dotProduct_transpose_mdpNormFlowMatrix_mulVec {P : S → A → S → ℝ} {ν₀ : S → ℝ} {γ : ℝ}
    {μ : S × A → ℝ} (hμ : μ ∈ occupancyPolyhedron P ν₀ γ) (u : S → ℝ) :
    μ ⬝ᵥ ((mdpNormFlowMatrix P γ)ᵀ *ᵥ u) = ν₀ ⬝ᵥ u := by
  rw [dotProduct_mulVec, vecMul_transpose, (mem_occupancyPolyhedron_iff.mp hμ).1]

/-- For $\mu \in \mathcal{F}$, $\langle \mu, c - \bm{T}_\gamma^\top u \rangle =
\langle \mu, c \rangle - \langle \nu_0, u \rangle$. -/
theorem dotProduct_slack_eq_sub {P : S → A → S → ℝ} {ν₀ : S → ℝ} {γ : ℝ} {μ : S × A → ℝ}
    (hμ : μ ∈ occupancyPolyhedron P ν₀ γ) (c : S × A → ℝ) (u : S → ℝ) :
    μ ⬝ᵥ (c - (mdpNormFlowMatrix P γ)ᵀ *ᵥ u) = μ ⬝ᵥ c - ν₀ ⬝ᵥ u := by
  rw [dotProduct_sub, dotProduct_transpose_mdpNormFlowMatrix_mulVec hμ u]

/-- Equivalence between `μ ∈ occupancyPolyhedron P ν₀ γ` and
`ProbabilityTheory.IsMdpCostOccupancyFlow P γ ((1 - γ) • ν₀) μ` when $\gamma < 1$. -/
theorem mem_occupancyPolyhedron_iff_isMdpCostOccupancyFlow {P : S → A → S → ℝ} {ν₀ : S → ℝ}
    {γ : ℝ} (hγ₁ : γ < 1) {μ : S × A → ℝ} :
    μ ∈ occupancyPolyhedron P ν₀ γ ↔ IsMdpCostOccupancyFlow P γ ((1 - γ) • ν₀) μ := by
  have h1γ : 1 - γ ≠ 0 := (sub_pos.mpr hγ₁).ne'
  have hcomm :
      (∑ s : S, ∑ a : A, P s a · * μ (s, a)) = fun s' ↦ ∑ s : S, ∑ a : A, μ (s, a) * P s a s' :=
    funext fun s' ↦ Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
  rw [mem_occupancyPolyhedron_iff, isMdpCostOccupancyFlow_iff]
  constructor
  · rintro ⟨hflow, hnn⟩
    refine ⟨fun s a ↦ hnn (s, a), fun s' ↦ ?_⟩
    have hs' := congr_fun hflow s'
    rw [mdpNormFlowMatrix_mulVec_apply, div_eq_iff h1γ, congr_fun hcomm s'] at hs'
    simp only [Pi.smul_apply, smul_eq_mul]; linarith
  · rintro ⟨hnn, hflow⟩
    refine ⟨funext fun s' ↦ ?_, fun sa ↦ hnn sa.1 sa.2⟩
    have hs' := hflow s'
    simp only [Pi.smul_apply, smul_eq_mul] at hs'
    rw [mdpNormFlowMatrix_mulVec_apply, div_eq_iff h1γ, congr_fun hcomm s']; linarith

/-- Every $\mu \in \mathcal{F}$ is automatically a probability distribution on $S \times A$. -/
theorem isProbDist_of_mem_occupancyPolyhedron {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {ν₀ : S → ℝ} (hν₀ : IsProbDist ν₀) {γ : ℝ} (hγ₁ : γ < 1) {μ : S × A → ℝ}
    (hμ : μ ∈ occupancyPolyhedron P ν₀ γ) : IsProbDist μ := by
  have h1γ : 1 - γ ≠ 0 := (sub_pos.mpr hγ₁).ne'
  have hflow := (mem_occupancyPolyhedron_iff_isMdpCostOccupancyFlow hγ₁).mp hμ
  rw [isProbDist_iff]
  refine ⟨(mem_occupancyPolyhedron_iff.mp hμ).2, ?_⟩
  rw [Fintype.sum_prod_type, hflow.sum_eq_div_one_sub hP hγ₁.ne]
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hν₀.sum_eq_one, mul_one, div_self h1γ]

/-- Unit-mass identity $\sum_{(s,a)} \mu(s, a) = 1$ for every $\mu \in \mathcal{F}$. -/
theorem sum_eq_one_of_mem_occupancyPolyhedron {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {ν₀ : S → ℝ} (hν₀ : IsProbDist ν₀) {γ : ℝ} (hγ₁ : γ < 1) {μ : S × A → ℝ}
    (hμ : μ ∈ occupancyPolyhedron P ν₀ γ) : ∑ sa : S × A, μ sa = 1 :=
  (isProbDist_of_mem_occupancyPolyhedron hP hν₀ hγ₁ hμ).sum_eq_one

/-- Redundancy of `IsProbDist` in `IsMdpPrimalOptimal` (`eq:MDP-P`) on $\mathcal{F}$. -/
theorem isMdpPrimalOptimal_iff_mem_occupancyPolyhedron {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {ν₀ : S → ℝ} (hν₀ : IsProbDist ν₀) {γ : ℝ} (hγ₁ : γ < 1)
    {c μ : S × A → ℝ} :
    IsMdpPrimalOptimal P ν₀ γ c μ ↔
      μ ∈ occupancyPolyhedron P ν₀ γ ∧ ∀ μ' ∈ occupancyPolyhedron P ν₀ γ, μ ⬝ᵥ c ≤ μ' ⬝ᵥ c := by
  rw [isMdpPrimalOptimal_iff]
  refine ⟨fun ⟨_, hμ, h⟩ ↦ ⟨hμ, fun μ' hμ' ↦
      h μ' (isProbDist_of_mem_occupancyPolyhedron hP hν₀ hγ₁ hμ') hμ'⟩,
    fun ⟨hμ, h⟩ ↦ ⟨isProbDist_of_mem_occupancyPolyhedron hP hν₀ hγ₁ hμ, hμ,
      fun μ' _ hμ' ↦ h μ' hμ'⟩⟩

/-- Convexity of the occupancy polyhedron $\mathcal{F}$. -/
theorem convex_occupancyPolyhedron (P : S → A → S → ℝ) (ν₀ : S → ℝ) (γ : ℝ) :
    Convex ℝ (occupancyPolyhedron P ν₀ γ) := by
  rintro μ₁ hμ₁ μ₂ hμ₂ a b ha hb hab
  rw [mem_occupancyPolyhedron_iff] at hμ₁ hμ₂ ⊢
  refine ⟨?_, fun sa ↦ add_nonneg (mul_nonneg ha (hμ₁.2 sa)) (mul_nonneg hb (hμ₂.2 sa))⟩
  rw [mulVec_add, mulVec_smul, mulVec_smul, hμ₁.1, hμ₂.1, ← add_smul, hab, one_smul]

/-- Closedness of the occupancy polyhedron $\mathcal{F}$ in $\mathbb{R}^{S \times A}$. -/
theorem isClosed_occupancyPolyhedron (P : S → A → S → ℝ) (ν₀ : S → ℝ) (γ : ℝ) :
    IsClosed (occupancyPolyhedron P ν₀ γ) := by
  have hcont : Continuous (fun μ : S × A → ℝ ↦ mdpNormFlowMatrix P γ *ᵥ μ) := by
    change Continuous fun (μ : S × A → ℝ) s' ↦ ∑ sa, mdpNormFlowMatrix P γ s' sa * μ sa; fun_prop
  have heq : occupancyPolyhedron P ν₀ γ =
      {μ | mdpNormFlowMatrix P γ *ᵥ μ = ν₀} ∩ ⋂ sa : S × A, {μ | 0 ≤ μ sa} := by
    ext μ; simp [mem_occupancyPolyhedron_iff]
  rw [heq]
  exact (isClosed_eq hcont continuous_const).inter
    (isClosed_iInter fun sa ↦ isClosed_le continuous_const (continuous_apply sa))

/-- Compactness of the occupancy polyhedron $\mathcal{F}$. -/
theorem isCompact_occupancyPolyhedron {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {ν₀ : S → ℝ} (hν₀ : IsProbDist ν₀) {γ : ℝ} (hγ₁ : γ < 1) :
    IsCompact (occupancyPolyhedron P ν₀ γ) :=
  IsCompact.of_isClosed_subset isCompact_setOf_isProbDist (isClosed_occupancyPolyhedron P ν₀ γ)
    fun _ hμ ↦ isProbDist_of_mem_occupancyPolyhedron hP hν₀ hγ₁ hμ

/-- When $\nu_0 > 0$ and $\gamma \in (0, 1)$, every $\mu \in \mathcal{F}$ satisfies
$\sum_{a \in A} \mu(x, a) > 0$ at every $x \in S$. -/
theorem sum_pos_of_mem_occupancyPolyhedron {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {ν₀ : S → ℝ} (hν₀ : ∀ s, 0 < ν₀ s) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) {μ : S × A → ℝ}
    (hμ : μ ∈ occupancyPolyhedron P ν₀ γ) (x : S) : 0 < ∑ a : A, μ (x, a) := by
  have hflow := (mem_occupancyPolyhedron_iff_isMdpCostOccupancyFlow hγ₁).mp hμ
  have hx := hflow.flow_eq x
  simp only [Pi.smul_apply, smul_eq_mul] at hx
  have htrans_nn : 0 ≤ γ * ∑ s' : S, ∑ a : A, μ (s', a) * P s' a x :=
    mul_nonneg hγ₀.le (Finset.sum_nonneg fun s' _ ↦
      Finset.sum_nonneg fun a _ ↦ mul_nonneg (hflow.nonneg s' a) (hP.nonneg s' a x))
  have hpos : 0 < (1 - γ) * ν₀ x := mul_pos (sub_pos.mpr hγ₁) (hν₀ x)
  linarith

/-- Under $\nu_0 > 0$ and $\gamma \in (0, 1)$, $\pi_\mu(a \mid x) = \mu(x, a) / \sum_{a'} \mu(x,a')$
for every $\mu \in \mathcal{F}$ (`prop:puterman`, `main.tex` line 152). -/
theorem inducedPolicy_apply_of_mem_occupancyPolyhedron {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {ν₀ : S → ℝ} (hν₀ : ∀ s, 0 < ν₀ s) {γ : ℝ} (hγ₀ : 0 < γ)
    (hγ₁ : γ < 1) {μ : S × A → ℝ} (hμ : μ ∈ occupancyPolyhedron P ν₀ γ) (x : S) (a : A) :
    inducedPolicy μ x a = μ (x, a) / ∑ a' : A, μ (x, a') := by
  simp [inducedPolicy_apply, (sum_pos_of_mem_occupancyPolyhedron hP hν₀ hγ₀ hγ₁ hμ x).ne']

end FlowMatrixAndPolyhedron

section PutermanBijection

variable {S A : Type*} [Fintype S] [Fintype A]

/-- Closed-form matrix-resolvent formula for the normalized occupancy measure:
$\mu_\pi(s, a) = (1 - \gamma)\bigl((I - \gamma (P^\pi)^\top)^{-1} \nu_0\bigr)(s)\,\pi(s, a)$. -/
theorem occupancyMeasure_eq_inv_mulVec_mul [DecidableEq S] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (ν₀ : S → ℝ) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) (s : S) (a : A) :
    occupancyMeasure P ν₀ γ π (s, a) =
      (1 - γ) * (((1 - γ • (mdpPolicyTransitionMatrix P π)ᵀ)⁻¹ *ᵥ ν₀) s) * π s a := by
  have hM := isStochasticMatrix_mdpPolicyTransitionMatrix hP hπ
  rw [occupancyMeasure_apply]
  have hpull :
      (∑' t : ℕ, γ ^ t * ((((mdpPolicyTransitionMatrix P π)ᵀ ^ t) *ᵥ ν₀) s * π s a)) =
        (∑' t : ℕ, γ ^ t * (((mdpPolicyTransitionMatrix P π)ᵀ ^ t) *ᵥ ν₀) s) * π s a := by
    simp_rw [← mul_assoc]; exact tsum_mul_right
  rw [hpull, ← inv_one_sub_smul_transpose_mulVec_eq_tsum hM hγ₀.le hγ₁ ν₀ s, mul_assoc]

/-- Forward inclusion of Proposition 1 (`prop:puterman`, `main.tex` line 151): $\mu_\pi \in
\mathcal{F}$ for every $\pi \in \Pi_0$. -/
theorem occupancyMeasure_mem_occupancyPolyhedron [DecidableEq S] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {ν₀ : S → ℝ} (hν₀ : IsProbDist ν₀) {γ : ℝ} (hγ₀ : 0 < γ)
    (hγ₁ : γ < 1) {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) :
    occupancyMeasure P ν₀ γ π ∈ occupancyPolyhedron P ν₀ γ := by
  set M := mdpPolicyTransitionMatrix P π
  have hM : IsStochasticMatrix M := isStochasticMatrix_mdpPolicyTransitionMatrix hP hπ
  set ρ := (1 - γ • Mᵀ)⁻¹ *ᵥ ν₀
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_smul_transpose hM hγ₀.le hγ₁)
  have hres : (1 - γ • Mᵀ) *ᵥ ρ = ν₀ := by rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  rw [mem_occupancyPolyhedron_iff_isMdpCostOccupancyFlow hγ₁, isMdpCostOccupancyFlow_iff]
  refine ⟨fun s a ↦ ?_, fun s' ↦ ?_⟩
  · rw [occupancyMeasure_eq_inv_mulVec_mul hP ν₀ hγ₀ hγ₁ hπ s a]
    have hρ_nn : 0 ≤ ρ s := Finset.sum_nonneg fun u _ ↦
      mul_nonneg (inv_one_sub_smul_transpose_nonneg hM hγ₀.le hγ₁ s u) (hν₀.nonneg u)
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hγ₁.le) hρ_nn) (hπ.nonneg s a)
  · simp_rw [occupancyMeasure_eq_inv_mulVec_mul hP ν₀ hγ₀ hγ₁ hπ]
    have h1 : ∑ a : A, (1 - γ) * ρ s' * π s' a = (1 - γ) * ρ s' := by
      rw [← Finset.mul_sum, hπ.row_sum s', mul_one]
    have h2 : ∑ s : S, ∑ a : A, ((1 - γ) * ρ s * π s a) * P s a s' = (1 - γ) * (Mᵀ *ᵥ ρ) s' := by
      simp only [M, mulVec, dotProduct, transpose_apply, mdpPolicyTransitionMatrix_apply,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ring
    have hs' := congr_fun hres s'
    rw [sub_mulVec, one_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hs'
    simp only [Pi.smul_apply, smul_eq_mul]; rw [h1, h2, ← hs']; ring

/-- Every stationary Markov policy $\pi \in \Pi_0$ induces $\mu_\pi \in \Delta^{|S||A|}$. -/
theorem isProbDist_occupancyMeasure [DecidableEq S] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {ν₀ : S → ℝ} (hν₀ : IsProbDist ν₀) {γ : ℝ} (hγ₀ : 0 < γ)
    (hγ₁ : γ < 1) {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) :
    IsProbDist (occupancyMeasure P ν₀ γ π) :=
  isProbDist_of_mem_occupancyPolyhedron hP hν₀ hγ₁
    (occupancyMeasure_mem_occupancyPolyhedron hP hν₀ hγ₀ hγ₁ hπ)

/-- Reverse reconstruction of Proposition 1 (`prop:puterman`, `main.tex` lines 151–153):
$\mu_{\pi_\mu} = \mu$ for every $\mu \in \mathcal{F}$. -/
theorem occupancyMeasure_inducedPolicy [DecidableEq S] [Nonempty A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {ν₀ : S → ℝ} {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    {μ : S × A → ℝ} (hμ : μ ∈ occupancyPolyhedron P ν₀ γ) :
    occupancyMeasure P ν₀ γ (inducedPolicy μ) = μ := by
  have hμ_nn : ∀ sa, 0 ≤ μ sa := (mem_occupancyPolyhedron_iff.mp hμ).2
  have hπ : IsStochasticMatrix (inducedPolicy μ) := isStochasticMatrix_inducedPolicy hμ_nn
  set M := mdpPolicyTransitionMatrix P (inducedPolicy μ)
  have hM : IsStochasticMatrix M := isStochasticMatrix_mdpPolicyTransitionMatrix hP hπ
  set m : S → ℝ := fun x ↦ ∑ a : A, μ (x, a)
  have hflow := (mem_occupancyPolyhedron_iff_isMdpCostOccupancyFlow hγ₁).mp hμ
  have hm_eq : (1 - γ • Mᵀ) *ᵥ m = (1 - γ) • ν₀ := by
    ext s'
    rw [sub_mulVec, one_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have htrans : (Mᵀ *ᵥ m) s' = ∑ s : S, ∑ a : A, μ (s, a) * P s a s' := by
      simp only [M, mulVec, dotProduct, transpose_apply, mdpPolicyTransitionMatrix_apply]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      calc
        P s a s' * inducedPolicy μ s a * m s = (m s * inducedPolicy μ s a) * P s a s' := by ring
        _ = μ (s, a) * P s a s' := by rw [mul_inducedPolicy_apply hμ_nn s a]
    rw [htrans]; exact hflow.flow_eq s'
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_smul_transpose hM hγ₀.le hγ₁)
  have hm_sol : m = (1 - γ) • ((1 - γ • Mᵀ)⁻¹ *ᵥ ν₀) := by
    rw [← mulVec_smul, ← hm_eq, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
  ext ⟨s, a⟩
  rw [occupancyMeasure_eq_inv_mulVec_mul hP ν₀ hγ₀ hγ₁ hπ s a]
  have hms : m s = (1 - γ) * (((1 - γ • Mᵀ)⁻¹ *ᵥ ν₀) s) := by
    simpa only [Pi.smul_apply, smul_eq_mul] using congr_fun hm_sol s
  rw [← hms, mul_inducedPolicy_apply hμ_nn s a]

/-- Proposition 1 (`prop:puterman`, `main.tex` line 150):
$\mathcal{F} = \{\mu_\pi \mid \pi \in \Pi_0\}$. -/
theorem occupancyPolyhedron_eq_image_occupancyMeasure [DecidableEq S] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {ν₀ : S → ℝ} (hν₀ : IsProbDist ν₀)
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    occupancyPolyhedron P ν₀ γ =
      occupancyMeasure P ν₀ γ '' {π : Matrix S A ℝ | IsStochasticMatrix π} := by
  ext μ
  exact ⟨fun hμ ↦ ⟨inducedPolicy μ,
      isStochasticMatrix_inducedPolicy (mem_occupancyPolyhedron_iff.mp hμ).2,
      occupancyMeasure_inducedPolicy hP hγ₀ hγ₁ hμ⟩,
    by rintro ⟨π, hπ, rfl⟩; exact occupancyMeasure_mem_occupancyPolyhedron hP hν₀ hγ₀ hγ₁ hπ⟩

/-- Nonemptiness of the occupancy polyhedron $\mathcal{F}$ when $A$ is nonempty. -/
theorem nonempty_occupancyPolyhedron [Nonempty A] {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {ν₀ : S → ℝ} (hν₀ : IsProbDist ν₀) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    (occupancyPolyhedron P ν₀ γ).Nonempty := by
  classical
  exact ⟨occupancyMeasure P ν₀ γ uniformPolicyMatrix,
    occupancyMeasure_mem_occupancyPolyhedron hP hν₀ hγ₀ hγ₁ isStochasticMatrix_uniformPolicyMatrix⟩

private lemma mdpPolicyValue_eq_inv_mulVec [DecidableEq S] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) :
    mdpPolicyValue P c γ π = (1 - γ • mdpPolicyTransitionMatrix P π)⁻¹ *ᵥ mdpPolicyCost c π := by
  have hM := isStochasticMatrix_mdpPolicyTransitionMatrix hP hπ
  ext s
  rw [mdpPolicyValue_eq_tsum_pow_mulVec,
    inv_one_sub_smul_mulVec_eq_tsum hM hγ₀.le hγ₁ (mdpPolicyCost c π) s]

/-- Discounted cost evaluation (`main.tex` line 145): $\rho_c(\pi) = \langle \mu_\pi, c \rangle$. -/
theorem expectedDiscountedCost_eq_dotProduct_occupancyMeasure [DecidableEq S] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (ν₀ : S → ℝ) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (c : S × A → ℝ) {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) :
    expectedDiscountedCost P ν₀ γ c π = occupancyMeasure P ν₀ γ π ⬝ᵥ c := by
  set M := mdpPolicyTransitionMatrix P π
  have hM : IsStochasticMatrix M := isStochasticMatrix_mdpPolicyTransitionMatrix hP hπ
  have hT : (1 - γ • Mᵀ)⁻¹ = ((1 - γ • M)⁻¹)ᵀ := by
    rw [inv_one_sub_smul_transpose_eq hM hγ₀.le hγ₁,
      inv_one_sub_smul_eq_neumannSeriesMatrix hM hγ₀.le hγ₁]
  have hrhs : occupancyMeasure P ν₀ γ π ⬝ᵥ c =
      (1 - γ) * (((1 - γ • Mᵀ)⁻¹ *ᵥ ν₀) ⬝ᵥ mdpPolicyCost (Function.curry c) π) := by
    simp only [dotProduct]; rw [Fintype.sum_prod_type]
    simp_rw [occupancyMeasure_eq_inv_mulVec_mul hP ν₀ hγ₀ hγ₁ hπ]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [mdpPolicyCost_apply, Function.curry_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hrhs, hT, mulVec_transpose, ← dotProduct_mulVec,
    ← mdpPolicyValue_eq_inv_mulVec hP (Function.curry c) hγ₀ hγ₁ hπ,
    expectedDiscountedCost_def, normValueFun_def, dotProduct_smul, smul_eq_mul]

/-- Pointwise optimality $V^*_c \le V^\pi_c$ for every stationary Markov policy $\pi \in \Pi_0$. -/
theorem optNormValueFun_le_normValueFun [Nonempty A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (c : S × A → ℝ)
    {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) :
    optNormValueFun P γ c ≤ normValueFun P γ c π := fun s ↦ by
  rw [optNormValueFun_apply, normValueFun_apply]
  exact mul_le_mul_of_nonneg_left
    (mdpOptimalValue_le_mdpPolicyValue hP (Function.curry c) hγ₀.le hγ₁ hπ s)
    (sub_nonneg.mpr hγ₁.le)

/-- Optimal expected discounted cost equals $\langle \nu_0, V^*_c \rangle$ (`eq:RLgoal`). -/
theorem optExpectedDiscountedCost_eq_dotProduct_optNormValueFun [Nonempty A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {ν₀ : S → ℝ} (hν₀ : IsProbDist ν₀) {γ : ℝ} (hγ₀ : 0 < γ)
    (hγ₁ : γ < 1) (c : S × A → ℝ) :
    optExpectedDiscountedCost P ν₀ γ c = ν₀ ⬝ᵥ optNormValueFun P γ c := by
  let πStar := deterministicPolicyMatrix (mdpGreedyRule P (Function.curry c) γ)
  have hπStar : IsStochasticMatrix πStar := isStochasticMatrix_deterministicPolicyMatrix _
  have hval : expectedDiscountedCost P ν₀ γ c πStar = ν₀ ⬝ᵥ optNormValueFun P γ c := by
    rw [expectedDiscountedCost_def, normValueFun_def, optNormValueFun_def,
      mdpPolicyValue_mdpGreedyRule hP (Function.curry c) hγ₀.le hγ₁]
  have hlb : ∀ π : Matrix S A ℝ, IsStochasticMatrix π →
      ν₀ ⬝ᵥ optNormValueFun P γ c ≤ expectedDiscountedCost P ν₀ γ c π := fun π hπ ↦ by
    rw [expectedDiscountedCost_def]
    exact Finset.sum_le_sum fun s _ ↦
      mul_le_mul_of_nonneg_left (optNormValueFun_le_normValueFun hP hγ₀ hγ₁ c hπ s) (hν₀.nonneg s)
  have hmem : expectedDiscountedCost P ν₀ γ c πStar ∈
      expectedDiscountedCost P ν₀ γ c '' {π : Matrix S A ℝ | IsStochasticMatrix π} :=
    ⟨πStar, hπStar, rfl⟩
  rw [optExpectedDiscountedCost_def]
  exact le_antisymm
    ((csInf_le ⟨ν₀ ⬝ᵥ optNormValueFun P γ c, by rintro _ ⟨π, hπ, rfl⟩; exact hlb π hπ⟩
      hmem).trans_eq hval)
    (le_csInf ⟨_, hmem⟩ (by rintro _ ⟨π, hπ, rfl⟩; exact hlb π hπ))

/-- Lower bound $\rho^*_c \le \rho_c(\pi)$ for every stationary policy $\pi \in \Pi_0$. -/
theorem optExpectedDiscountedCost_le_expectedDiscountedCost [Nonempty A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {ν₀ : S → ℝ} (hν₀ : IsProbDist ν₀) {γ : ℝ} (hγ₀ : 0 < γ)
    (hγ₁ : γ < 1) (c : S × A → ℝ) {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) :
    optExpectedDiscountedCost P ν₀ γ c ≤ expectedDiscountedCost P ν₀ γ c π := by
  rw [optExpectedDiscountedCost_eq_dotProduct_optNormValueFun hP hν₀ hγ₀ hγ₁ c,
    expectedDiscountedCost_def]
  exact Finset.sum_le_sum fun s _ ↦
    mul_le_mul_of_nonneg_left (optNormValueFun_le_normValueFun hP hγ₀ hγ₁ c hπ s) (hν₀.nonneg s)

/-- Any optimal policy $\pi$ for $\mathrm{RL}_c$ attains $\rho_c(\pi) = \rho^*_c$. -/
theorem IsOptimalPolicy.expectedDiscountedCost_eq {P : S → A → S → ℝ} {ν₀ : S → ℝ} {γ : ℝ}
    {c : S × A → ℝ} {π : Matrix S A ℝ} (hπ : IsOptimalPolicy P ν₀ γ c π) :
    expectedDiscountedCost P ν₀ γ c π = optExpectedDiscountedCost P ν₀ γ c := by
  rcases isOptimalPolicy_iff.mp hπ with ⟨hπ_st, hπ_le⟩
  have hleast : IsLeast
      (expectedDiscountedCost P ν₀ γ c '' {π' : Matrix S A ℝ | IsStochasticMatrix π'})
      (expectedDiscountedCost P ν₀ γ c π) :=
    ⟨⟨π, hπ_st, rfl⟩, by rintro _ ⟨π', hπ', rfl⟩; exact hπ_le π' hπ'⟩
  rw [optExpectedDiscountedCost_def, hleast.csInf_eq]

/-- Characterization of `IsOptimalPolicy` by attaining $\rho^*_c$. -/
theorem isOptimalPolicy_iff_expectedDiscountedCost_eq [Nonempty A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {ν₀ : S → ℝ} (hν₀ : IsProbDist ν₀) {γ : ℝ} (hγ₀ : 0 < γ)
    (hγ₁ : γ < 1) {c : S × A → ℝ} {π : Matrix S A ℝ} :
    IsOptimalPolicy P ν₀ γ c π ↔
      IsStochasticMatrix π ∧
        expectedDiscountedCost P ν₀ γ c π = optExpectedDiscountedCost P ν₀ γ c := by
  refine ⟨fun h ↦ ⟨(isOptimalPolicy_iff.mp h).1, h.expectedDiscountedCost_eq⟩, fun ⟨hπ, heq⟩ ↦ ?_⟩
  rw [isOptimalPolicy_iff]
  refine ⟨hπ, fun π' hπ' ↦ ?_⟩
  rw [heq]; exact optExpectedDiscountedCost_le_expectedDiscountedCost hP hν₀ hγ₀ hγ₁ c hπ'

/-- The greedy deterministic policy matrix for `mdpGreedyRule` is optimal for $\mathrm{RL}_c$. -/
theorem isOptimalPolicy_mdpGreedyRule [Nonempty A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {ν₀ : S → ℝ} (hν₀ : IsProbDist ν₀) {γ : ℝ} (hγ₀ : 0 < γ)
    (hγ₁ : γ < 1) (c : S × A → ℝ) :
    IsOptimalPolicy P ν₀ γ c
      (deterministicPolicyMatrix (mdpGreedyRule P (Function.curry c) γ)) := by
  rw [isOptimalPolicy_iff_expectedDiscountedCost_eq hP hν₀ hγ₀ hγ₁]
  refine ⟨isStochasticMatrix_deterministicPolicyMatrix _, ?_⟩
  rw [optExpectedDiscountedCost_eq_dotProduct_optNormValueFun hP hν₀ hγ₀ hγ₁ c,
    expectedDiscountedCost_def, normValueFun_def, optNormValueFun_def,
    mdpPolicyValue_mdpGreedyRule hP (Function.curry c) hγ₀.le hγ₁]

/-- Existence of an optimal stationary Markov policy for $\mathrm{RL}_c$ (`eq:RLgoal`). -/
theorem exists_isOptimalPolicy [Nonempty A] {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {ν₀ : S → ℝ} (hν₀ : IsProbDist ν₀) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (c : S × A → ℝ) :
    ∃ π : Matrix S A ℝ, IsOptimalPolicy P ν₀ γ c π :=
  ⟨_, isOptimalPolicy_mdpGreedyRule hP hν₀ hγ₀ hγ₁ c⟩

/-- Equivalence between policy optimality for $\mathrm{RL}_c$ (`eq:RLgoal`) and primal LP
optimality of $\mu_\pi$ for $\mathrm{MDP\text{-}P}_c$ (`eq:MDP-P`). -/
theorem isOptimalPolicy_iff_isMdpPrimalOptimal_occupancyMeasure [DecidableEq S] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {ν₀ : S → ℝ} (hν₀ : IsProbDist ν₀)
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (c : S × A → ℝ) (π : Matrix S A ℝ) :
    IsOptimalPolicy P ν₀ γ c π ↔
      IsStochasticMatrix π ∧ IsMdpPrimalOptimal P ν₀ γ c (occupancyMeasure P ν₀ γ π) := by
  rw [isOptimalPolicy_iff, isMdpPrimalOptimal_iff]
  refine ⟨fun ⟨hπ, hopt⟩ ↦ ⟨hπ, isProbDist_occupancyMeasure hP hν₀ hγ₀ hγ₁ hπ,
    occupancyMeasure_mem_occupancyPolyhedron hP hν₀ hγ₀ hγ₁ hπ, fun μ' _ hμ' ↦ ?_⟩,
    fun ⟨hπ, _, _, hprim⟩ ↦ ⟨hπ, fun π' hπ' ↦ ?_⟩⟩
  · have hπ' := isStochasticMatrix_inducedPolicy (mem_occupancyPolyhedron_iff.mp hμ').2
    rw [← expectedDiscountedCost_eq_dotProduct_occupancyMeasure hP ν₀ hγ₀ hγ₁ c hπ,
      ← occupancyMeasure_inducedPolicy hP hγ₀ hγ₁ hμ',
      ← expectedDiscountedCost_eq_dotProduct_occupancyMeasure hP ν₀ hγ₀ hγ₁ c hπ']
    exact hopt _ hπ'
  · rw [expectedDiscountedCost_eq_dotProduct_occupancyMeasure hP ν₀ hγ₀ hγ₁ c hπ,
      expectedDiscountedCost_eq_dotProduct_occupancyMeasure hP ν₀ hγ₀ hγ₁ c hπ']
    exact hprim _ (isProbDist_occupancyMeasure hP hν₀ hγ₀ hγ₁ hπ')
      (occupancyMeasure_mem_occupancyPolyhedron hP hν₀ hγ₀ hγ₁ hπ')

end PutermanBijection

section ComplementarySlacknessAndDualUniqueness

variable {S A : Type*} [Fintype S]

/-- Equivalence between dual feasibility in $\mathrm{MDP\text{-}D}_c$ (`eq:MDP-D`) and Bellman
subharmonicity of $(1 - \gamma)^{-1} u$. -/
theorem isMdpDualFeasible_iff_isMdpSubharmonic {P : S → A → S → ℝ} {γ : ℝ} {c : S × A → ℝ}
    {u : S → ℝ} :
    IsMdpDualFeasible P γ c u ↔ IsMdpSubharmonic P (Function.curry c) γ ((1 / (1 - γ)) • u) := by
  rw [isMdpDualFeasible_iff, isMdpSubharmonic_iff, Prod.forall]
  refine forall_congr' fun s ↦ forall_congr' fun a ↦ ?_
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Function.curry_apply,
    transpose_mdpNormFlowMatrix_mulVec_apply, one_div_mul_eq_div]
  have hsum : γ * ∑ s' : S, P s a s' * (u s' / (1 - γ)) =
      (γ * ∑ s' : S, P s a s' * u s') / (1 - γ) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun s' _ ↦ by ring
  rw [hsum, sub_div]; constructor <;> intro h <;> linarith

variable [Fintype A]

/-- Every dual-feasible vector $u$ in $\mathrm{MDP\text{-}D}_c$ satisfies $u \le V^*_c$. -/
theorem IsMdpDualFeasible.le_optNormValueFun [Nonempty A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) {c : S × A → ℝ}
    {u : S → ℝ} (hu : IsMdpDualFeasible P γ c u) : u ≤ optNormValueFun P γ c := fun s ↦ by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hv := (isMdpDualFeasible_iff_isMdpSubharmonic.mp hu).le_mdpOptimalValue hP hγ₀.le hγ₁ s
  simp only [Pi.smul_apply, smul_eq_mul] at hv
  have hmul := mul_le_mul_of_nonneg_left hv h1γ.le
  have hlhs : (1 - γ) * (1 / (1 - γ) * u s) = u s := by field_simp [h1γ.ne']
  rwa [hlhs, ← optNormValueFun_apply] at hmul

/-- Dual feasibility of $V^*_c$ in $\mathrm{MDP\text{-}D}_c$ (`eq:MDP-D`). -/
theorem isMdpDualFeasible_optNormValueFun [Nonempty A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (c : S × A → ℝ) :
    IsMdpDualFeasible P γ c (optNormValueFun P γ c) := by
  rw [isMdpDualFeasible_iff_isMdpSubharmonic, optNormValueFun_def, smul_smul,
    one_div_mul_cancel (sub_pos.mpr hγ₁).ne', one_smul]
  exact isMdpSubharmonic_mdpOptimalValue hP (Function.curry c) hγ₀.le hγ₁

/-- Dual optimality of $V^*_c$ in $\mathrm{MDP\text{-}D}_c$ (`eq:MDP-D`, `main.tex` line 167). -/
theorem isMdpDualOptimal_optNormValueFun [Nonempty A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {ν₀ : S → ℝ} (hν₀ : IsProbDist ν₀) {γ : ℝ} (hγ₀ : 0 < γ)
    (hγ₁ : γ < 1) (c : S × A → ℝ) : IsMdpDualOptimal P ν₀ γ c (optNormValueFun P γ c) := by
  rw [isMdpDualOptimal_iff]
  exact ⟨isMdpDualFeasible_optNormValueFun hP hγ₀ hγ₁ c, fun u' hu' ↦ Finset.sum_le_sum fun s _ ↦
    mul_le_mul_of_nonneg_left (hu'.le_optNormValueFun hP hγ₀ hγ₁ s) (hν₀.nonneg s)⟩

/-- Weak LP duality: $\langle \nu_0, u \rangle \le \langle \mu, c \rangle$ for $\mu \in \mathcal{F}$
and dual-feasible $u$. -/
theorem mdp_weak_duality {P : S → A → S → ℝ} {ν₀ : S → ℝ} {γ : ℝ} {c μ : S × A → ℝ} {u : S → ℝ}
    (hμ : μ ∈ occupancyPolyhedron P ν₀ γ) (hu : IsMdpDualFeasible P γ c u) : ν₀ ⬝ᵥ u ≤ μ ⬝ᵥ c := by
  have hnn : 0 ≤ μ ⬝ᵥ (c - (mdpNormFlowMatrix P γ)ᵀ *ᵥ u) := Finset.sum_nonneg fun sa _ ↦
    mul_nonneg ((mem_occupancyPolyhedron_iff.mp hμ).2 sa) (isMdpDualFeasible_iff.mp hu sa)
  rw [dotProduct_slack_eq_sub hμ c u] at hnn; linarith

/-- Proposition 2 (`prop:complementaryslackness`, `main.tex` lines 214–216) for arbitrary
$\mu \in \mathcal{F}$. -/
theorem isMdpPrimalOptimal_iff_exists_dual_compSlack [Nonempty A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {ν₀ : S → ℝ} (hν₀ : IsProbDist ν₀) {γ : ℝ} (hγ₀ : 0 < γ)
    (hγ₁ : γ < 1) (c : S × A → ℝ) {μ : S × A → ℝ} (hμ : μ ∈ occupancyPolyhedron P ν₀ γ) :
    IsMdpPrimalOptimal P ν₀ γ c μ ↔
      ∃ u : S → ℝ, IsMdpDualFeasible P γ c u ∧
        μ ⬝ᵥ (c - (mdpNormFlowMatrix P γ)ᵀ *ᵥ u) = 0 := by
  rw [isMdpPrimalOptimal_iff_mem_occupancyPolyhedron hP hν₀ hγ₁]
  refine ⟨fun ⟨_, hopt⟩ ↦ ?_, fun ⟨u, hu, hcs⟩ ↦ ⟨hμ, fun μ' hμ' ↦ ?_⟩⟩
  · classical
    let πStar := deterministicPolicyMatrix (mdpGreedyRule P (Function.curry c) γ)
    have hπStar : IsStochasticMatrix πStar := isStochasticMatrix_deterministicPolicyMatrix _
    have hμStar := occupancyMeasure_mem_occupancyPolyhedron hP hν₀ hγ₀ hγ₁ hπStar
    have hcostStar : occupancyMeasure P ν₀ γ πStar ⬝ᵥ c = ν₀ ⬝ᵥ optNormValueFun P γ c := by
      rw [← expectedDiscountedCost_eq_dotProduct_occupancyMeasure hP ν₀ hγ₀ hγ₁ c hπStar,
        expectedDiscountedCost_def, normValueFun_def, optNormValueFun_def,
        mdpPolicyValue_mdpGreedyRule hP (Function.curry c) hγ₀.le hγ₁]
    have huStar := isMdpDualFeasible_optNormValueFun hP hγ₀ hγ₁ c
    refine ⟨optNormValueFun P γ c, huStar, ?_⟩
    rw [dotProduct_slack_eq_sub hμ c (optNormValueFun P γ c), sub_eq_zero]
    exact le_antisymm ((hopt _ hμStar).trans_eq hcostStar) (mdp_weak_duality hμ huStar)
  · rw [dotProduct_slack_eq_sub hμ c u] at hcs
    linarith [mdp_weak_duality hμ' hu]

/-- Proposition 2 (`prop:complementaryslackness`, `main.tex` lines 214–216) on policy occupancy
measures $\mu_\pi$. -/
theorem isMdpPrimalOptimal_occupancyMeasure_iff [DecidableEq S] [Nonempty A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {ν₀ : S → ℝ} (hν₀ : IsProbDist ν₀) {γ : ℝ} (hγ₀ : 0 < γ)
    (hγ₁ : γ < 1) (c : S × A → ℝ) {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) :
    IsMdpPrimalOptimal P ν₀ γ c (occupancyMeasure P ν₀ γ π) ↔
      ∃ u : S → ℝ, IsMdpDualFeasible P γ c u ∧
        occupancyMeasure P ν₀ γ π ⬝ᵥ (c - (mdpNormFlowMatrix P γ)ᵀ *ᵥ u) = 0 :=
  isMdpPrimalOptimal_iff_exists_dual_compSlack hP hν₀ hγ₀ hγ₁ c
    (occupancyMeasure_mem_occupancyPolyhedron hP hν₀ hγ₀ hγ₁ hπ)

/-- Every primal-optimal occupancy measure $\mu$ attains $\langle \mu, c \rangle = \rho^*_c$. -/
theorem IsMdpPrimalOptimal.dotProduct_eq_optExpectedDiscountedCost [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {ν₀ : S → ℝ} (hν₀ : IsProbDist ν₀)
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) {c μ : S × A → ℝ}
    (hμ : IsMdpPrimalOptimal P ν₀ γ c μ) : μ ⬝ᵥ c = optExpectedDiscountedCost P ν₀ γ c := by
  classical
  rcases isMdpPrimalOptimal_iff.mp hμ with ⟨hprob, hmem, _⟩
  have hπ : IsStochasticMatrix (inducedPolicy μ) := isStochasticMatrix_inducedPolicy hprob.nonneg
  have heq := occupancyMeasure_inducedPolicy hP hγ₀ hγ₁ hmem
  have hopt : IsOptimalPolicy P ν₀ γ c (inducedPolicy μ) :=
    (isOptimalPolicy_iff_isMdpPrimalOptimal_occupancyMeasure hP hν₀ hγ₀ hγ₁ c
      (inducedPolicy μ)).mpr ⟨hπ, heq.symm ▸ hμ⟩
  rw [← heq, ← expectedDiscountedCost_eq_dotProduct_occupancyMeasure hP ν₀ hγ₀ hγ₁ c hπ]
  exact hopt.expectedDiscountedCost_eq

/-- Existence of a primal-optimal occupancy measure attaining $\rho^*_c$ in
$\mathrm{MDP\text{-}P}_c$. -/
theorem exists_isMdpPrimalOptimal [Nonempty A] {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {ν₀ : S → ℝ} (hν₀ : IsProbDist ν₀) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (c : S × A → ℝ) :
    ∃ μ : S × A → ℝ,
      IsMdpPrimalOptimal P ν₀ γ c μ ∧ μ ⬝ᵥ c = optExpectedDiscountedCost P ν₀ γ c := by
  classical
  let πStar := deterministicPolicyMatrix (mdpGreedyRule P (Function.curry c) γ)
  have hopt := isOptimalPolicy_mdpGreedyRule hP hν₀ hγ₀ hγ₁ c
  have hprim :=
    ((isOptimalPolicy_iff_isMdpPrimalOptimal_occupancyMeasure hP hν₀ hγ₀ hγ₁ c πStar).mp hopt).2
  exact ⟨occupancyMeasure P ν₀ γ πStar, hprim,
    hprim.dotProduct_eq_optExpectedDiscountedCost hP hν₀ hγ₀ hγ₁⟩

private lemma eq_of_le_of_dotProduct_ge {ν₀ u v : S → ℝ} (hν₀ : ∀ s, 0 < ν₀ s) (hle : u ≤ v)
    (hge : ν₀ ⬝ᵥ v ≤ ν₀ ⬝ᵥ u) : u = v := by
  have hnn : ∀ s ∈ (Finset.univ : Finset S), 0 ≤ ν₀ s * (v s - u s) :=
    fun s _ ↦ mul_nonneg (hν₀ s).le (sub_nonneg.mpr (hle s))
  have hdiff_le : ∑ s : S, ν₀ s * (v s - u s) ≤ 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib]; change ν₀ ⬝ᵥ v - ν₀ ⬝ᵥ u ≤ 0; linarith
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp
    (le_antisymm hdiff_le (Finset.sum_nonneg hnn))
  ext s
  exact (sub_eq_zero.mp
    ((mul_eq_zero.mp (hall s (Finset.mem_univ s))).resolve_left (hν₀ s).ne')).symm

/-- Dual uniqueness under $\nu_0 > 0$: any dual-feasible $u$ satisfying complementary slackness
with some $\mu \in \mathcal{F}$ must equal $V^*_c$. -/
theorem eq_optNormValueFun_of_isMdpDualFeasible_of_compSlack [Nonempty A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {ν₀ : S → ℝ} (hν₀ : ∀ s, 0 < ν₀ s) {γ : ℝ} (hγ₀ : 0 < γ)
    (hγ₁ : γ < 1) {c μ : S × A → ℝ} {u : S → ℝ} (hμ : μ ∈ occupancyPolyhedron P ν₀ γ)
    (hu : IsMdpDualFeasible P γ c u) (hcs : μ ⬝ᵥ (c - (mdpNormFlowMatrix P γ)ᵀ *ᵥ u) = 0) :
    u = optNormValueFun P γ c := by
  have hweak := mdp_weak_duality hμ (isMdpDualFeasible_optNormValueFun hP hγ₀ hγ₁ c)
  rw [dotProduct_slack_eq_sub hμ c u] at hcs
  exact eq_of_le_of_dotProduct_ge hν₀ (hu.le_optNormValueFun hP hγ₀ hγ₁) (by linarith)

/-- Any dual-feasible $u$ satisfying complementary slackness with some $\mu \in \mathcal{F}$ under
$\nu_0 > 0$ is dual optimal in $\mathrm{MDP\text{-}D}_c$. -/
theorem isMdpDualOptimal_of_isMdpDualFeasible_of_compSlack [Nonempty A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {ν₀ : S → ℝ} (hν₀ : ∀ s, 0 < ν₀ s) {γ : ℝ} (hγ₀ : 0 < γ)
    (hγ₁ : γ < 1) {c μ : S × A → ℝ} {u : S → ℝ} (hμ : μ ∈ occupancyPolyhedron P ν₀ γ)
    (hu : IsMdpDualFeasible P γ c u) (hcs : μ ⬝ᵥ (c - (mdpNormFlowMatrix P γ)ᵀ *ᵥ u) = 0) :
    IsMdpDualOptimal P ν₀ γ c u := by
  rw [eq_optNormValueFun_of_isMdpDualFeasible_of_compSlack hP hν₀ hγ₀ hγ₁ hμ hu hcs,
    isMdpDualOptimal_iff]
  refine ⟨isMdpDualFeasible_optNormValueFun hP hγ₀ hγ₁ c, fun u' hu' ↦ ?_⟩
  exact Finset.sum_le_sum fun s _ ↦
    mul_le_mul_of_nonneg_left (hu'.le_optNormValueFun hP hγ₀ hγ₁ s) (hν₀ s).le

/-- Exact uniqueness of the optimal dual solution under $\nu_0 > 0$:
`IsMdpDualOptimal P ν₀ γ c u ↔ u = optNormValueFun P γ c`. -/
theorem isMdpDualOptimal_iff_eq_optNormValueFun [Nonempty A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {ν₀ : S → ℝ} (hν₀ : ∀ s, 0 < ν₀ s) {γ : ℝ} (hγ₀ : 0 < γ)
    (hγ₁ : γ < 1) {c : S × A → ℝ} {u : S → ℝ} :
    IsMdpDualOptimal P ν₀ γ c u ↔ u = optNormValueFun P γ c := by
  rw [isMdpDualOptimal_iff]
  refine ⟨fun ⟨hu, hmax⟩ ↦ eq_of_le_of_dotProduct_ge hν₀ (hu.le_optNormValueFun hP hγ₀ hγ₁)
      (hmax _ (isMdpDualFeasible_optNormValueFun hP hγ₀ hγ₁ c)), ?_⟩
  rintro rfl
  refine ⟨isMdpDualFeasible_optNormValueFun hP hγ₀ hγ₁ c, fun u' hu' ↦ ?_⟩
  exact Finset.sum_le_sum fun s _ ↦
    mul_le_mul_of_nonneg_left (hu'.le_optNormValueFun hP hγ₀ hγ₁ s) (hν₀ s).le

/-- Statewise policy-evaluation Bellman slack identity:
$\sum_{a \in A} \pi(s, a)\,(c - \bm{T}_\gamma^\top V^\pi_c)(s, a) = 0$ for every $\pi \in \Pi_0$. -/
theorem normValueFun_bellman_slack {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {γ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (c : S × A → ℝ) {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π)
    (s : S) :
    ∑ a : A, π s a * (c - (mdpNormFlowMatrix P γ)ᵀ *ᵥ normValueFun P γ c π) (s, a) = 0 := by
  have h1γ : 1 - γ ≠ 0 := (sub_pos.mpr hγ₁).ne'
  set V := mdpPolicyValue P (Function.curry c) γ π
  have hslack : ∀ a : A, (c - (mdpNormFlowMatrix P γ)ᵀ *ᵥ normValueFun P γ c π) (s, a) =
      c (s, a) + γ * (∑ s' : S, P s a s' * V s') - V s := fun a ↦ by
    simp only [Pi.sub_apply, transpose_mdpNormFlowMatrix_mulVec_apply, normValueFun_apply]
    have hnum : (1 - γ) * V s - γ * ∑ s' : S, P s a s' * ((1 - γ) * V s') =
        (1 - γ) * (V s - γ * ∑ s' : S, P s a s' * V s') := by
      simp only [Finset.mul_sum]; rw [mul_sub, Finset.mul_sum]; congr 1
      exact Finset.sum_congr rfl fun s' _ ↦ by ring
    rw [hnum, mul_div_cancel_left₀ _ h1γ]; ring
  simp_rw [hslack]
  have hfp := congr_fun (mdpPolicyBellmanOp_mdpPolicyValue hP (Function.curry c) hγ₀.le hγ₁ hπ) s
  rw [mdpPolicyBellmanOp_apply, mdpPolicyCost_apply] at hfp
  calc
    ∑ a : A, π s a * (c (s, a) + γ * (∑ s' : S, P s a s' * V s') - V s)
      = (∑ a : A, Function.curry c s a * π s a) +
          γ * (∑ s' : S, (∑ a : A, P s a s' * π s a) * V s') - (∑ a : A, π s a) * V s := by
        simp only [Function.curry_apply, mul_sub, mul_add, Finset.sum_sub_distrib,
          Finset.sum_add_distrib, ← Finset.sum_mul]
        congr 1; congr 1
        · exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
        · simp only [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun s' _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
    _ = (∑ a : A, Function.curry c s a * π s a) +
          γ * (∑ s' : S, mdpPolicyTransitionMatrix P π s s' * V s') - V s := by
        rw [hπ.row_sum s, one_mul]; rfl
    _ = 0 := by linarith

/-- Orthogonality $\langle \mu, c - \bm{T}_\gamma^\top V^{\pi_\mu}_c \rangle = 0$ for ANY
nonnegative $\mu : S \times A \to \mathbb{R}$ (`prop:epsilonapproxOptimality`, `main.tex`
line 506). -/
theorem dotProduct_slack_normValueFun_inducedPolicy_eq_zero [Nonempty A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (c : S × A → ℝ)
    {μ : S × A → ℝ} (hμ : ∀ sa, 0 ≤ μ sa) :
    μ ⬝ᵥ (c - (mdpNormFlowMatrix P γ)ᵀ *ᵥ normValueFun P γ c (inducedPolicy μ)) = 0 := by
  have hπ : IsStochasticMatrix (inducedPolicy μ) := isStochasticMatrix_inducedPolicy hμ
  set r := c - (mdpNormFlowMatrix P γ)ᵀ *ᵥ normValueFun P γ c (inducedPolicy μ)
  simp only [dotProduct]; rw [Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  calc
    ∑ a : A, μ (s, a) * r (s, a)
      = ∑ a : A, ((∑ a' : A, μ (s, a')) * inducedPolicy μ s a) * r (s, a) :=
        Finset.sum_congr rfl fun a _ ↦ by rw [mul_inducedPolicy_apply hμ s a]
    _ = (∑ a' : A, μ (s, a')) * ∑ a : A, inducedPolicy μ s a * r (s, a) := by
        simp_rw [mul_assoc, ← Finset.mul_sum]
    _ = 0 := by rw [normValueFun_bellman_slack hP hγ₀ hγ₁ c hπ s, mul_zero]

/-- Joint non-vacuity witness on a non-degenerate two-state, two-action (`Bool`, `Bool`) MDP
satisfying all standing hypotheses alongside Proposition 1 and Proposition 2. -/
theorem exists_nontrivial_occupancy_and_duality_witness_bool :
    ∃ (P : Bool → Bool → Bool → ℝ) (ν₀ : Bool → ℝ) (γ : ℝ) (c : Bool × Bool → ℝ)
      (π : Matrix Bool Bool ℝ),
      IsMDPTransitionKernel P ∧ IsProbDist ν₀ ∧ (∀ s, 0 < ν₀ s) ∧ 0 < γ ∧ γ < 1 ∧
      c (true, true) ≠ c (false, false) ∧ IsOptimalPolicy P ν₀ γ c π ∧
      occupancyMeasure P ν₀ γ (inducedPolicy (occupancyMeasure P ν₀ γ π)) =
        occupancyMeasure P ν₀ γ π ∧
      IsMdpDualOptimal P ν₀ γ c (optNormValueFun P γ c) ∧
      occupancyMeasure P ν₀ γ π ⬝ᵥ (c - (mdpNormFlowMatrix P γ)ᵀ *ᵥ optNormValueFun P γ c) =
        0 := by
  let P : Bool → Bool → Bool → ℝ := fun s a s' ↦ if a then (if s' = !s then 1 else 0) else 1 / 2
  let ν₀ : Bool → ℝ := fun _ ↦ 1 / 2
  let γ : ℝ := 1 / 2
  let c : Bool × Bool → ℝ := fun sa ↦ if sa.1 && sa.2 then 1 else 0
  have hP : IsMDPTransitionKernel P := isMDPTransitionKernel_iff.mpr fun a ↦
    ⟨fun s s' ↦ by cases a <;> cases s <;> cases s' <;> norm_num [P],
      fun s ↦ by cases a <;> cases s <;> norm_num [P, Fintype.sum_bool]⟩
  have hν₀ : IsProbDist ν₀ := isProbDist_iff.mpr
    ⟨fun _ ↦ by norm_num [ν₀], by norm_num [ν₀, Fintype.sum_bool]⟩
  have hν₀_pos : ∀ s, 0 < ν₀ s := fun _ ↦ by norm_num [ν₀]
  have hγ₀ : (0 : ℝ) < γ := by norm_num [γ]
  have hγ₁ : γ < 1 := by norm_num [γ]
  let π := deterministicPolicyMatrix (mdpGreedyRule P (Function.curry c) γ)
  have hopt : IsOptimalPolicy P ν₀ γ c π := isOptimalPolicy_mdpGreedyRule hP hν₀ hγ₀ hγ₁ c
  have hπ : IsStochasticMatrix π := (isOptimalPolicy_iff.mp hopt).1
  have hprim :=
    ((isOptimalPolicy_iff_isMdpPrimalOptimal_occupancyMeasure hP hν₀ hγ₀ hγ₁ c π).mp hopt).2
  have hmem := (isMdpPrimalOptimal_iff.mp hprim).2.1
  obtain ⟨u, hu, hcs⟩ := (isMdpPrimalOptimal_occupancyMeasure_iff hP hν₀ hγ₀ hγ₁ c hπ).mp hprim
  have huEq := eq_optNormValueFun_of_isMdpDualFeasible_of_compSlack hP hν₀_pos hγ₀ hγ₁ hmem hu hcs
  subst huEq
  exact ⟨P, ν₀, γ, c, π, hP, hν₀, hν₀_pos, hγ₀, hγ₁, by norm_num [c], hopt,
    occupancyMeasure_inducedPolicy hP hγ₀ hγ₁ hmem,
    isMdpDualOptimal_optNormValueFun hP hν₀ hγ₀ hγ₁ c, hcs⟩

end ComplementarySlacknessAndDualUniqueness

end Papers.arxiv_2505_21639
