module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pio Ong, Haejoon Lee, Tamas G. Molnar,
   Dimitra Panagou, Aaron D. Ames, "Combinatorial Control Barrier Functions: Nested Boolean and
   p-choose-r Compositions of Safety Constraints", arXiv:2509.10716 (v2),
   https://arxiv.org/abs/2509.10716, DOI: https://doi.org/10.1109/LCSYS.2025.3640191. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_2509_10716.NestedLogicSafety
public import Papers.arxiv_2509_10716.SurveillanceAndErrata

/-!
# Section V: Multi-Agent Patrolling Problem with $N = 11$ Agents (Eqs. (22)–(24))

Formalizes Section V (Simulation: Multi-Agent Patrolling of Two Separated L-Shaped Regions) of
Ong, Lee, Molnar, Panagou, and Ames (`arXiv:2509.10716v2`, `version_journal.tex` lines 570–611):

1. **Single-Integrator Dynamics and Desired Patrolling Controller (Eqs. (22)–(23))**:
   - Sinusoidal reference trajectory $x_{\mathrm{d},j}(t) = A_j \sin(\omega_j t)$
     (`desiredPatrolX`), derivative `desiredPatrolXDeriv`, and `hasDerivAt_desiredPatrolX`.
   - Desired controller $\mathbf{k}_{\mathrm{d},j}(\mathbf{x}_j, t) =
     [\kappa_j(x_{\mathrm{d},j}(t) - x_{j,1}) + \dot{x}_{\mathrm{d},j}(t),\ 0]^\top$
     (`desiredPatrolController`) and tracking error ODE $\dot{e}_j(t) = -\kappa_j e_j(t)$
     (`hasDerivAt_patrolTrackingError`).
2. **Combinatorial Complexity Reduction (p. 4, lines 587 & 604)**:
   - Naive Boolean expansion:
     $\left(\sum_{j=4}^{11} \binom{11}{j}\right)\left(\sum_{i=1}^2 \binom{2}{i}\right) =
     1816 \times 3 = 5448$ (`patrolling_boolean_combinations_eq_5448`).
   - Nested combinatorial CBF formulation: only $p = 11 \times 12 = 132$ primitive constraints
     (`patrolling_primitive_constraints_eq_132`).
3. **3-Level Nested Patrolling CBF (Eq. (24)) and End-to-End Safety**:
   - Per-agent L-shape barrier `agentLShapeBarrier` and 11-agent patrolling CBF `patrollingCBF`
     (Eq. (24)) with exact coverage equivalence `patrollingCBF_nonneg_iff` and separated-region
     corollary `card_agents_outside_both_LShapes_le_three` ($\le 3$ agents outside both regions).
   - Explicit 132-primitive family `patrollingPrimBarriers` on $\mathbb{R}^{22}$ and 3-level
     `patrollingLogicTree : NestedLogicTree 132`, proved equal pointwise to `patrollingCBF` via
     `patrollingLogicTree_evalFn_eq_patrollingCBF`.
   - End-to-end closed-loop patrolling safety (`patrolling_isForwardInvariantOn`,
     `patrolling_endToEnd_safety`) and a concrete non-vacuity witness with two separated planar
     L-shaped regions and 11 agents (`patrolling_separated_LShapes_nonvacuous`).
-/

public section

namespace Papers.arxiv_2509_10716

noncomputable section

open Filter Finset Function Metric Set Topology
open scoped InnerProductSpace Matrix

section MultiAgentPatrolling

/-- Desired sinusoidal patrolling trajectory $x_{\mathrm{d},j}(t) = A_j \sin(\omega_j t)$ for agent
$j$ (Section V, p. 4). -/
def desiredPatrolX (A ω t : ℝ) : ℝ :=
  A * Real.sin (ω * t)

theorem desiredPatrolX_def (A ω t : ℝ) :
    desiredPatrolX A ω t = A * Real.sin (ω * t) := by rfl

/-- Time derivative $\dot{x}_{\mathrm{d},j}(t) = A_j \omega_j \cos(\omega_j t)$ of the desired
patrolling trajectory (Section V, p. 4). -/
def desiredPatrolXDeriv (A ω t : ℝ) : ℝ :=
  A * ω * Real.cos (ω * t)

theorem desiredPatrolXDeriv_def (A ω t : ℝ) :
    desiredPatrolXDeriv A ω t = A * ω * Real.cos (ω * t) := by rfl

theorem hasDerivAt_desiredPatrolX (A ω t : ℝ) :
    HasDerivAt (desiredPatrolX A ω) (desiredPatrolXDeriv A ω t) t := by
  unfold desiredPatrolX desiredPatrolXDeriv
  have h1 : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.sin (ω * s)) (Real.cos (ω * t) * ω) t :=
    h1.sin
  convert h2.const_mul A using 1
  ring

/-- Desired planar patrolling controller for agent $j \in [N]$ (Eq. (23)):
$\mathbf{k}_{\mathrm{d},j}(\mathbf{x}_j, t) =
[\kappa_j(x_{\mathrm{d},j}(t) - x_{j,1}) + \dot{x}_{\mathrm{d},j}(t),\ 0]^\top$. -/
def desiredPatrolController (κ A ω : ℝ) (x_j : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![κ * (desiredPatrolX A ω t - x_j.ofLp 0) + desiredPatrolXDeriv A ω t, 0]

theorem desiredPatrolController_def (κ A ω : ℝ) (x_j : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    desiredPatrolController κ A ω x_j t =
      WithLp.toLp 2 ![κ * (desiredPatrolX A ω t - x_j.ofLp 0) + desiredPatrolXDeriv A ω t, 0] := by
  rfl

/-- Under the unconstrained single-integrator dynamics $\dot{\mathbf{x}}_j =
\mathbf{k}_{\mathrm{d},j}(\mathbf{x}_j, t)$ (Eqs. (22)–(23)), the horizontal tracking error
$e_j(t) = x_{j,1}(t) - x_{\mathrm{d},j}(t)$ satisfies $\dot{e}_j(t) = -\kappa_j e_j(t)$. -/
theorem hasDerivAt_patrolTrackingError {κ A ω t : ℝ}
    {x_j : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hx0 : HasDerivAt (fun s ↦ (x_j s).ofLp 0)
      ((desiredPatrolController κ A ω (x_j t) t).ofLp 0) t) :
    HasDerivAt (fun s ↦ (x_j s).ofLp 0 - desiredPatrolX A ω s)
      (-κ * ((x_j t).ofLp 0 - desiredPatrolX A ω t)) t := by
  have hd := hx0.sub (hasDerivAt_desiredPatrolX A ω t)
  convert hd using 1
  simp only [desiredPatrolController_def, WithLp.ofLp_toLp, Matrix.cons_val_zero]
  ring

/-- **Combinatorial blow-up of naive Boolean combinations in Section V (p. 4, line 587)**:
To enforce that at least $4$ of $N = 11$ agents monitor each of two L-shaped regions $L_1, L_2$
(where each L-shape is a conjunction of a $4$-wall rectangle and a $2$-branch corner OR), a naive
Boolean expansion requires
$\left(\sum_{j=4}^{11} \binom{11}{j}\right)\left(\sum_{i=1}^2 \binom{2}{i}\right) =
1816 \times 3 = 5448$ combinations. -/
theorem patrolling_boolean_combinations_eq_5448 :
    (∑ j ∈ Finset.Icc 4 11, Nat.choose 11 j) = 1816 ∧
    (∑ i ∈ Finset.Icc 1 2, Nat.choose 2 i) = 3 ∧
    (∑ j ∈ Finset.Icc 4 11, Nat.choose 11 j) *
      (∑ i ∈ Finset.Icc 1 2, Nat.choose 2 i) = 5448 := by
  decide

/-- By contrast, the nested combinatorial CBF formulation (Eq. (24)) uses only
$p = 11 \times 12 = 132$ primitive scalar constraints (Section V, p. 4, line 604). -/
theorem patrolling_primitive_constraints_eq_132 :
    11 * (2 * 6) = 132 ∧ 132 < 5448 := by
  decide

/-- General L-shaped region barrier
$h_L(\mathbf{x}_j) = \min\{\min_{k \in [4]} h_k(\mathbf{x}_j),
\max_{k \in \{5, 6\}} h_k(\mathbf{x}_j)\}$
built from $6$ primitive half-plane barriers
$h_L : \mathrm{Fin}\ 6 \to \mathbb{R}^2 \to \mathbb{R}$ (Eq. (24)). -/
def agentLShapeBarrier (h_L : Fin 6 → EuclideanSpace ℝ (Fin 2) → ℝ)
    (x_j : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  min (maxR (3 : Fin 4) (fun k : Fin 4 ↦ h_L ⟨k.val, by omega⟩) x_j)
    (maxR (0 : Fin 2) (fun k : Fin 2 ↦ h_L ⟨k.val + 4, by omega⟩) x_j)

theorem agentLShapeBarrier_def (h_L : Fin 6 → EuclideanSpace ℝ (Fin 2) → ℝ)
    (x_j : EuclideanSpace ℝ (Fin 2)) :
    agentLShapeBarrier h_L x_j =
      min (maxR (3 : Fin 4) (fun k : Fin 4 ↦ h_L ⟨k.val, by omega⟩) x_j)
        (maxR (0 : Fin 2) (fun k : Fin 2 ↦ h_L ⟨k.val + 4, by omega⟩) x_j) := by rfl

/-- **3-Level Nested Patrolling Combinatorial CBF for $N = 11$ Agents and Two L-Shaped Regions
(Eq. (24))**:
$h(\mathbf{x}) = \min\left\{\max^4 \{h_{L_1}(\mathbf{x}_j)\}_{j=1}^{11},\
\max^4 \{h_{L_2}(\mathbf{x}_j)\}_{j=1}^{11}\right\}$. -/
def patrollingCBF
    (h_L1 h_L2 : Fin 6 → EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : Fin 11 → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  min (TauCeti.decSort (fun j : Fin 11 ↦ agentLShapeBarrier h_L1 (x j)) (3 : Fin 11))
    (TauCeti.decSort (fun j : Fin 11 ↦ agentLShapeBarrier h_L2 (x j)) (3 : Fin 11))

theorem patrollingCBF_def
    (h_L1 h_L2 : Fin 6 → EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : Fin 11 → EuclideanSpace ℝ (Fin 2)) :
    patrollingCBF h_L1 h_L2 x =
      min (TauCeti.decSort (fun j : Fin 11 ↦ agentLShapeBarrier h_L1 (x j)) (3 : Fin 11))
        (TauCeti.decSort (fun j : Fin 11 ↦ agentLShapeBarrier h_L2 (x j)) (3 : Fin 11)) := by
  rfl

/-- **Exact safe-set characterization of the 11-agent patrolling CBF (Eq. (24), p. 4)**:
$h(\mathbf{x}) \ge 0$ holds if and only if at least $4$ of the $11$ agents reside in $L_1$
($h_{L_1}(\mathbf{x}_j) \ge 0$) AND at least $4$ of the $11$ agents reside in $L_2$
($h_{L_2}(\mathbf{x}_j) \ge 0$) simultaneously. -/
theorem patrollingCBF_nonneg_iff
    (h_L1 h_L2 : Fin 6 → EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : Fin 11 → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ patrollingCBF h_L1 h_L2 x ↔
      4 ≤ (Finset.univ.filter fun j : Fin 11 ↦ 0 ≤ agentLShapeBarrier h_L1 (x j)).card ∧
      4 ≤ (Finset.univ.filter fun j : Fin 11 ↦ 0 ≤ agentLShapeBarrier h_L2 (x j)).card := by
  rw [patrollingCBF_def, le_min_iff]
  have h1 := le_maxR_iff_card_ge (3 : Fin 11) (fun j _ ↦ agentLShapeBarrier h_L1 (x j))
    (0 : EuclideanSpace ℝ (Fin 1)) 0
  have h2 := le_maxR_iff_card_ge (3 : Fin 11) (fun j _ ↦ agentLShapeBarrier h_L2 (x j))
    (0 : EuclideanSpace ℝ (Fin 1)) 0
  rw [maxR_def] at h1 h2
  exact and_congr h1 h2

/-- **Separated L-Shapes Outside-Agent Bound (Section V, p. 4, line 606)**:
Because $L_1$ and $L_2$ are separated (disjoint, so no agent can simultaneously satisfy
$h_{L_1}(\mathbf{x}_j) \ge 0$ and $h_{L_2}(\mathbf{x}_j) \ge 0$) and each region is covered by at
least $4$ of the $N = 11$ agents whenever $h(\mathbf{x}) \ge 0$, **at most $3$ agents can be
outside both regions at any time**. -/
theorem card_agents_outside_both_LShapes_le_three
    {h_L1 h_L2 : Fin 6 → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsep : Disjoint (ODE.superlevelSafeSet (agentLShapeBarrier h_L1))
      (ODE.superlevelSafeSet (agentLShapeBarrier h_L2)))
    {x : Fin 11 → EuclideanSpace ℝ (Fin 2)}
    (hsafe : 0 ≤ patrollingCBF h_L1 h_L2 x) :
    (Finset.univ.filter fun j : Fin 11 ↦
      agentLShapeBarrier h_L1 (x j) < 0 ∧ agentLShapeBarrier h_L2 (x j) < 0).card ≤ 3 := by
  obtain ⟨hcard1, hcard2⟩ := (patrollingCBF_nonneg_iff h_L1 h_L2 x).mp hsafe
  set S₁ := Finset.univ.filter fun j : Fin 11 ↦ 0 ≤ agentLShapeBarrier h_L1 (x j)
  set S₂ := Finset.univ.filter fun j : Fin 11 ↦ 0 ≤ agentLShapeBarrier h_L2 (x j)
  set S_out := Finset.univ.filter fun j : Fin 11 ↦
    agentLShapeBarrier h_L1 (x j) < 0 ∧ agentLShapeBarrier h_L2 (x j) < 0
  have hdisj12 : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_filter]
    intro j _ h1 h2
    exact Set.disjoint_left.mp hsep (ODE.mem_superlevelSafeSet_iff.mpr h1)
      (ODE.mem_superlevelSafeSet_iff.mpr h2)
  have hdisj_out : Disjoint (S₁ ∪ S₂) S_out := by
    rw [Finset.disjoint_left]
    intro j hj12 hj_out
    simp only [S₁, S₂, S_out, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] at hj12 hj_out
    rcases hj12 with h1 | h2 <;> linarith [hj_out.1, hj_out.2]
  have hcard_union : (S₁ ∪ S₂).card + S_out.card ≤ 11 := by
    rw [← Finset.card_union_of_disjoint hdisj_out]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin 11)
  have hcard12 : 8 ≤ (S₁ ∪ S₂).card := by
    rw [Finset.card_union_of_disjoint hdisj12]
    omega
  omega

/-- The $p = 132 = 11 \times 12$ primitive scalar barriers on the stacked 11-agent state space
$\mathbb{R}^{22}$ built from the two 6-barrier L-shaped regions $h_{L_1}, h_{L_2}$ (Eq. (24)):
index `finProdFinEquiv (j, k)` evaluates the $k$-th primitive barrier ($k < 6$ for $L_1$,
$6 \le k < 12$ for $L_2$) on agent $j$'s 2D position `agentBlock (p := 11) (d := 2) j x`. -/
def patrollingPrimBarriers
    (h_L1 h_L2 : Fin 6 → EuclideanSpace ℝ (Fin 2) → ℝ)
    (idx : Fin 132) (x : EuclideanSpace ℝ (Fin 22)) : ℝ :=
  let jk : Fin 11 × Fin 12 := finProdFinEquiv (m := 11) (n := 12) |>.symm idx
  let x_j := agentBlock (p := 11) (d := 2) jk.1 x
  if hk : jk.2.val < 6 then
    h_L1 ⟨jk.2.val, hk⟩ x_j
  else
    h_L2 ⟨jk.2.val - 6, by omega⟩ x_j

theorem patrollingPrimBarriers_def
    (h_L1 h_L2 : Fin 6 → EuclideanSpace ℝ (Fin 2) → ℝ)
    (idx : Fin 132) (x : EuclideanSpace ℝ (Fin 22)) :
    patrollingPrimBarriers h_L1 h_L2 idx x =
      let jk : Fin 11 × Fin 12 := (finProdFinEquiv (m := 11) (n := 12)).symm idx
      let x_j := agentBlock (p := 11) (d := 2) jk.1 x
      if hk : jk.2.val < 6 then
        h_L1 ⟨jk.2.val, hk⟩ x_j
      else
        h_L2 ⟨jk.2.val - 6, by omega⟩ x_j := by rfl

private lemma patrollingPrimBarriers_L1
    (h_L1 h_L2 : Fin 6 → EuclideanSpace ℝ (Fin 2) → ℝ)
    (j : Fin 11) (k : Fin 6) (x : EuclideanSpace ℝ (Fin 22)) :
    patrollingPrimBarriers h_L1 h_L2
      (finProdFinEquiv (m := 11) (n := 12) (j, ⟨k.val, by omega⟩)) x =
      h_L1 k (agentBlock (p := 11) (d := 2) j x) := by
  rw [patrollingPrimBarriers_def]
  simp only [Equiv.symm_apply_apply, k.isLt, ↓reduceDIte, Fin.eta]

private lemma patrollingPrimBarriers_L2
    (h_L1 h_L2 : Fin 6 → EuclideanSpace ℝ (Fin 2) → ℝ)
    (j : Fin 11) (k : Fin 6) (x : EuclideanSpace ℝ (Fin 22)) :
    patrollingPrimBarriers h_L1 h_L2
      (finProdFinEquiv (m := 11) (n := 12) (j, ⟨k.val + 6, by omega⟩)) x =
      h_L2 k (agentBlock (p := 11) (d := 2) j x) := by
  rw [patrollingPrimBarriers_def]
  have hnot : ¬ (k.val + 6 < 6) := by omega
  simp only [Equiv.symm_apply_apply, hnot, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]

private lemma contDiff_agentBlock {p d : ℕ} (k : Fin p) :
    ContDiff ℝ 1 (agentBlock (p := p) (d := d) k) := by
  have heq : agentBlock (p := p) (d := d) k =
      fun x ↦ ∑ j : Fin d, x.ofLp (finProdFinEquiv (k, j)) • EuclideanSpace.single j (1 : ℝ) := by
    funext x
    ext j
    simp only [agentBlock_ofLp_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [heq]
  have hcoord : ∀ idx : Fin (p * d),
      ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin (p * d)) ↦ x.ofLp idx) := fun idx ↦ by
    have hfun : (fun x : EuclideanSpace ℝ (Fin (p * d)) ↦ x.ofLp idx) =
        innerSL ℝ (EuclideanSpace.single idx (1 : ℝ)) := by
      funext x
      simp [innerSL_apply_apply, EuclideanSpace.inner_single_left]
    rw [hfun]
    exact (innerSL ℝ (EuclideanSpace.single idx (1 : ℝ))).contDiff
  refine Finset.induction_on (Finset.univ : Finset (Fin d)) ?_ ?_
  · simpa using (contDiff_const (c := (0 : EuclideanSpace ℝ (Fin d))))
  · intro j s hjs ih
    simp only [Finset.sum_insert hjs]
    exact ((hcoord (finProdFinEquiv (k, j))).smul contDiff_const).add ih

/-- If all $12$ planar primitive barriers of $L_1$ and $L_2$ are $C^1$, then all $132$ stacked
primitive barriers `patrollingPrimBarriers h_L1 h_L2` are $C^1$ on $\mathbb{R}^{22}$. -/
theorem contDiff_patrollingPrimBarriers
    {h_L1 h_L2 : Fin 6 → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hh1 : ∀ k : Fin 6, ContDiff ℝ 1 (h_L1 k))
    (hh2 : ∀ k : Fin 6, ContDiff ℝ 1 (h_L2 k))
    (idx : Fin 132) :
    ContDiff ℝ 1 (patrollingPrimBarriers h_L1 h_L2 idx) := by
  let jk : Fin 11 × Fin 12 := (finProdFinEquiv (m := 11) (n := 12)).symm idx
  by_cases hk : jk.2.val < 6
  · have heq : patrollingPrimBarriers h_L1 h_L2 idx =
        h_L1 ⟨jk.2.val, hk⟩ ∘ agentBlock (p := 11) (d := 2) jk.1 := by
      funext x
      simp only [patrollingPrimBarriers_def, Function.comp_apply, jk, hk, ↓reduceDIte]
    rw [heq]
    exact (hh1 ⟨jk.2.val, hk⟩).comp (contDiff_agentBlock jk.1)
  · have heq : patrollingPrimBarriers h_L1 h_L2 idx =
        h_L2 ⟨jk.2.val - 6, by omega⟩ ∘ agentBlock (p := 11) (d := 2) jk.1 := by
      funext x
      simp only [patrollingPrimBarriers_def, Function.comp_apply, jk, hk, ↓reduceDIte]
    rw [heq]
    exact (hh2 ⟨jk.2.val - 6, by omega⟩).comp (contDiff_agentBlock jk.1)

/-- Explicit 3-level `NestedLogicTree 132` encoding the $N = 11$ patrolling specification (Eq. (24))
over the $p = 132 = 11 \times 12$ primitive constraints (indexed via `finProdFinEquiv :
Fin 11 × Fin 12 ≃ Fin 132`). -/
def patrollingLogicTree : NestedLogicTree 132 :=
  let primIdx (j : Fin 11) (k : Fin 12) : NestedLogicTree 132 :=
    .prim (finProdFinEquiv (m := 11) (n := 12) (j, k))
  let agentL1Tree (j : Fin 11) : NestedLogicTree 132 :=
    .pChooseR (1 : Fin 2)
      ![.pChooseR (3 : Fin 4) (fun k : Fin 4 ↦ primIdx j ⟨k.val, by omega⟩),
        .pChooseR (0 : Fin 2) (fun k : Fin 2 ↦ primIdx j ⟨k.val + 4, by omega⟩)]
  let agentL2Tree (j : Fin 11) : NestedLogicTree 132 :=
    .pChooseR (1 : Fin 2)
      ![.pChooseR (3 : Fin 4) (fun k : Fin 4 ↦ primIdx j ⟨k.val + 6, by omega⟩),
        .pChooseR (0 : Fin 2) (fun k : Fin 2 ↦ primIdx j ⟨k.val + 10, by omega⟩)]
  .pChooseR (1 : Fin 2)
    ![.pChooseR (3 : Fin 11) agentL1Tree,
      .pChooseR (3 : Fin 11) agentL2Tree]

/-- **Exact bridge between `patrollingLogicTree` and `patrollingCBF` (Eq. (24))**:
Evaluating the 3-level nested logic tree `patrollingLogicTree` on the $p = 132$ stacked primitive
barriers `patrollingPrimBarriers h_L1 h_L2` equals `patrollingCBF h_L1 h_L2` evaluated on the
11 unstacked 2D agent positions `fun j ↦ agentBlock (p := 11) (d := 2) j x`. -/
theorem patrollingLogicTree_evalFn_eq_patrollingCBF
    (h_L1 h_L2 : Fin 6 → EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 22)) :
    patrollingLogicTree.evalFn (patrollingPrimBarriers h_L1 h_L2) x =
      patrollingCBF h_L1 h_L2 (fun j : Fin 11 ↦ agentBlock (p := 11) (d := 2) j x) := by
  unfold patrollingLogicTree
  simp only [NestedLogicTree.evalFn_pChooseR, maxR_fin2_one_eq_min, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [patrollingCBF_def]
  congr 1
  · rw [maxR_def]
    congr 1
    funext j
    simp only [NestedLogicTree.evalFn_pChooseR, maxR_fin2_one_eq_min, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [agentLShapeBarrier_def]
    congr 1
    · rw [maxR_def, maxR_def]
      congr 1
      funext k
      rw [NestedLogicTree.evalFn_prim]
      exact patrollingPrimBarriers_L1 h_L1 h_L2 j ⟨k.val, by omega⟩ x
    · rw [maxR_def, maxR_def]
      congr 1
      funext k
      rw [NestedLogicTree.evalFn_prim]
      exact patrollingPrimBarriers_L1 h_L1 h_L2 j ⟨k.val + 4, by omega⟩ x
  · rw [maxR_def]
    congr 1
    funext j
    simp only [NestedLogicTree.evalFn_pChooseR, maxR_fin2_one_eq_min, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [agentLShapeBarrier_def]
    congr 1
    · rw [maxR_def, maxR_def]
      congr 1
      funext k
      rw [NestedLogicTree.evalFn_prim]
      exact patrollingPrimBarriers_L2 h_L1 h_L2 j ⟨k.val, by omega⟩ x
    · rw [maxR_def, maxR_def]
      congr 1
      funext k
      rw [NestedLogicTree.evalFn_prim]
      have hsub : (⟨k.val + 10, by omega⟩ : Fin 12) = ⟨(k.val + 4) + 6, by omega⟩ :=
        Fin.ext rfl
      rw [hsub]
      exact patrollingPrimBarriers_L2 h_L1 h_L2 j ⟨k.val + 4, by omega⟩ x

/-- **Section V Patrolling Forward Invariance Theorem (Application of Theorem 2 to Eq. (24),
p. 4)**:
For the 11-agent state space $\mathbb{R}^{22}$ and any $132$ primitive $C^1$ barriers
$h : \mathrm{Fin}\ 132 \to \mathbb{R}^{22} \to \mathbb{R}$, any feedback controller
$\mathbf{k} : \mathbb{R}^{22} \to \mathbb{R}^{22}$ satisfying the $p = 132$ combinatorial barrier
inequalities (16) on $\mathcal{D}$ with pivot `patrollingLogicTree.evalFn h` renders the 11-agent
patrolling safe set forward invariant on $\mathcal{D}$. -/
theorem patrolling_isForwardInvariantOn
    {f : EuclideanSpace ℝ (Fin 22) → EuclideanSpace ℝ (Fin 22)}
    {g : Fin 22 → EuclideanSpace ℝ (Fin 22) → EuclideanSpace ℝ (Fin 22)}
    {h : Fin 132 → EuclideanSpace ℝ (Fin 22) → ℝ} {α : ℝ → ℝ}
    {k_ctrl : EuclideanSpace ℝ (Fin 22) → EuclideanSpace ℝ (Fin 22)}
    {D : Set (EuclideanSpace ℝ (Fin 22))}
    (hh : ∀ k, ContDiff ℝ 1 (h k)) (hα : ODE.IsExtendedClassK α)
    (hBC : SatisfiesCombinatorialBarrierCondOn f g h (patrollingLogicTree.evalFn h) α k_ctrl D) :
    ODE.IsForwardInvariantOn (closedLoopField f g k_ctrl) D
      (ODE.superlevelSafeSet (patrollingLogicTree.evalFn h)) :=
  patrollingLogicTree.nestedLogicSafety_isForwardInvariantOn hh hα hBC

/-- **End-to-End 11-Agent Patrolling Safety Theorem (Section V, Eqs. (22)–(24), p. 4)**:
Given two separated $C^1$-defined L-shaped regions $L_1, L_2 \subset \mathbb{R}^2$ and any
feedback controller $\mathbf{k} : \mathbb{R}^{22} \to \mathbb{R}^{22}$ satisfying the $p = 132$
primitive barrier inequalities (16) on $\mathcal{D}$ with pivot `patrollingCBF`, every global
forward closed-loop trajectory $\mathbf{x}(t)$ starting in the safe set maintains, for all
$t \ge 0$:
1. $h(\mathbf{x}(t)) \ge 0$;
2. at least $4$ agents in $L_1$;
3. at least $4$ agents in $L_2$;
4. at most $3$ agents outside both $L_1$ and $L_2$. -/
theorem patrolling_endToEnd_safety
    {f : EuclideanSpace ℝ (Fin 22) → EuclideanSpace ℝ (Fin 22)}
    {g : Fin 22 → EuclideanSpace ℝ (Fin 22) → EuclideanSpace ℝ (Fin 22)}
    {h_L1 h_L2 : Fin 6 → EuclideanSpace ℝ (Fin 2) → ℝ} {α : ℝ → ℝ}
    {k_ctrl : EuclideanSpace ℝ (Fin 22) → EuclideanSpace ℝ (Fin 22)}
    {D : Set (EuclideanSpace ℝ (Fin 22))}
    (hh1 : ∀ k : Fin 6, ContDiff ℝ 1 (h_L1 k))
    (hh2 : ∀ k : Fin 6, ContDiff ℝ 1 (h_L2 k))
    (hsep : Disjoint (ODE.superlevelSafeSet (agentLShapeBarrier h_L1))
      (ODE.superlevelSafeSet (agentLShapeBarrier h_L2)))
    (hα : ODE.IsExtendedClassK α)
    (hBC : SatisfiesCombinatorialBarrierCondOn f g (patrollingPrimBarriers h_L1 h_L2)
      (patrollingLogicTree.evalFn (patrollingPrimBarriers h_L1 h_L2)) α k_ctrl D)
    {x₀ : EuclideanSpace ℝ (Fin 22)}
    (hx₀ : x₀ ∈ ODE.superlevelSafeSet
      (patrollingLogicTree.evalFn (patrollingPrimBarriers h_L1 h_L2)))
    {x : ℝ → EuclideanSpace ℝ (Fin 22)}
    (hx : ODE.IsGlobalForwardODESol (closedLoopField f g k_ctrl) D x₀ x)
    {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    let agents : Fin 11 → EuclideanSpace ℝ (Fin 2) :=
      fun j ↦ agentBlock (p := 11) (d := 2) j (x t)
    0 ≤ patrollingCBF h_L1 h_L2 agents ∧
    4 ≤ (Finset.univ.filter fun j : Fin 11 ↦ 0 ≤ agentLShapeBarrier h_L1 (agents j)).card ∧
    4 ≤ (Finset.univ.filter fun j : Fin 11 ↦ 0 ≤ agentLShapeBarrier h_L2 (agents j)).card ∧
    (Finset.univ.filter fun j : Fin 11 ↦
      agentLShapeBarrier h_L1 (agents j) < 0 ∧
        agentLShapeBarrier h_L2 (agents j) < 0).card ≤ 3 := by
  intro agents
  have hinv := patrolling_isForwardInvariantOn
    (contDiff_patrollingPrimBarriers hh1 hh2) hα hBC
  have hsafe_mem := hinv x₀ hx₀ x hx t ht
  rw [ODE.mem_superlevelSafeSet_iff, patrollingLogicTree_evalFn_eq_patrollingCBF] at hsafe_mem
  obtain ⟨hc1, hc2⟩ := (patrollingCBF_nonneg_iff h_L1 h_L2 agents).mp hsafe_mem
  exact ⟨hsafe_mem, hc1, hc2, card_agents_outside_both_LShapes_le_three hsep hsafe_mem⟩

private lemma shiftedPlanarLShape_contDiff (shift : EuclideanSpace ℝ (Fin 2)) (k : Fin 6) :
    ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 2) ↦ planarLShapePrimBarriers k (z - shift)) := by
  have hcoord : ∀ i : Fin 2,
      ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp i) := fun i ↦ by
    have hfun : (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp i) =
        innerSL ℝ (EuclideanSpace.single i (1 : ℝ)) := by
      funext z
      simp [innerSL_apply_apply, EuclideanSpace.inner_single_left]
    rw [hfun]
    exact (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff
  have hsub : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 2) ↦ z - shift) :=
    contDiff_id.sub contDiff_const
  have hprim : ContDiff ℝ 1 (planarLShapePrimBarriers k) := by
    fin_cases k <;>
      simp only [planarLShapePrimBarriers_def, planarBoxBarriers_def, planarCornerBarriers_def,
        Matrix.cons_val_zero, Fin.isValue, Fin.mk_one, Fin.zero_eta]
    · exact contDiff_const.sub (hcoord 0)
    · exact contDiff_const.sub (hcoord 1)
    · exact (hcoord 0).add contDiff_const
    · exact (hcoord 1).add contDiff_const
    · exact (hcoord 0).neg
    · exact (hcoord 1).neg
  exact hprim.comp hsub

private lemma agentLShapeBarrier_shifted_eq (shift z : EuclideanSpace ℝ (Fin 2)) :
    agentLShapeBarrier (fun k w ↦ planarLShapePrimBarriers k (w - shift)) z =
      planarLShapeCBF (z - shift) := by
  rw [agentLShapeBarrier_def, planarLShapeCBF_def, maxR_fin2_one_eq_min]
  simp only [planarLShapeLevel1_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  congr 1
  · rw [maxR_def, maxR_def]
    congr 1
    funext k
    fin_cases k <;> simp [planarLShapePrimBarriers_def]
  · rw [maxR_def, maxR_def]
    congr 1
    funext k
    fin_cases k <;> simp [planarLShapePrimBarriers_def]

/-- **Non-Vacuity Witness for Section V (Separated L-Shaped Regions and 11-Agent Safe
Configuration)**:
Translating the Example 3 L-shape `planarLShapePrimBarriers` to centers $(-3, 0)$ ($L_1$) and
$(3, 0)$ ($L_2$) yields $C^1$ primitive barriers whose L-shaped safe sets are disjoint, together
with an explicit 11-agent configuration $\mathbf{x}_0 \in \mathbb{R}^{22}$ (4 agents in $L_1$,
4 agents in $L_2$, and 3 agents at $(0, 0)$ outside both) satisfying the 3-level patrolling safe
set condition with the tight outside-agent count $3$. -/
theorem patrolling_separated_LShapes_nonvacuous :
    let c₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-3, 0]
    let c₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 0]
    let h_L1 : Fin 6 → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun k z ↦ planarLShapePrimBarriers k (z - c₁)
    let h_L2 : Fin 6 → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun k z ↦ planarLShapePrimBarriers k (z - c₂)
    let x₀_agents : Fin 11 → EuclideanSpace ℝ (Fin 2) := fun j ↦
      if j.val < 4 then WithLp.toLp 2 ![-3, 0]
      else if j.val < 8 then WithLp.toLp 2 ![3, 0]
      else WithLp.toLp 2 ![0, 0]
    let x₀ : EuclideanSpace ℝ (Fin 22) := stackAgents (p := 11) (d := 2) x₀_agents
    (∀ k : Fin 6, ContDiff ℝ 1 (h_L1 k)) ∧
    (∀ k : Fin 6, ContDiff ℝ 1 (h_L2 k)) ∧
    Disjoint (ODE.superlevelSafeSet (agentLShapeBarrier h_L1))
      (ODE.superlevelSafeSet (agentLShapeBarrier h_L2)) ∧
    x₀ ∈ ODE.superlevelSafeSet
      (patrollingLogicTree.evalFn (patrollingPrimBarriers h_L1 h_L2)) ∧
    (Finset.univ.filter fun j : Fin 11 ↦
      agentLShapeBarrier h_L1 (x₀_agents j) < 0 ∧
        agentLShapeBarrier h_L2 (x₀_agents j) < 0).card = 3 := by
  intro c₁ c₂ h_L1 h_L2 x₀_agents x₀
  have hL1_iff : ∀ z : EuclideanSpace ℝ (Fin 2),
      0 ≤ agentLShapeBarrier h_L1 z ↔
        (|z.ofLp 0 + 3| ≤ 1 ∧ |z.ofLp 1| ≤ 1) ∧ (z.ofLp 0 + 3 ≤ 0 ∨ z.ofLp 1 ≤ 0) := by
    intro z
    rw [agentLShapeBarrier_shifted_eq c₁ z, ← ODE.mem_superlevelSafeSet_iff,
      mem_safeSet_planarLShapeCBF_iff]
    simp [c₁, sub_neg_eq_add]
  have hL2_iff : ∀ z : EuclideanSpace ℝ (Fin 2),
      0 ≤ agentLShapeBarrier h_L2 z ↔
        (|z.ofLp 0 - 3| ≤ 1 ∧ |z.ofLp 1| ≤ 1) ∧ (z.ofLp 0 - 3 ≤ 0 ∨ z.ofLp 1 ≤ 0) := by
    intro z
    rw [agentLShapeBarrier_shifted_eq c₂ z, ← ODE.mem_superlevelSafeSet_iff,
      mem_safeSet_planarLShapeCBF_iff]
    simp [c₂]
  have hdisj : Disjoint (ODE.superlevelSafeSet (agentLShapeBarrier h_L1))
      (ODE.superlevelSafeSet (agentLShapeBarrier h_L2)) := by
    rw [Set.disjoint_left]
    intro z hz1 hz2
    have h1 := ((hL1_iff z).mp (ODE.mem_superlevelSafeSet_iff.mp hz1)).1.1
    have h2 := ((hL2_iff z).mp (ODE.mem_superlevelSafeSet_iff.mp hz2)).1.1
    rw [abs_le] at h1 h2
    linarith
  have hval1 : ∀ j : Fin 11,
      0 ≤ agentLShapeBarrier h_L1 (x₀_agents j) ↔ j.val < 4 := by
    intro j
    rw [hL1_iff]
    by_cases h4 : j.val < 4
    · simp only [x₀_agents, h4, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num
    · by_cases h8 : j.val < 8
      · simp only [x₀_agents, h4, h8, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, iff_false]
        norm_num
      · simp only [x₀_agents, h4, h8, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, iff_false]
        norm_num
  have hval2 : ∀ j : Fin 11,
      0 ≤ agentLShapeBarrier h_L2 (x₀_agents j) ↔ 4 ≤ j.val ∧ j.val < 8 := by
    intro j
    rw [hL2_iff]
    by_cases h4 : j.val < 4
    · have hnot : ¬ (4 ≤ j.val ∧ j.val < 8) := by omega
      simp only [x₀_agents, h4, hnot, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, iff_false]
      norm_num
    · by_cases h8 : j.val < 8
      · have hmem : 4 ≤ j.val ∧ j.val < 8 := by omega
        simp only [x₀_agents, h4, h8, hmem, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        norm_num
      · simp only [x₀_agents, h4, h8, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, and_false, iff_false]
        norm_num
  refine ⟨shiftedPlanarLShape_contDiff c₁, shiftedPlanarLShape_contDiff c₂, hdisj, ?_, ?_⟩
  · rw [ODE.mem_superlevelSafeSet_iff, patrollingLogicTree_evalFn_eq_patrollingCBF]
    have hblock : (fun j : Fin 11 ↦ agentBlock (p := 11) (d := 2) j x₀) = x₀_agents := by
      funext j
      exact agentBlock_stackAgents (p := 11) (d := 2) x₀_agents j
    rw [hblock, patrollingCBF_nonneg_iff]
    have hfilt1 : (Finset.univ.filter fun j : Fin 11 ↦ 0 ≤ agentLShapeBarrier h_L1 (x₀_agents j)) =
        Finset.univ.filter fun j : Fin 11 ↦ j.val < 4 := by
      ext j; simp [hval1]
    have hfilt2 : (Finset.univ.filter fun j : Fin 11 ↦ 0 ≤ agentLShapeBarrier h_L2 (x₀_agents j)) =
        Finset.univ.filter fun j : Fin 11 ↦ 4 ≤ j.val ∧ j.val < 8 := by
      ext j; simp [hval2]
    rw [hfilt1, hfilt2]
    decide
  · have hfilt_out : (Finset.univ.filter fun j : Fin 11 ↦
        agentLShapeBarrier h_L1 (x₀_agents j) < 0 ∧
          agentLShapeBarrier h_L2 (x₀_agents j) < 0) =
        Finset.univ.filter fun j : Fin 11 ↦ 8 ≤ j.val := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← not_le, hval1, hval2]
      omega
    rw [hfilt_out]
    decide

end MultiAgentPatrolling

end

end Papers.arxiv_2509_10716
