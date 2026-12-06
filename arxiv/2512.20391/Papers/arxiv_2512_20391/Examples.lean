module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg Schildbach,
   "Contingency Model-based Control (CMC) for Communicationless Cooperative
   Collision Avoidance in Robot Swarms", arXiv:2512.20391 (v1),
   https://arxiv.org/abs/2512.20391. Original paper copyright (c) 2025
   Georg Schildbach, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import Papers.arxiv_2512_20391.Analysis

/-!
# Quadratic Tracking Objectives and Five-Agent Closed-Loop Swarm Witness

Formalization of Section VII quadratic tracking objectives and joint intended-domain inhabitation
for Georg Schildbach, *Contingency Model-based Control (CMC) for Communicationless Cooperative
Collision Avoidance in Robot Swarms* (`arXiv:2512.20391v1`), proved under standard Lean axioms:

1. **Isotropic quadratic tracking objective**: diagonal weight matrix `cmcDiagWeightMatrix`,
   stage-and-terminal tracking cost `cmcQuadraticTrackingCost`, matrix quadratic-form identity
   `cmcQuadraticTrackingCost_eq_matrix_quadForm`, convexity `convexOn_cmcQuadraticTrackingCost`,
   continuity `continuous_cmcQuadraticTrackingCost` and
   `continuous_ftocpObjective_cmcQuadraticTrackingCost`, and parameter check
   `maxContingencyHorizon_table1`.
2. **Five-agent moving swarm witness**: a non-stationary five-agent swarm `table1SwarmInitState` in
   the compact convex arena $[0, 20]^d$ (`table1ArenaPosSet`) tracking distinct targets
   `table1SwarmTarget`, proving joint satisfaction of all standing assumptions, step-$0$ CMC
   solvability, and infinite-horizon closed-loop CMC recursive feasibility, persistent constraint
   satisfaction, and swarm-wide collision avoidance (`table1_fiveAgent_swarm_joint_witness`,
   specialized to $\mathbb{R}^3$ and $\mathbb{R}^2$).

## Main declarations

- `Papers.arxiv_2512_20391.cmcDiagWeightMatrix`,
  `Papers.arxiv_2512_20391.cmcQuadraticTrackingCost`,
  `Papers.arxiv_2512_20391.cmcQuadraticTrackingCost_eq_matrix_quadForm`,
  `Papers.arxiv_2512_20391.convexOn_cmcQuadraticTrackingCost`,
  `Papers.arxiv_2512_20391.continuous_cmcQuadraticTrackingCost`,
  `Papers.arxiv_2512_20391.continuous_ftocpObjective_cmcQuadraticTrackingCost`,
  `Papers.arxiv_2512_20391.maxContingencyHorizon_table1`.
- `Papers.arxiv_2512_20391.table1ArenaPosSet`,
  `Papers.arxiv_2512_20391.table1StateConstraintSet`,
  `Papers.arxiv_2512_20391.table1SwarmInitState`,
  `Papers.arxiv_2512_20391.table1SwarmTarget`,
  `Papers.arxiv_2512_20391.table1_fiveAgent_swarm_joint_witness`,
  `Papers.arxiv_2512_20391.table1_fiveAgent_swarm_joint_witness_three`,
  `Papers.arxiv_2512_20391.table1_fiveAgent_swarm_joint_witness_two`.

## Source correspondence

In `MultiAgentMPC_vf.tex` (`arXiv:2512.20391v1`):
- Section VII (`MultiAgentMPC_vf.tex:754-807`) and Theorem 12 (`MultiAgentMPC_vf.tex:694-696`):
  `cmcDiagWeightMatrix`, `cmcQuadraticTrackingCost`, `cmcQuadraticTrackingCost_eq_matrix_quadForm`,
  `convexOn_cmcQuadraticTrackingCost`, `continuous_cmcQuadraticTrackingCost`,
  `continuous_ftocpObjective_cmcQuadraticTrackingCost`, `maxContingencyHorizon_table1`,
  `table1ArenaPosSet`, `table1StateConstraintSet`, `table1SwarmInitState`, `table1SwarmTarget`,
  `table1_fiveAgent_swarm_joint_witness`, `table1_fiveAgent_swarm_joint_witness_three`,
  `table1_fiveAgent_swarm_joint_witness_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_20391

open Matrix

/-! ### Diagonal weight matrices, quadratic tracking cost, and benchmark horizon -/

section QuadraticTrackingCost

/-- Scalar-multiple diagonal weighting matrix $w I_d \in \mathbb{R}^{d \times d}$. -/
@[nolint defsWithUnderscore]
def cmcDiagWeightMatrix (d : ℕ) (w : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  w • (1 : Matrix (Fin d) (Fin d) ℝ)

theorem cmcDiagWeightMatrix_def (d : ℕ) (w : ℝ) :
    cmcDiagWeightMatrix d w = w • (1 : Matrix (Fin d) (Fin d) ℝ) := by rfl

@[simp, grind =] lemma cmcDiagWeightMatrix_mulVec {d : ℕ} (w : ℝ) (v : Fin d → ℝ) :
    cmcDiagWeightMatrix d w *ᵥ v = w • v := by simp [cmcDiagWeightMatrix_def, Matrix.smul_mulVec]

/-- Quadratic-form identity $\mathbf{x}^\top (w I_d) \mathbf{x} = w \|\mathbf{x}\|_2^2$. -/
theorem dotProduct_cmcDiagWeightMatrix_mulVec {d : ℕ} (w : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    dotProduct (x : Fin d → ℝ) (cmcDiagWeightMatrix d w *ᵥ (x : Fin d → ℝ)) = w * ‖x‖ ^ 2 := by
  rw [cmcDiagWeightMatrix_mulVec, dotProduct_smul, smul_eq_mul, EuclideanSpace.real_norm_sq_eq,
    dotProduct]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ (sq (x.ofLp i)).symm

/-- Isotropic quadratic stage-and-terminal tracking cost ($0$ terminal cost when $N = 0$). -/
@[nolint defsWithUnderscore]
noncomputable def cmcQuadraticTrackingCost {d N : ℕ} (R Q S_w : ℝ)
    (p_ref : EuclideanSpace ℝ (Fin d))
    (as : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → Fin d ⊕ Fin d → ℝ)) : ℝ :=
  (∑ i : Fin N, R * ‖as.1 i‖ ^ 2) + if h : 0 < N then
    let s_N := as.2 ⟨N - 1, Nat.sub_lt h Nat.one_pos⟩
    Q * ‖cmcVel s_N‖ ^ 2 + S_w * ‖cmcPos s_N - p_ref‖ ^ 2 else 0

theorem cmcQuadraticTrackingCost_def {d N : ℕ} (R Q S_w : ℝ) (p_ref : EuclideanSpace ℝ (Fin d))
    (as : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → Fin d ⊕ Fin d → ℝ)) :
    cmcQuadraticTrackingCost R Q S_w p_ref as = (∑ i : Fin N, R * ‖as.1 i‖ ^ 2) +
      if h : 0 < N then
        let s_N := as.2 ⟨N - 1, Nat.sub_lt h Nat.one_pos⟩
        Q * ‖cmcVel s_N‖ ^ 2 + S_w * ‖cmcPos s_N - p_ref‖ ^ 2 else 0 := by rfl

/-- Matrix quadratic-form representation of `cmcQuadraticTrackingCost` (`[NeZero N]`). -/
theorem cmcQuadraticTrackingCost_eq_matrix_quadForm {d N : ℕ} [NeZero N] (R Q S_w : ℝ)
    (p_ref : EuclideanSpace ℝ (Fin d))
    (as : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → Fin d ⊕ Fin d → ℝ)) :
    let s_N := as.2 ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩
    let v_N := cmcVel s_N
    let dp := cmcPos s_N - p_ref
    cmcQuadraticTrackingCost R Q S_w p_ref as =
      (∑ i : Fin N,
        dotProduct (as.1 i : Fin d → ℝ) (cmcDiagWeightMatrix d R *ᵥ (as.1 i : Fin d → ℝ))) +
      dotProduct (v_N : Fin d → ℝ) (cmcDiagWeightMatrix d Q *ᵥ (v_N : Fin d → ℝ)) +
      dotProduct (dp : Fin d → ℝ) (cmcDiagWeightMatrix d S_w *ᵥ (dp : Fin d → ℝ)) := by
  simp only [cmcQuadraticTrackingCost_def, NeZero.pos N, ↓reduceDIte,
    dotProduct_cmcDiagWeightMatrix_mulVec, add_assoc]

private lemma norm_sq_combo_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : E) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc : c₁ + c₂ = 1) :
    ‖c₁ • x + c₂ • y‖ ^ 2 ≤ c₁ * ‖x‖ ^ 2 + c₂ * ‖y‖ ^ 2 := by
  have htri : ‖c₁ • x + c₂ • y‖ ≤ c₁ * ‖x‖ + c₂ * ‖y‖ := by
    simpa [norm_smul, abs_of_nonneg hc₁, abs_of_nonneg hc₂] using norm_add_le (c₁ • x) (c₂ • y)
  have hsq : ‖c₁ • x + c₂ • y‖ ^ 2 ≤ (c₁ * ‖x‖ + c₂ * ‖y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hid : c₁ * ‖x‖ ^ 2 + c₂ * ‖y‖ ^ 2 - (c₁ * ‖x‖ + c₂ * ‖y‖) ^ 2 =
      c₁ * c₂ * (‖x‖ - ‖y‖) ^ 2 := by rw [show c₂ = 1 - c₁ by linarith]; ring
  linarith [show 0 ≤ c₁ * c₂ * (‖x‖ - ‖y‖) ^ 2 by positivity]

/-- Convexity of `cmcQuadraticTrackingCost` on `Set.univ` whenever $R, Q, S_w \ge 0$. -/
theorem convexOn_cmcQuadraticTrackingCost {d N : ℕ} {R Q S_w : ℝ}
    (hR : 0 ≤ R) (hQ : 0 ≤ Q) (hS : 0 ≤ S_w) (p_ref : EuclideanSpace ℝ (Fin d)) :
    ConvexOn ℝ Set.univ (cmcQuadraticTrackingCost (N := N) R Q S_w p_ref) := by
  refine ⟨convex_univ, fun x _ y _ c₁ c₂ hc₁ hc₂ hc ↦ ?_⟩
  simp only [cmcQuadraticTrackingCost_def, smul_eq_mul]
  have hsum : ∑ i : Fin N, R * ‖(c₁ • x + c₂ • y).1 i‖ ^ 2 ≤
      c₁ * (∑ i : Fin N, R * ‖x.1 i‖ ^ 2) + c₂ * ∑ i : Fin N, R * ‖y.1 i‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := mul_le_mul_of_nonneg_left (norm_sq_combo_le (x.1 i) (y.1 i) hc₁ hc₂ hc) hR
    simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply]; linarith
  split_ifs with hN
  · set idx : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
    have hvel : Q * ‖cmcVel ((c₁ • x + c₂ • y).2 idx)‖ ^ 2 ≤
        c₁ * (Q * ‖cmcVel (x.2 idx)‖ ^ 2) + c₂ * (Q * ‖cmcVel (y.2 idx)‖ ^ 2) := by
      rw [show cmcVel ((c₁ • x + c₂ • y).2 idx) = c₁ • cmcVel (x.2 idx) + c₂ • cmcVel (y.2 idx) by
        simp]
      linarith [mul_le_mul_of_nonneg_left
        (norm_sq_combo_le (cmcVel (x.2 idx)) (cmcVel (y.2 idx)) hc₁ hc₂ hc) hQ]
    have hp : cmcPos ((c₁ • x + c₂ • y).2 idx) - p_ref =
        c₁ • (cmcPos (x.2 idx) - p_ref) + c₂ • (cmcPos (y.2 idx) - p_ref) := by
      simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, cmcPos_add, cmcPos_smul,
        smul_sub]
      conv_lhs => enter [2]; rw [show p_ref = c₁ • p_ref + c₂ • p_ref by
        rw [← add_smul, hc, one_smul]]
      abel
    have hpos : S_w * ‖cmcPos ((c₁ • x + c₂ • y).2 idx) - p_ref‖ ^ 2 ≤
        c₁ * (S_w * ‖cmcPos (x.2 idx) - p_ref‖ ^ 2) +
          c₂ * (S_w * ‖cmcPos (y.2 idx) - p_ref‖ ^ 2) := by
      rw [hp]
      linarith [mul_le_mul_of_nonneg_left
        (norm_sq_combo_le (cmcPos (x.2 idx) - p_ref) (cmcPos (y.2 idx) - p_ref) hc₁ hc₂ hc) hS]
    linarith
  · linarith

private lemma continuous_sum_univ {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    {f : ι → X → ℝ} (hf : ∀ i, Continuous (f i)) : Continuous fun x ↦ ∑ i : ι, f i x := by
  classical
  exact Finset.univ.induction_on (motive := fun s ↦ Continuous fun x ↦ ∑ i ∈ s, f i x)
    continuous_const fun i s hi ih ↦ by simp only [Finset.sum_insert hi]; exact (hf i).add ih

/-- Continuity of `cmcQuadraticTrackingCost` on the product space of input and state sequences. -/
theorem continuous_cmcQuadraticTrackingCost {d N : ℕ} (R Q S_w : ℝ)
    (p_ref : EuclideanSpace ℝ (Fin d)) :
    Continuous (cmcQuadraticTrackingCost (N := N) R Q S_w p_ref) := by
  rw [funext fun as ↦ cmcQuadraticTrackingCost_def R Q S_w p_ref as]
  refine (continuous_sum_univ fun i ↦
    continuous_const.mul (((continuous_apply i).comp continuous_fst).norm.pow 2)).add ?_
  split_ifs with hN
  · set idx : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
    have hsN : Continuous fun as : (Fin N → EuclideanSpace ℝ (Fin d)) ×
        (Fin N → Fin d ⊕ Fin d → ℝ) ↦ as.2 idx := (continuous_apply idx).comp continuous_snd
    exact (continuous_const.mul ((continuous_cmcVel.comp hsN).norm.pow 2)).add
      (continuous_const.mul (((continuous_cmcPos.comp hsN).sub continuous_const).norm.pow 2))
  · exact continuous_const

/-- Continuity of the reduced FTOCP objective induced by `cmcQuadraticTrackingCost`. -/
theorem continuous_ftocpObjective_cmcQuadraticTrackingCost {d N : ℕ} (dt : ℝ)
    (s_k : Fin d ⊕ Fin d → ℝ) (R Q S_w : ℝ) (p_ref : EuclideanSpace ℝ (Fin d)) :
    Continuous (ftocpObjective dt s_k (cmcQuadraticTrackingCost (N := N) R Q S_w p_ref)) :=
  funext (ftocpObjective_def dt s_k (cmcQuadraticTrackingCost (N := N) R Q S_w p_ref)) ▸
    (continuous_cmcQuadraticTrackingCost R Q S_w p_ref).comp
      (continuous_id.prodMk (continuous_pi fun i ↦
        continuous_nominalPredState dt s_k (i.1 + 1)))

/-- Verification that $\bar{v} = 3$, $\bar{a} = 3$, and $\Delta t = 1/5$ yield $\tilde{N} = 5$. -/
theorem maxContingencyHorizon_table1 : maxContingencyHorizon (3 : ℝ) 3 (1 / 5) = 5 := by
  rw [maxContingencyHorizon_def, show (3 : ℝ) / (3 * (1 / 5)) = ((5 : ℕ) : ℝ) by norm_num,
    Nat.ceil_natCast]

end QuadraticTrackingCost

/-! ### Five-agent moving swarm witness on the compact rectangular arena $[0, 20]^d$ -/

section Table1FiveAgentSwarm

private lemma norm_smul_single_zero {d : ℕ} [NeZero d] (c : ℝ) :
    ‖c • (EuclideanSpace.single (0 : Fin d) (1 : ℝ))‖ = |c| := by
  rw [norm_smul, (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 0, mul_one,
    Real.norm_eq_abs]

private lemma dist_smul_single_zero {d : ℕ} [NeZero d] (a b : ℝ) :
    dist (a • (EuclideanSpace.single (0 : Fin d) (1 : ℝ)))
      (b • (EuclideanSpace.single (0 : Fin d) (1 : ℝ))) = |a - b| := by
  rw [dist_eq_norm, ← sub_smul, norm_smul_single_zero]

/-- Compact rectangular position constraint set $[0, 20]^d \subseteq \mathbb{R}^d$. -/
@[nolint defsWithUnderscore]
def table1ArenaPosSet (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {p | ∀ c : Fin d, p c ∈ Set.Icc 0 20}

theorem table1ArenaPosSet_def (d : ℕ) :
    table1ArenaPosSet d = {p | ∀ c : Fin d, p c ∈ Set.Icc 0 20} := by rfl

@[simp, grind =] lemma mem_table1ArenaPosSet_iff {d : ℕ} {p : EuclideanSpace ℝ (Fin d)} :
    p ∈ table1ArenaPosSet d ↔ ∀ c : Fin d, p c ∈ Set.Icc 0 20 := Iff.rfl

/-- Closedness of the rectangular arena $[0, 20]^d$ in `EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_table1ArenaPosSet (d : ℕ) : IsClosed (table1ArenaPosSet d) := by
  rw [table1ArenaPosSet_def, Set.ofPred_forall]
  exact isClosed_iInter fun c ↦
    isClosed_Icc.preimage ((continuous_apply c).comp (PiLp.continuous_ofLp 2 _))

/-- Convexity of the rectangular arena $[0, 20]^d$ over `ℝ`. -/
theorem convex_table1ArenaPosSet (d : ℕ) : Convex ℝ (table1ArenaPosSet d) := by
  rw [convex_iff_add_mem]; intro p₁ hp₁ p₂ hp₂ a b ha hb hab c
  exact convex_Icc (0 : ℝ) 20 (hp₁ c) (hp₂ c) ha hb hab

/-- Block state constraint set $\{\mathbf{s} \mid \mathbf{p} \in [0, 20]^d \land
\|\mathbf{v}\|_2 \le 3\}$. -/
@[nolint defsWithUnderscore]
def table1StateConstraintSet (d : ℕ) (_ : Fin 5) : Set (Fin d ⊕ Fin d → ℝ) :=
  cmcStateConstraintSet (table1ArenaPosSet d) 3

theorem table1StateConstraintSet_def (d : ℕ) (m : Fin 5) :
    table1StateConstraintSet d m = cmcStateConstraintSet (table1ArenaPosSet d) 3 := by rfl

/-- Closedness of `table1StateConstraintSet d m`. -/
theorem isClosed_table1StateConstraintSet (d : ℕ) (m : Fin 5) :
    IsClosed (table1StateConstraintSet d m) :=
  isClosed_cmcStateConstraintSet (isClosed_table1ArenaPosSet d) 3

/-- Convexity of `table1StateConstraintSet d m`. -/
theorem convex_table1StateConstraintSet (d : ℕ) (m : Fin 5) :
    Convex ℝ (table1StateConstraintSet d m) :=
  convex_cmcStateConstraintSet (convex_table1ArenaPosSet d) 3

/-- Initial non-stationary states for the five-agent swarm in $[0, 20]^d$. -/
@[nolint defsWithUnderscore]
noncomputable def table1SwarmInitState (d : ℕ) [NeZero d] (m : Fin 5) : Fin d ⊕ Fin d → ℝ :=
  cmcStateVec ((2 + 4 * (m.1 : ℝ)) • EuclideanSpace.single 0 1)
    ((3 / 5 : ℝ) • EuclideanSpace.single 0 1)

theorem table1SwarmInitState_def (d : ℕ) [NeZero d] (m : Fin 5) :
    table1SwarmInitState d m = cmcStateVec ((2 + 4 * (m.1 : ℝ)) • EuclideanSpace.single 0 1)
      ((3 / 5 : ℝ) • EuclideanSpace.single 0 1) := by rfl

/-- Distinct reference target points $(3 + 4m)\,\mathbf{e}_0$ in $[0, 20]^d$. -/
@[nolint defsWithUnderscore]
noncomputable def table1SwarmTarget (d : ℕ) [NeZero d] (m : Fin 5) : EuclideanSpace ℝ (Fin d) :=
  (3 + 4 * (m.1 : ℝ)) • EuclideanSpace.single 0 1

theorem table1SwarmTarget_def (d : ℕ) [NeZero d] (m : Fin 5) :
    table1SwarmTarget d m = (3 + 4 * (m.1 : ℝ)) • EuclideanSpace.single 0 1 := by rfl

/-- Injectivity of `table1SwarmTarget d`: all five agents track distinct target points. -/
theorem injective_table1SwarmTarget (d : ℕ) [NeZero d] :
    Function.Injective (table1SwarmTarget d) := fun _ _ hmj ↦ by
  have h0 := congr_arg (fun p : EuclideanSpace ℝ (Fin d) ↦ p 0) hmj
  simp only [table1SwarmTarget_def, PiLp.smul_apply, PiLp.single_apply, ↓reduceIte, smul_eq_mul,
    mul_one] at h0
  exact Fin.ext (Nat.cast_injective (R := ℝ) (by linarith))

/-- Explicit one-step braking input sequence on horizon $N = 12$ inside $[0, 20]^d$. -/
@[nolint defsWithUnderscore]
noncomputable def table1Step0WitnessInput (d : ℕ) [NeZero d] (l : Fin 12) :
    EuclideanSpace ℝ (Fin d) :=
  if l.1 = 0 then (-3 : ℝ) • EuclideanSpace.single 0 1 else 0

theorem table1Step0WitnessInput_def (d : ℕ) [NeZero d] (l : Fin 12) :
    table1Step0WitnessInput d l =
      if l.1 = 0 then (-3 : ℝ) • EuclideanSpace.single 0 1 else 0 := by rfl

private lemma smul_single_zero_mem_table1ArenaPosSet {d : ℕ} [NeZero d] {x : ℝ}
    (hx0 : 0 ≤ x) (hx20 : x ≤ 20) :
    x • EuclideanSpace.single (0 : Fin d) (1 : ℝ) ∈ table1ArenaPosSet d := fun c ↦ by
  simp only [PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
  split_ifs <;> [exact ⟨by linarith, by linarith⟩; exact ⟨by simp, by simp⟩]

private lemma contingencyHorizon_table1SwarmInitState {d : ℕ} [NeZero d] (m : Fin 5) :
    contingencyHorizon 3 (1 / 5) (cmcVel (table1SwarmInitState d m)) = 1 := by
  rw [table1SwarmInitState_def, cmcVel_cmcStateVec, contingencyHorizon_def, norm_smul_single_zero,
    show |(3 / 5 : ℝ)| / (3 * (1 / 5)) = ((1 : ℕ) : ℝ) by norm_num, Nat.ceil_natCast]

private lemma contingencyPos_table1SwarmInitState_of_pos {d : ℕ} [NeZero d] (m : Fin 5) {i : ℕ}
    (hi : 1 ≤ i) : contingencyPos 3 (1 / 5) (table1SwarmInitState d m) i =
      (2 + 4 * (m.1 : ℝ) + 3 / 50) • EuclideanSpace.single 0 1 := by
  have hhor := contingencyHorizon_table1SwarmInitState (d := d) m
  rw [contingencyPos_eq_of_le (by norm_num) (by norm_num) (by omega), hhor, contingencyPos_def,
    contingencyTraj_def, hhor, cmcPos_contingencyStepTraj_of_le (by norm_num) Nat.one_pos le_rfl,
    table1SwarmInitState_def, cmcPos_cmcStateVec, cmcVel_cmcStateVec, smul_smul, ← add_smul]
  congr 1; norm_num

private lemma isSwarmCollisionFree_contingencyPos_table1 {d : ℕ} [NeZero d] (i : ℕ) :
    IsSwarmCollisionFree 1 (fun m ↦ contingencyPos 3 (1 / 5) (table1SwarmInitState d m) i) := by
  rw [isSwarmCollisionFree_iff]; intro m j hmj
  have hne_nat : m.1 ≠ j.1 := fun h ↦ hmj (Fin.ext h)
  have hgap : (1 : ℝ) ≤ |(m.1 : ℝ) - (j.1 : ℝ)| := by
    rcases lt_or_gt_of_ne hne_nat with hlt | hgt
    · have hle : (m.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast hlt
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
    · have hle : (j.1 : ℝ) + 1 ≤ (m.1 : ℝ) := by exact_mod_cast hgt
      rw [abs_of_nonneg (by linarith)]; linarith
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · rw [isCollisionFreePair_iff, contingencyPos_zero, contingencyPos_zero,
      table1SwarmInitState_def, table1SwarmInitState_def, cmcPos_cmcStateVec, cmcPos_cmcStateVec,
      dist_smul_single_zero, show (2 + 4 * (m.1 : ℝ)) - (2 + 4 * (j.1 : ℝ)) =
        4 * ((m.1 : ℝ) - (j.1 : ℝ)) by ring, abs_mul, show |(4 : ℝ)| = 4 by norm_num]; linarith
  · rw [isCollisionFreePair_iff, contingencyPos_table1SwarmInitState_of_pos m hipos,
      contingencyPos_table1SwarmInitState_of_pos j hipos, dist_smul_single_zero,
      show (2 + 4 * (m.1 : ℝ) + 3 / 50) - (2 + 4 * (j.1 : ℝ) + 3 / 50) =
        4 * ((m.1 : ℝ) - (j.1 : ℝ)) by ring, abs_mul, show |(4 : ℝ)| = 4 by norm_num]; linarith

private lemma isFeasibleCMCBranch3c_table1Step0WitnessInput {d : ℕ} [NeZero d] (m : Fin 5) :
    IsFeasibleCMCBranch3c 1 3 (1 / 5) (table1StateConstraintSet d) (table1SwarmInitState d) m
      (table1Step0WitnessInput d) := by
  have hm_lt : (m.1 : ℝ) ≤ 4 := by exact_mod_cast Nat.le_of_lt_succ m.2
  have hm_nn : (0 : ℝ) ≤ m.1 := Nat.cast_nonneg m.1
  have hnom : ∀ k : ℕ, 1 ≤ k →
      nominalPredState (1 / 5) (table1SwarmInitState d m) (table1Step0WitnessInput d) k =
        cmcStateVec ((2 + 4 * (m.1 : ℝ) + 3 / 50) • EuclideanSpace.single 0 1) 0 := by
    intro k hk; obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk; induction n with
    | zero =>
      rw [Nat.add_zero, ← cmcStateVec_cmcPos_cmcVel (nominalPredState _ _ _ 1),
        cmcPos_nominalPredState_one, cmcVel_nominalPredState_one, ftocpFirstInput_of_neZero,
        table1SwarmInitState_def, cmcPos_cmcStateVec, cmcVel_cmcStateVec,
        table1Step0WitnessInput_def]
      simp only [Fin.val_zero, ↓reduceIte, smul_smul, add_assoc, ← add_smul]
      congr 1 <;> [congr 1; simp] <;> norm_num
    | succ n ih =>
      rw [Nat.add_succ, ← cmcStateVec_cmcPos_cmcVel (nominalPredState _ _ _ (1 + n + 1)),
        nominalPredState_def, cmcPos_doubleIntegratorRollout_succ,
        cmcVel_doubleIntegratorRollout_succ, ← nominalPredState_def,
        ih (Nat.le_add_right 1 n), cmcPos_cmcStateVec, cmcVel_cmcStateVec]
      by_cases hlt : 1 + n < 12 <;> simp [table1Step0WitnessInput_def, hlt]
  rw [isFeasibleCMCBranch3c_iff, isFeasibleFTOCP_iff, contingencyHorizon_table1SwarmInitState]
  refine ⟨⟨fun l ↦ ?_, fun i hi₁ _ ↦ ?_, fun i hi₁ hi₂ ↦ by omega, fun i hi₁ _ j hjm ↦ ?_⟩, ?_⟩
  · rw [table1Step0WitnessInput_def]; split_ifs <;> simp [norm_smul_single_zero]
  · rw [hnom i hi₁, table1StateConstraintSet_def, mem_cmcStateConstraintSet_iff,
      cmcPos_cmcStateVec, cmcVel_cmcStateVec]
    exact ⟨smul_single_zero_mem_table1ArenaPosSet (by linarith) (by linarith), by norm_num⟩
  · rw [Nat.sub_self, ftocpCtgState_eq_of_succ_le (1 / 5) hi₁,
      ← nominalPredState_one_eq_ftocpCtgState_one, hnom 1 le_rfl, cmcPos_cmcStateVec,
      ← contingencyPos_table1SwarmInitState_of_pos m hi₁, ctgAvoidanceHalfSpace_def,
      self_mem_bisectorHalfSpace_iff]
    exact isSwarmCollisionFree_iff.mp (isSwarmCollisionFree_contingencyPos_table1 i) hjm.symm
  · rw [hnom 1 le_rfl, cmcVel_cmcStateVec]; norm_num

/-- Joint intended-domain non-vacuity and closed-loop recursive-feasibility witness for a
five-agent moving swarm (`Fin 5`) in `EuclideanSpace ℝ (Fin d)` (`[NeZero d]`) under the simulation
parameters $\rho = 1$, $\Delta t = 1/5$, $\bar{v} = \bar{a} = 3$, $N = 12$, $\tilde{N} = 5$,
$R = 1$, $Q = 2$, and $S_w = 20$ on the compact convex arena $[0, 20]^d$. -/
theorem table1_fiveAgent_swarm_joint_witness {d : ℕ} [NeZero d] :
    (∀ m : Fin 5, IsClosed (table1StateConstraintSet d m) ∧ Convex ℝ (table1StateConstraintSet d m))
      ∧ (∀ (m : Fin 5) (N_hat : ℕ),
        Continuous (ftocpObjective (1 / 5) (table1SwarmInitState d m)
          (cmcQuadraticTrackingCost (N := 12) 1 2 20 (table1SwarmTarget d m))) ∧
        ConvexOn ℝ {a : Fin 12 → EuclideanSpace ℝ (Fin d) |
          IsFeasibleFTOCP 1 3 (1 / 5) (table1StateConstraintSet d) (table1SwarmInitState d) m
            N_hat a}
          (ftocpObjective (1 / 5) (table1SwarmInitState d m)
            (cmcQuadraticTrackingCost (N := 12) 1 2 20 (table1SwarmTarget d m)))) ∧
      ((∀ m : Fin 5, table1SwarmInitState d m ∈ table1StateConstraintSet d m ∧
          cmcVel (table1SwarmInitState d m) ≠ 0 ∧
          contingencyHorizon 3 (1 / 5) (cmcVel (table1SwarmInitState d m)) = 1 ∧
          contingencyHorizon 3 (1 / 5) (cmcVel (table1SwarmInitState d m)) ≤
            maxContingencyHorizon 3 3 (1 / 5)) ∧
        Function.Injective (table1SwarmTarget d) ∧
        IsSwarmCollisionFree 1 (fun m ↦ cmcPos (table1SwarmInitState d m)) ∧
        (∀ i : ℕ, IsSwarmCollisionFree 1
          (fun m ↦ contingencyPos 3 (1 / 5) (table1SwarmInitState d m) i))) ∧
      ∃ (s_traj : ℕ → Fin 5 → Fin d ⊕ Fin d → ℝ)
        (a_traj : ℕ → Fin 5 → Fin 12 → EuclideanSpace ℝ (Fin d)),
        s_traj 0 = table1SwarmInitState d ∧
        IsCMCClosedLoopTrajectory 1 3 (1 / 5) 5 (table1StateConstraintSet d)
          (fun _ m s_m ↦ ftocpObjective (1 / 5) s_m
            (cmcQuadraticTrackingCost (N := 12) 1 2 20 (table1SwarmTarget d m)))
          s_traj a_traj ∧
        (∀ k m, ∃ N_hat, IsConfirmedFTOCPStep 1 3 (1 / 5) (table1StateConstraintSet d)
          (s_traj k) m N_hat (a_traj k m)) ∧
        (∀ k m, s_traj k m ∈ table1StateConstraintSet d m) ∧
        ∀ k, IsSwarmCollisionFree 1 (fun m ↦ cmcPos (s_traj k m)) := by
  have hinit_mem : ∀ m : Fin 5, table1SwarmInitState d m ∈ table1StateConstraintSet d m := by
    intro m
    have hm_lt : (m.1 : ℝ) ≤ 4 := by exact_mod_cast Nat.le_of_lt_succ m.2
    have hm_nn : (0 : ℝ) ≤ m.1 := Nat.cast_nonneg m.1
    rw [table1StateConstraintSet_def, mem_cmcStateConstraintSet_iff, table1SwarmInitState_def,
      cmcPos_cmcStateVec, cmcVel_cmcStateVec, norm_smul_single_zero]
    exact ⟨smul_single_zero_mem_table1ArenaPosSet (by linarith) (by linarith), by norm_num⟩
  have hinit_cf : IsSwarmCollisionFree 1 (fun m ↦ cmcPos (table1SwarmInitState d m)) := by
    simpa only [contingencyPos_zero] using isSwarmCollisionFree_contingencyPos_table1 (d := d) 0
  have hstep0 : ∀ m : Fin 5, ∃ a_star, IsCMCAlgorithmStep 1 3 (1 / 5) 5
      (table1StateConstraintSet d) (table1SwarmInitState d) m
      (ftocpObjective (1 / 5) (table1SwarmInitState d m)
        (cmcQuadraticTrackingCost (N := 12) 1 2 20 (table1SwarmTarget d m))) a_star := fun m ↦
    exists_isCMCAlgorithmStep 5 (isClosed_table1StateConstraintSet d m)
      (continuous_ftocpObjective_cmcQuadraticTrackingCost (1 / 5) (table1SwarmInitState d m)
        1 2 20 (table1SwarmTarget d m))
      (Or.inl ⟨by rw [contingencyHorizon_table1SwarmInitState m],
        ⟨table1Step0WitnessInput d, isFeasibleCMCBranch3c_table1Step0WitnessInput m⟩⟩)
  refine ⟨fun m ↦ ⟨isClosed_table1StateConstraintSet d m, convex_table1StateConstraintSet d m⟩,
    fun m N_hat ↦ ⟨continuous_ftocpObjective_cmcQuadraticTrackingCost (1 / 5)
      (table1SwarmInitState d m) 1 2 20 (table1SwarmTarget d m),
      convexOn_ftocpObjective 1 3 (1 / 5) (table1StateConstraintSet d) (table1SwarmInitState d) m
        N_hat (convexOn_cmcQuadraticTrackingCost (by norm_num) (by norm_num) (by norm_num)
          (table1SwarmTarget d m)) (convex_table1StateConstraintSet d m)⟩,
    ⟨fun m ↦ ⟨hinit_mem m, ?_, contingencyHorizon_table1SwarmInitState m, ?_⟩,
      injective_table1SwarmTarget d, hinit_cf, isSwarmCollisionFree_contingencyPos_table1⟩, ?_⟩
  · intro hv0; have hnorm : ‖cmcVel (table1SwarmInitState d m)‖ = 3 / 5 := by
      rw [table1SwarmInitState_def, cmcVel_cmcStateVec, norm_smul_single_zero]; norm_num
    rw [hv0, norm_zero] at hnorm; norm_num at hnorm
  · rw [contingencyHorizon_table1SwarmInitState m, maxContingencyHorizon_table1]; decide
  · have hN : maxContingencyHorizon (3 : ℝ) 3 (1 / 5) + 1 ≤ 12 := by
      rw [maxContingencyHorizon_table1]; decide
    have hvel : ∀ (m : Fin 5) s, s ∈ table1StateConstraintSet d m → ‖cmcVel s‖ ≤ 3 :=
      fun _ _ hs ↦ by
        rw [table1StateConstraintSet_def, mem_cmcStateConstraintSet_iff] at hs
        exact hs.2
    obtain ⟨s_traj, a_traj, hs₀, htraj, hconf, hmem_succ, hcf_succ⟩ :=
      recursive_feasibility_ftocpObjective (N_tilde := 5)
        (J := fun _ m ↦ cmcQuadraticTrackingCost (N := 12) 1 2 20 (table1SwarmTarget d m))
        (by norm_num) (by norm_num) (by norm_num) hN hvel (isClosed_table1StateConstraintSet d)
        (fun _ m ↦ continuous_cmcQuadraticTrackingCost 1 2 20 (table1SwarmTarget d m)) hstep0
    refine ⟨s_traj, a_traj, hs₀, htraj, hconf, fun k m ↦ ?_, fun k ↦ ?_⟩
    · rcases k with _ | k
      · rw [hs₀]; exact hinit_mem m
      · exact hmem_succ k m
    · rcases k with _ | k
      · rw [hs₀]; exact hinit_cf
      · exact hcf_succ k

/-- Spatial ($\mathbb{R}^3$) specialization of `table1_fiveAgent_swarm_joint_witness`. -/
theorem table1_fiveAgent_swarm_joint_witness_three :
    (∀ m : Fin 5, IsClosed (table1StateConstraintSet 3 m) ∧ Convex ℝ (table1StateConstraintSet 3 m))
      ∧ (∀ (m : Fin 5) (N_hat : ℕ),
        Continuous (ftocpObjective (1 / 5) (table1SwarmInitState 3 m)
          (cmcQuadraticTrackingCost (N := 12) 1 2 20 (table1SwarmTarget 3 m))) ∧
        ConvexOn ℝ {a : Fin 12 → EuclideanSpace ℝ (Fin 3) |
          IsFeasibleFTOCP 1 3 (1 / 5) (table1StateConstraintSet 3) (table1SwarmInitState 3) m
            N_hat a}
          (ftocpObjective (1 / 5) (table1SwarmInitState 3 m)
            (cmcQuadraticTrackingCost (N := 12) 1 2 20 (table1SwarmTarget 3 m)))) ∧
      ((∀ m : Fin 5, table1SwarmInitState 3 m ∈ table1StateConstraintSet 3 m ∧
          cmcVel (table1SwarmInitState 3 m) ≠ 0 ∧
          contingencyHorizon 3 (1 / 5) (cmcVel (table1SwarmInitState 3 m)) = 1 ∧
          contingencyHorizon 3 (1 / 5) (cmcVel (table1SwarmInitState 3 m)) ≤
            maxContingencyHorizon 3 3 (1 / 5)) ∧
        Function.Injective (table1SwarmTarget 3) ∧
        IsSwarmCollisionFree 1 (fun m ↦ cmcPos (table1SwarmInitState 3 m)) ∧
        (∀ i : ℕ, IsSwarmCollisionFree 1
          (fun m ↦ contingencyPos 3 (1 / 5) (table1SwarmInitState 3 m) i))) ∧
      ∃ (s_traj : ℕ → Fin 5 → Fin 3 ⊕ Fin 3 → ℝ)
        (a_traj : ℕ → Fin 5 → Fin 12 → EuclideanSpace ℝ (Fin 3)),
        s_traj 0 = table1SwarmInitState 3 ∧
        IsCMCClosedLoopTrajectory 1 3 (1 / 5) 5 (table1StateConstraintSet 3)
          (fun _ m s_m ↦ ftocpObjective (1 / 5) s_m
            (cmcQuadraticTrackingCost (N := 12) 1 2 20 (table1SwarmTarget 3 m)))
          s_traj a_traj ∧
        (∀ k m, ∃ N_hat, IsConfirmedFTOCPStep 1 3 (1 / 5) (table1StateConstraintSet 3)
          (s_traj k) m N_hat (a_traj k m)) ∧
        (∀ k m, s_traj k m ∈ table1StateConstraintSet 3 m) ∧
        ∀ k, IsSwarmCollisionFree 1 (fun m ↦ cmcPos (s_traj k m)) :=
  table1_fiveAgent_swarm_joint_witness (d := 3)

/-- Planar ($\mathbb{R}^2$) specialization of `table1_fiveAgent_swarm_joint_witness`. -/
theorem table1_fiveAgent_swarm_joint_witness_two :
    (∀ m : Fin 5, IsClosed (table1StateConstraintSet 2 m) ∧ Convex ℝ (table1StateConstraintSet 2 m))
      ∧ (∀ (m : Fin 5) (N_hat : ℕ),
        Continuous (ftocpObjective (1 / 5) (table1SwarmInitState 2 m)
          (cmcQuadraticTrackingCost (N := 12) 1 2 20 (table1SwarmTarget 2 m))) ∧
        ConvexOn ℝ {a : Fin 12 → EuclideanSpace ℝ (Fin 2) |
          IsFeasibleFTOCP 1 3 (1 / 5) (table1StateConstraintSet 2) (table1SwarmInitState 2) m
            N_hat a}
          (ftocpObjective (1 / 5) (table1SwarmInitState 2 m)
            (cmcQuadraticTrackingCost (N := 12) 1 2 20 (table1SwarmTarget 2 m)))) ∧
      ((∀ m : Fin 5, table1SwarmInitState 2 m ∈ table1StateConstraintSet 2 m ∧
          cmcVel (table1SwarmInitState 2 m) ≠ 0 ∧
          contingencyHorizon 3 (1 / 5) (cmcVel (table1SwarmInitState 2 m)) = 1 ∧
          contingencyHorizon 3 (1 / 5) (cmcVel (table1SwarmInitState 2 m)) ≤
            maxContingencyHorizon 3 3 (1 / 5)) ∧
        Function.Injective (table1SwarmTarget 2) ∧
        IsSwarmCollisionFree 1 (fun m ↦ cmcPos (table1SwarmInitState 2 m)) ∧
        (∀ i : ℕ, IsSwarmCollisionFree 1
          (fun m ↦ contingencyPos 3 (1 / 5) (table1SwarmInitState 2 m) i))) ∧
      ∃ (s_traj : ℕ → Fin 5 → Fin 2 ⊕ Fin 2 → ℝ)
        (a_traj : ℕ → Fin 5 → Fin 12 → EuclideanSpace ℝ (Fin 2)),
        s_traj 0 = table1SwarmInitState 2 ∧
        IsCMCClosedLoopTrajectory 1 3 (1 / 5) 5 (table1StateConstraintSet 2)
          (fun _ m s_m ↦ ftocpObjective (1 / 5) s_m
            (cmcQuadraticTrackingCost (N := 12) 1 2 20 (table1SwarmTarget 2 m)))
          s_traj a_traj ∧
        (∀ k m, ∃ N_hat, IsConfirmedFTOCPStep 1 3 (1 / 5) (table1StateConstraintSet 2)
          (s_traj k) m N_hat (a_traj k m)) ∧
        (∀ k m, s_traj k m ∈ table1StateConstraintSet 2 m) ∧
        ∀ k, IsSwarmCollisionFree 1 (fun m ↦ cmcPos (s_traj k m)) :=
  table1_fiveAgent_swarm_joint_witness (d := 2)

end Table1FiveAgentSwarm

end Papers.arxiv_2512_20391
