module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Paulo Henrique Foganholo Biazetto,
Mirko Fiacchini, Christophe Prieur, and Gustavo Artur de Andrade, "Imitation Learning with
Safety and L2 Stability Certificates for Boundary Control of Reaction-Diffusion PDEs",
arXiv:2511.11997 (v1), https://arxiv.org/abs/2511.11997. Original paper copyright (c) 2025
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
Section 5). Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied. See
README.md.
-/

public import PaperLib.Optimization.Control.StateRollout
public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Order.Compact
public import Papers.arxiv_2511_11997.CanonicalEigenbasis
public import Papers.arxiv_2511_11997.ConvexSynthesis
public import Papers.arxiv_2511_11997.LyapunovLmiDefs
public import Papers.arxiv_2511_11997.LyapunovStability
public import Papers.arxiv_2511_11997.TwoLayerTanhBlocks
public import Papers.arxiv_2511_11997.TwoLayerTanhStability

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import TauCeti.Topology.Instances.Matrix

/-!
# Expert MPC Optimization and Certified `tanh` Controllers for Unstable Reaction–Diffusion PDEs

This module formalizes Section 5 (`main.tex` lines 1350–1523) of Biazetto, Fiacchini, Prieur, and
de Andrade (`arXiv:2511.11997v1`) under standard Lean axioms:

1. **Discrete-time constrained linear expert MPC** (`Dynamics.stateRollout`, `mpcCost`,
   `mpcFeasibleSet`, `convex_mpcFeasibleSet`, `convexOn_mpcCost`, `exists_isMinOn_mpcCost`,
   `section5_mpc_nonvacuous`): finite-horizon linear rollout on canonical `Dynamics.stateRollout`,
   convexity of polyhedral/convex state-input constraint sets, convexity of the positive
   semidefinite quadratic objective, attainment of an optimal expert control sequence under
   compactness of $\mathcal{U}$ and closedness of $\mathcal{Z}, \mathcal{Z}_f$, and non-vacuous
   Section 5 benchmark instantiation.
2. **Certified 2-layer, 10-neuron `tanh` controller for Section 5.A ($q_c = 24, \delta = 5,
   n_0 = 2$)** (`section5aStateBound`, `section5a_certified_tanh_controller_exists`,
   `nonvacuous_pde_closedLoop_l2_stability`): Cauchy pole placement on the two unstable canonical
   modes, joint satisfaction of positive definiteness, the core Lyapunov-sector LMI, both
   polyhedral state-constraint LMIs (`literalStateConstraintLMI` and `stateConstraintLMI`) on
   $|z_1| \le 2, |z_2| \le 40$, actuator safety $|u_\phi(Z)| \le 20$, linearized `SynthesisCertVars`
   recovery, full $L^2(0, 1)$ closed-loop exponential stabilization via `canonicalHilbertBasis`,
   and an explicit non-degenerate third-mode classical PDE closed-loop witness.
3. **Certified 3-mode `tanh` controller for Section 5.B ($q_c = 24, \delta = 1/10, n_0 = 3$)**
   (`section5bStateBound`, `section5b_certified_three_mode_tanh_controller_exists`): modal
   augmentation adding the third canonical mode on $|z_1| \le 2, |z_2| \le 40, |z_3| \le 40$ and
   synthesizing a certified non-zero 2-layer, 10-neuron-per-layer `tanh` `FeedforwardController
   3 1 2` together with its $L^2(0, 1)$ closed-loop stabilization bridge.

## Source correspondence

Anchored to `main.tex` (`arXiv:2511.11997v1`, Section 5):
- Lines 1412–1428, 1508: `mpcRollout_eq_controlTrajectory`, `mpcExtendControl`,
  `mpcRollout_linear_combo`, `mpcRollout_affine_combo`, `mpcCost`, `mpcFeasibleSet`,
  `convex_mpcFeasibleSet`, `convexOn_mpcCost`, `exists_isMinOn_mpcCost`, `section5_mpc_nonvacuous`.
- Section 5.A (lines 1431–1458, 1508): `section5aStateBound`,
  `section5a_certified_tanh_controller_exists`, `nonvacuous_pde_closedLoop_l2_stability`.
- Section 5.B (lines 1482–1508): `section5bStateBound`,
  `section5b_certified_three_mode_tanh_controller_exists`.
-/

public section

namespace Papers.arxiv_2511_11997

open Filter PaperLib Set Topology
open scoped Matrix

/-! ### 1. Discrete-time constrained linear expert MPC -/

/-- Exact identification of the discrete-time linear MPC rollout `Dynamics.stateRollout` with
canonical `Matrix.controlTrajectory`. -/
theorem mpcRollout_eq_controlTrajectory {n₀ nᵤ : ℕ} (Ad : Matrix (Fin n₀) (Fin n₀) ℝ)
    (Bd : Matrix (Fin n₀) (Fin nᵤ) ℝ) (Z₀ : Fin n₀ → ℝ) (uSeq : ℕ → Fin nᵤ → ℝ) :
    Dynamics.stateRollout (fun _ x v ↦ Ad *ᵥ x + Bd *ᵥ v) Z₀ uSeq =
      Matrix.controlTrajectory Ad Bd Z₀ uSeq :=
  Dynamics.stateRollout_linear_eq_controlTrajectory Ad Bd Z₀ uSeq

/-- Zero-extended infinite control sequence associated to a finite-horizon input
$u \in (\mathbb{R}^{n_u})^M$. -/
def mpcExtendControl {nᵤ M : ℕ} (u : Fin M → Fin nᵤ → ℝ) (k : ℕ) : Fin nᵤ → ℝ :=
  if h : k < M then u ⟨k, h⟩ else 0

theorem mpcExtendControl_def {nᵤ M : ℕ} (u : Fin M → Fin nᵤ → ℝ) (k : ℕ) :
    mpcExtendControl u k = if h : k < M then u ⟨k, h⟩ else 0 := by rfl

@[simp, grind =]
theorem mpcExtendControl_of_lt {nᵤ M : ℕ} (u : Fin M → Fin nᵤ → ℝ) {k : ℕ} (hk : k < M) :
    mpcExtendControl u k = u ⟨k, hk⟩ := by simp [mpcExtendControl_def, hk]

@[simp, grind =]
theorem mpcExtendControl_of_ge {nᵤ M : ℕ} (u : Fin M → Fin nᵤ → ℝ) {k : ℕ} (hk : M ≤ k) :
    mpcExtendControl u k = 0 := by simp [mpcExtendControl_def, not_lt.mpr hk]

/-- The discrete-time rollout `Dynamics.stateRollout` is linear in $(Z_0, u)$. -/
theorem mpcRollout_linear_combo {n₀ nᵤ : ℕ} (Ad : Matrix (Fin n₀) (Fin n₀) ℝ)
    (Bd : Matrix (Fin n₀) (Fin nᵤ) ℝ) (a b : ℝ) (Z₀ Z₀' : Fin n₀ → ℝ)
    (u u' : ℕ → Fin nᵤ → ℝ) (k : ℕ) :
    Dynamics.stateRollout (fun _ x v ↦ Ad *ᵥ x + Bd *ᵥ v) (a • Z₀ + b • Z₀') (a • u + b • u') k =
      a • Dynamics.stateRollout (fun _ x v ↦ Ad *ᵥ x + Bd *ᵥ v) Z₀ u k +
        b • Dynamics.stateRollout (fun _ x v ↦ Ad *ᵥ x + Bd *ᵥ v) Z₀' u' k := by
  simp only [mpcRollout_eq_controlTrajectory, Matrix.controlTrajectory_add,
    Matrix.controlTrajectory_smul]

/-- For fixed initial state $Z_0$, `Dynamics.stateRollout` preserves affine combinations
($a + b = 1$) of control sequences. -/
theorem mpcRollout_affine_combo {n₀ nᵤ : ℕ} (Ad : Matrix (Fin n₀) (Fin n₀) ℝ)
    (Bd : Matrix (Fin n₀) (Fin nᵤ) ℝ) {a b : ℝ} (hab : a + b = 1) (Z₀ : Fin n₀ → ℝ)
    (u u' : ℕ → Fin nᵤ → ℝ) (k : ℕ) :
    Dynamics.stateRollout (fun _ x v ↦ Ad *ᵥ x + Bd *ᵥ v) Z₀ (a • u + b • u') k =
      a • Dynamics.stateRollout (fun _ x v ↦ Ad *ᵥ x + Bd *ᵥ v) Z₀ u k +
        b • Dynamics.stateRollout (fun _ x v ↦ Ad *ᵥ x + Bd *ᵥ v) Z₀ u' k := by
  have hZ₀ : Z₀ = a • Z₀ + b • Z₀ := by
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination Z₀ i * hab.symm
  conv_lhs => rw [hZ₀]
  exact mpcRollout_linear_combo Ad Bd a b Z₀ Z₀ u u' k

private lemma mpcExtendControl_linear_combo {nᵤ M : ℕ} (a b : ℝ) (u v : Fin M → Fin nᵤ → ℝ) :
    mpcExtendControl (a • u + b • v) = a • mpcExtendControl u + b • mpcExtendControl v := by
  ext k i
  by_cases hk : k < M <;> simp [mpcExtendControl_def, hk]

/-- Finite-horizon quadratic MPC cost
$\sum_{k=0}^{M-1} (Z_k^T \bar{Q} Z_k + u_k^T \bar{R} u_k) + Z_M^T \bar{P} Z_M$. -/
def mpcCost {n₀ nᵤ M : ℕ} (Ad : Matrix (Fin n₀) (Fin n₀) ℝ) (Bd : Matrix (Fin n₀) (Fin nᵤ) ℝ)
    (Qbar : Matrix (Fin n₀) (Fin n₀) ℝ) (Rbar : Matrix (Fin nᵤ) (Fin nᵤ) ℝ)
    (Pbar : Matrix (Fin n₀) (Fin n₀) ℝ) (Z₀ : Fin n₀ → ℝ) (u : Fin M → Fin nᵤ → ℝ) : ℝ :=
  let Z := Dynamics.stateRollout (fun _ x v ↦ Ad *ᵥ x + Bd *ᵥ v) Z₀ (mpcExtendControl u)
  (∑ k : Fin M, (dotProduct (Z k.val) (Qbar *ᵥ Z k.val) + dotProduct (u k) (Rbar *ᵥ u k))) +
    dotProduct (Z M) (Pbar *ᵥ Z M)

theorem mpcCost_def {n₀ nᵤ M : ℕ} (Ad : Matrix (Fin n₀) (Fin n₀) ℝ)
    (Bd : Matrix (Fin n₀) (Fin nᵤ) ℝ) (Qbar : Matrix (Fin n₀) (Fin n₀) ℝ)
    (Rbar : Matrix (Fin nᵤ) (Fin nᵤ) ℝ) (Pbar : Matrix (Fin n₀) (Fin n₀) ℝ)
    (Z₀ : Fin n₀ → ℝ) (u : Fin M → Fin nᵤ → ℝ) :
    mpcCost Ad Bd Qbar Rbar Pbar Z₀ u =
      let Z := Dynamics.stateRollout (fun _ x v ↦ Ad *ᵥ x + Bd *ᵥ v) Z₀ (mpcExtendControl u)
      (∑ k : Fin M, (dotProduct (Z k.val) (Qbar *ᵥ Z k.val) + dotProduct (u k) (Rbar *ᵥ u k))) +
        dotProduct (Z M) (Pbar *ᵥ Z M) := by rfl

/-- Feasible control-sequence set of the finite-horizon constrained linear MPC problem:
$u_k \in \mathcal{U}$ and $Z_k \in \mathcal{Z}$ for $0 \le k < M$, and $Z_M \in \mathcal{Z}_f$. -/
def mpcFeasibleSet {n₀ nᵤ M : ℕ} (Ad : Matrix (Fin n₀) (Fin n₀) ℝ)
    (Bd : Matrix (Fin n₀) (Fin nᵤ) ℝ) (𝒰 : Set (Fin nᵤ → ℝ)) (𝒮 𝒮f : Set (Fin n₀ → ℝ))
    (Z₀ : Fin n₀ → ℝ) : Set (Fin M → Fin nᵤ → ℝ) :=
  {u | let Z := Dynamics.stateRollout (fun _ x v ↦ Ad *ᵥ x + Bd *ᵥ v) Z₀ (mpcExtendControl u)
    (∀ k : Fin M, u k ∈ 𝒰 ∧ Z k.val ∈ 𝒮) ∧ Z M ∈ 𝒮f}

@[simp, grind =]
theorem mem_mpcFeasibleSet_iff {n₀ nᵤ M : ℕ} {Ad : Matrix (Fin n₀) (Fin n₀) ℝ}
    {Bd : Matrix (Fin n₀) (Fin nᵤ) ℝ} {𝒰 : Set (Fin nᵤ → ℝ)} {𝒮 𝒮f : Set (Fin n₀ → ℝ)}
    {Z₀ : Fin n₀ → ℝ} {u : Fin M → Fin nᵤ → ℝ} :
    u ∈ mpcFeasibleSet Ad Bd 𝒰 𝒮 𝒮f Z₀ ↔
      (∀ k : Fin M, u k ∈ 𝒰 ∧
        Dynamics.stateRollout (fun _ x v ↦ Ad *ᵥ x + Bd *ᵥ v) Z₀
          (mpcExtendControl u) k.val ∈ 𝒮) ∧
        Dynamics.stateRollout (fun _ x v ↦ Ad *ᵥ x + Bd *ᵥ v) Z₀ (mpcExtendControl u) M ∈ 𝒮f := by
  rfl

/-- Convexity of the finite-horizon MPC feasible set when $\mathcal{U}, \mathcal{Z}, \mathcal{Z}_f$
are convex. -/
theorem convex_mpcFeasibleSet {n₀ nᵤ M : ℕ} (Ad : Matrix (Fin n₀) (Fin n₀) ℝ)
    (Bd : Matrix (Fin n₀) (Fin nᵤ) ℝ) {𝒰 : Set (Fin nᵤ → ℝ)} {𝒮 𝒮f : Set (Fin n₀ → ℝ)}
    (h𝒰 : Convex ℝ 𝒰) (h𝒮 : Convex ℝ 𝒮) (h𝒮f : Convex ℝ 𝒮f) (Z₀ : Fin n₀ → ℝ) :
    Convex ℝ (mpcFeasibleSet (M := M) Ad Bd 𝒰 𝒮 𝒮f Z₀) := by
  intro u hu v hv a b ha hb hab
  rw [mem_mpcFeasibleSet_iff] at hu hv ⊢
  have hroll : ∀ k : ℕ,
      Dynamics.stateRollout (fun _ x v ↦ Ad *ᵥ x + Bd *ᵥ v) Z₀
          (mpcExtendControl (a • u + b • v)) k =
        a • Dynamics.stateRollout (fun _ x v ↦ Ad *ᵥ x + Bd *ᵥ v) Z₀ (mpcExtendControl u) k +
          b • Dynamics.stateRollout (fun _ x v ↦ Ad *ᵥ x + Bd *ᵥ v) Z₀
            (mpcExtendControl v) k := fun k ↦ by
    rw [mpcExtendControl_linear_combo, mpcRollout_affine_combo Ad Bd hab]
  refine ⟨fun k ↦ ⟨h𝒰 (hu.1 k).1 (hv.1 k).1 ha hb hab, ?_⟩, ?_⟩
  · rw [hroll]; exact h𝒮 (hu.1 k).2 (hv.1 k).2 ha hb hab
  · rw [hroll]; exact h𝒮f hu.2 hv.2 ha hb hab

private lemma quadForm_convex_ineq {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (x y : Fin n → ℝ) :
    dotProduct (a • x + b • y) (Q *ᵥ (a • x + b • y)) ≤
      a * dotProduct x (Q *ᵥ x) + b * dotProduct y (Q *ᵥ y) := by
  have hsymm : ∀ u v : Fin n → ℝ, dotProduct u (Q *ᵥ v) = dotProduct v (Q *ᵥ u) := fun u v ↦ by
    have h := hQ.isHermitian
    rw [Matrix.isHermitian_iff_isSymm] at h
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h.eq, dotProduct_comm]
  have hnn : 0 ≤ a * b * dotProduct (x - y) (Q *ᵥ (x - y)) :=
    mul_nonneg (mul_nonneg ha hb) (by simpa using hQ.dotProduct_mulVec_nonneg (x - y))
  have hdiff : a * dotProduct x (Q *ᵥ x) + b * dotProduct y (Q *ᵥ y) -
      dotProduct (a • x + b • y) (Q *ᵥ (a • x + b • y)) =
      a * b * dotProduct (x - y) (Q *ᵥ (x - y)) := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_add,
      add_dotProduct, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, hsymm y x]
    have ha1 : a = 1 - b := by linarith
    rw [ha1]; ring
  linarith

/-- Convexity of the quadratic MPC objective `mpcCost` on `mpcFeasibleSet` under positive
semidefinite stage and terminal weights $\bar{Q}, \bar{R}, \bar{P} \succeq 0$. -/
theorem convexOn_mpcCost {n₀ nᵤ M : ℕ} (Ad : Matrix (Fin n₀) (Fin n₀) ℝ)
    (Bd : Matrix (Fin n₀) (Fin nᵤ) ℝ) {Qbar : Matrix (Fin n₀) (Fin n₀) ℝ}
    {Rbar : Matrix (Fin nᵤ) (Fin nᵤ) ℝ} {Pbar : Matrix (Fin n₀) (Fin n₀) ℝ}
    (hQ : Qbar.PosSemidef) (hR : Rbar.PosSemidef) (hP : Pbar.PosSemidef)
    {𝒰 : Set (Fin nᵤ → ℝ)} {𝒮 𝒮f : Set (Fin n₀ → ℝ)}
    (h𝒰 : Convex ℝ 𝒰) (h𝒮 : Convex ℝ 𝒮) (h𝒮f : Convex ℝ 𝒮f) (Z₀ : Fin n₀ → ℝ) :
    ConvexOn ℝ (mpcFeasibleSet (M := M) Ad Bd 𝒰 𝒮 𝒮f Z₀) (mpcCost Ad Bd Qbar Rbar Pbar Z₀) := by
  refine ⟨convex_mpcFeasibleSet Ad Bd h𝒰 h𝒮 h𝒮f Z₀, fun u _ v _ a b ha hb hab ↦ ?_⟩
  let roll : (Fin M → Fin nᵤ → ℝ) → ℕ → Fin n₀ → ℝ := fun w k ↦
    Dynamics.stateRollout (fun _ x y ↦ Ad *ᵥ x + Bd *ᵥ y) Z₀ (mpcExtendControl w) k
  have hroll : ∀ k : ℕ, roll (a • u + b • v) k = a • roll u k + b • roll v k := fun k ↦ by
    dsimp only [roll]; rw [mpcExtendControl_linear_combo, mpcRollout_affine_combo Ad Bd hab]
  simp only [mpcCost_def, smul_eq_mul]
  have hstage : ∀ k : Fin M,
      dotProduct (roll (a • u + b • v) k.val) (Qbar *ᵥ roll (a • u + b • v) k.val) +
        dotProduct ((a • u + b • v) k) (Rbar *ᵥ (a • u + b • v) k) ≤
      a * (dotProduct (roll u k.val) (Qbar *ᵥ roll u k.val) + dotProduct (u k) (Rbar *ᵥ u k)) +
        b * (dotProduct (roll v k.val) (Qbar *ᵥ roll v k.val) +
          dotProduct (v k) (Rbar *ᵥ v k)) := fun k ↦ by
    rw [hroll k.val]
    have hQk := quadForm_convex_ineq hQ ha hb hab (roll u k.val) (roll v k.val)
    have hRk := quadForm_convex_ineq hR ha hb hab (u k) (v k)
    have huk : (a • u + b • v) k = a • u k + b • v k := rfl
    rw [huk]
    linarith
  have hsum :
      (∑ k : Fin M, (dotProduct (roll (a • u + b • v) k.val)
          (Qbar *ᵥ roll (a • u + b • v) k.val) +
        dotProduct ((a • u + b • v) k) (Rbar *ᵥ (a • u + b • v) k))) ≤
      a * (∑ k : Fin M, (dotProduct (roll u k.val) (Qbar *ᵥ roll u k.val) +
          dotProduct (u k) (Rbar *ᵥ u k))) +
        b * (∑ k : Fin M, (dotProduct (roll v k.val) (Qbar *ᵥ roll v k.val) +
            dotProduct (v k) (Rbar *ᵥ v k))) := by
    calc _ ≤ _ := Finset.sum_le_sum fun k _ ↦ hstage k
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hterm : dotProduct (roll (a • u + b • v) M) (Pbar *ᵥ roll (a • u + b • v) M) ≤
      a * dotProduct (roll u M) (Pbar *ᵥ roll u M) +
        b * dotProduct (roll v M) (Pbar *ᵥ roll v M) := by
    rw [hroll M]
    exact quadForm_convex_ineq hP ha hb hab _ _
  exact add_le_add hsum hterm |>.trans_eq (by ring)

private lemma continuous_sum_univ {X : Type*} [TopologicalSpace X] :
    ∀ {m : ℕ} {f : Fin m → X → ℝ}, (∀ i, Continuous (f i)) →
      Continuous (fun x ↦ ∑ i : Fin m, f i x)
  | 0, _, _ => by simpa using continuous_const
  | m + 1, f, hf => by
    have h1 := continuous_sum_univ fun i : Fin m ↦ hf i.castSucc
    simpa only [Fin.sum_univ_castSucc, Function.comp_def] using
      continuous_add.comp (h1.prodMk (hf (Fin.last m)))

private lemma continuous_mpcRollout {n₀ nᵤ M : ℕ} (Ad : Matrix (Fin n₀) (Fin n₀) ℝ)
    (Bd : Matrix (Fin n₀) (Fin nᵤ) ℝ) (Z₀ : Fin n₀ → ℝ) (k : ℕ) :
    Continuous (fun u : Fin M → Fin nᵤ → ℝ ↦
      Dynamics.stateRollout (fun _ x v ↦ Ad *ᵥ x + Bd *ᵥ v) Z₀ (mpcExtendControl u) k) := by
  induction k with
  | zero =>
    simp only [Dynamics.stateRollout_zero]
    exact continuous_const
  | succ k ih =>
    have hmul : ∀ {p q : ℕ} (C : Matrix (Fin p) (Fin q) ℝ)
        {g : (Fin M → Fin nᵤ → ℝ) → Fin q → ℝ}, Continuous g →
        Continuous (fun u ↦ C *ᵥ g u) := by
      intro p q C g hg
      refine continuous_pi fun i ↦ continuous_sum_univ fun j ↦ ?_
      simpa only [Function.comp_def] using
        continuous_mul.comp (continuous_const.prodMk ((continuous_apply j).comp hg))
    have hu : Continuous (fun u : Fin M → Fin nᵤ → ℝ ↦ mpcExtendControl u k) := by
      by_cases hk : k < M
      · simpa [mpcExtendControl_def, hk] using continuous_apply (⟨k, hk⟩ : Fin M)
      · simpa [mpcExtendControl_def, hk] using continuous_const
    refine continuous_pi fun i ↦ ?_
    simpa only [Dynamics.stateRollout_succ, Pi.add_apply, Function.comp_def] using
      continuous_add.comp
        (((continuous_apply i).comp (hmul Ad ih)).prodMk ((continuous_apply i).comp (hmul Bd hu)))

private lemma continuous_quadForm {n : ℕ} {X : Type*} [TopologicalSpace X]
    (Q : Matrix (Fin n) (Fin n) ℝ) {g : X → Fin n → ℝ} (hg : Continuous g) :
    Continuous (fun x ↦ dotProduct (g x) (Q *ᵥ g x)) := by
  refine continuous_sum_univ fun i ↦ ?_
  have hrow : Continuous (fun x ↦ (Q *ᵥ g x) i) :=
    continuous_sum_univ fun j ↦ by
      simpa only [Function.comp_def] using
        continuous_mul.comp (continuous_const.prodMk ((continuous_apply j).comp hg))
  simpa only [Function.comp_def] using
    continuous_mul.comp (((continuous_apply i).comp hg).prodMk hrow)

/-- Existence of an optimal finite-horizon expert MPC control sequence whenever $\mathcal{U}$ is
compact, $\mathcal{Z}$ and $\mathcal{Z}_f$ are closed, and `mpcFeasibleSet` is nonempty. -/
theorem exists_isMinOn_mpcCost {n₀ nᵤ M : ℕ} (Ad : Matrix (Fin n₀) (Fin n₀) ℝ)
    (Bd : Matrix (Fin n₀) (Fin nᵤ) ℝ) (Qbar : Matrix (Fin n₀) (Fin n₀) ℝ)
    (Rbar : Matrix (Fin nᵤ) (Fin nᵤ) ℝ) (Pbar : Matrix (Fin n₀) (Fin n₀) ℝ)
    {𝒰 : Set (Fin nᵤ → ℝ)} {𝒮 𝒮f : Set (Fin n₀ → ℝ)} {Z₀ : Fin n₀ → ℝ}
    (h𝒰 : IsCompact 𝒰) (h𝒮 : IsClosed 𝒮) (h𝒮f : IsClosed 𝒮f)
    (hne : (mpcFeasibleSet (M := M) Ad Bd 𝒰 𝒮 𝒮f Z₀).Nonempty) :
    ∃ uStar ∈ mpcFeasibleSet (M := M) Ad Bd 𝒰 𝒮 𝒮f Z₀,
      IsMinOn (mpcCost Ad Bd Qbar Rbar Pbar Z₀)
        (mpcFeasibleSet (M := M) Ad Bd 𝒰 𝒮 𝒮f Z₀) uStar := by
  let K : Set (Fin M → Fin nᵤ → ℝ) := Set.pi Set.univ fun _ ↦ 𝒰
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ h𝒰
  let roll : (Fin M → Fin nᵤ → ℝ) → ℕ → Fin n₀ → ℝ := fun u k ↦
    Dynamics.stateRollout (fun _ x v ↦ Ad *ᵥ x + Bd *ᵥ v) Z₀ (mpcExtendControl u) k
  let S : Set (Fin M → Fin nᵤ → ℝ) :=
    (⋂ k : Fin M, (fun u ↦ roll u k.val) ⁻¹' 𝒮) ∩ (fun u ↦ roll u M) ⁻¹' 𝒮f
  have hS : IsClosed S :=
    (isClosed_iInter fun (k : Fin M) ↦ h𝒮.preimage (continuous_mpcRollout Ad Bd Z₀ k.val)).inter
      (h𝒮f.preimage (continuous_mpcRollout Ad Bd Z₀ M))
  have heq : mpcFeasibleSet (M := M) Ad Bd 𝒰 𝒮 𝒮f Z₀ = K ∩ S := by
    ext u
    simp only [mem_mpcFeasibleSet_iff, K, S, roll, Set.mem_inter_iff, Set.mem_univ_pi,
      Set.mem_iInter, Set.mem_preimage, forall_and]
    tauto
  have hcomp : IsCompact (mpcFeasibleSet (M := M) Ad Bd 𝒰 𝒮 𝒮f Z₀) := heq ▸ hK.inter_right hS
  have hcont : Continuous (mpcCost (M := M) Ad Bd Qbar Rbar Pbar Z₀) := by
    have hfun : mpcCost (M := M) Ad Bd Qbar Rbar Pbar Z₀ = fun u ↦
        (∑ k : Fin M, (dotProduct (roll u k.val) (Qbar *ᵥ roll u k.val) +
          dotProduct (u k) (Rbar *ᵥ u k))) +
        dotProduct (roll u M) (Pbar *ᵥ roll u M) :=
      funext fun u ↦ mpcCost_def Ad Bd Qbar Rbar Pbar Z₀ u
    rw [hfun]
    have hstg : Continuous (fun u : Fin M → Fin nᵤ → ℝ ↦
        ∑ k : Fin M, (dotProduct (roll u k.val) (Qbar *ᵥ roll u k.val) +
          dotProduct (u k) (Rbar *ᵥ u k))) :=
      continuous_sum_univ fun k ↦ by
        simpa only [Function.comp_def] using continuous_add.comp
          ((continuous_quadForm Qbar (continuous_mpcRollout Ad Bd Z₀ k.val)).prodMk
            (continuous_quadForm Rbar (continuous_apply k)))
    simpa only [Function.comp_def] using continuous_add.comp
      (hstg.prodMk (continuous_quadForm Pbar (continuous_mpcRollout Ad Bd Z₀ M)))
  exact hcomp.exists_isMinOn hne hcont.continuousOn

/-! ### 2. Section 5 state constraint bounds and non-vacuous MPC benchmark -/

/-- State constraint half-widths $[2, 40]^T$ for the two-mode Section 5.A benchmark
$\mathcal{Z} = \{z \in \mathbb{R}^2 : |z_1| \le 2, |z_2| \le 40\}$. -/
def section5aStateBound : Fin 2 → ℝ := ![2, 40]

theorem section5aStateBound_def : section5aStateBound = ![2, 40] := by rfl

@[simp, grind =]
theorem section5aStateBound_zero : section5aStateBound 0 = 2 := by rfl

@[simp, grind =]
theorem section5aStateBound_one : section5aStateBound 1 = 40 := by rfl

/-- State constraint half-widths $[2, 40, 40]^T$ for the three-mode Section 5.B benchmark
$\mathcal{Z}' = \{z \in \mathbb{R}^3 : |z_1| \le 2, |z_2| \le 40, |z_3| \le 40\}$. -/
def section5bStateBound : Fin 3 → ℝ := ![2, 40, 40]

theorem section5bStateBound_def : section5bStateBound = ![2, 40, 40] := by rfl

@[simp, grind =]
theorem section5bStateBound_zero : section5bStateBound 0 = 2 := by rfl

@[simp, grind =]
theorem section5bStateBound_one : section5bStateBound 1 = 40 := by rfl

@[simp, grind =]
theorem section5bStateBound_two : section5bStateBound 2 = 40 := by rfl

private lemma symmetricPolytope_one_eq_pi {n : ℕ} (s : Fin n → ℝ) :
    symmetricPolytope (1 : Matrix (Fin n) (Fin n) ℝ) s =
      Set.pi Set.univ fun i ↦ Set.Icc (-s i) (s i) := by
  ext Z
  simp only [mem_symmetricPolytope_iff, Matrix.one_mulVec, Set.mem_univ_pi, Set.mem_Icc]

/-- Non-vacuous Section 5 benchmark instantiation of the expert MPC problem ($M = 50$,
$\bar{Q} = 2 I_2$, $\bar{R} = 1$, $\mathcal{U} = [-20, 20]$,
$\mathcal{Z} = \{|z_1| \le 2, |z_2| \le 40\}$, nonzero initial condition $Z_0 = [1, 1]^T$):
establishes joint feasibility, convexity of the feasible set and quadratic cost, and attainment of
an optimal expert control sequence. -/
theorem section5_mpc_nonvacuous :
    let Ad : Matrix (Fin 2) (Fin 2) ℝ :=
      1 + (1 / 10000 : ℝ) • truncStateMatrix 2 canonicalEigenval 24
    let Bd : Matrix (Fin 2) (Fin 1) ℝ :=
      (1 / 10000 : ℝ) • truncInputMatrix 2 canonicalBeta
    let Qbar : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
    let Rbar : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Pbar : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
    let 𝒰 : Set (Fin 1 → ℝ) := symmetricPolytope (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ 20)
    let 𝒮 : Set (Fin 2 → ℝ) := symmetricPolytope (1 : Matrix (Fin 2) (Fin 2) ℝ) section5aStateBound
    let Z₀ : Fin 2 → ℝ := ![1, 1]
    Z₀ ≠ 0 ∧ Qbar.PosSemidef ∧ Rbar.PosSemidef ∧ Pbar.PosSemidef ∧
      IsCompact 𝒰 ∧ IsClosed 𝒮 ∧
      (mpcFeasibleSet (M := 50) Ad Bd 𝒰 𝒮 𝒮 Z₀).Nonempty ∧
      Convex ℝ (mpcFeasibleSet (M := 50) Ad Bd 𝒰 𝒮 𝒮 Z₀) ∧
      ConvexOn ℝ (mpcFeasibleSet (M := 50) Ad Bd 𝒰 𝒮 𝒮 Z₀) (mpcCost Ad Bd Qbar Rbar Pbar Z₀) ∧
      ∃ uStar ∈ mpcFeasibleSet (M := 50) Ad Bd 𝒰 𝒮 𝒮 Z₀,
        IsMinOn (mpcCost Ad Bd Qbar Rbar Pbar Z₀)
          (mpcFeasibleSet (M := 50) Ad Bd 𝒰 𝒮 𝒮 Z₀) uStar := by
  intro Ad Bd Qbar Rbar Pbar 𝒰 𝒮 Z₀
  have hZ₀_ne : Z₀ ≠ 0 := fun h ↦ by simpa [Z₀] using congrFun h 0
  have hQ_psd : Qbar.PosSemidef := by
    dsimp only [Qbar]; exact (Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 2)).posSemidef
  have hR_psd : Rbar.PosSemidef := by dsimp only [Rbar]; exact Matrix.PosDef.one.posSemidef
  have hP_psd : Pbar.PosSemidef := hQ_psd
  have h𝒰_pi : 𝒰 = Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc (-20 : ℝ) 20 := by
    dsimp only [𝒰]; exact symmetricPolytope_one_eq_pi (fun _ : Fin 1 ↦ (20 : ℝ))
  have h𝒮_pi : 𝒮 = Set.pi Set.univ fun i ↦ Set.Icc (-section5aStateBound i)
      (section5aStateBound i) := by
    dsimp only [𝒮]; exact symmetricPolytope_one_eq_pi section5aStateBound
  have h𝒰_conv : Convex ℝ 𝒰 := by rw [h𝒰_pi]; exact convex_pi fun _ _ ↦ convex_Icc _ _
  have h𝒮_conv : Convex ℝ 𝒮 := by rw [h𝒮_pi]; exact convex_pi fun _ _ ↦ convex_Icc _ _
  have h𝒰_comp : IsCompact 𝒰 := by rw [h𝒰_pi]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  have h𝒮_closed : IsClosed 𝒮 := by rw [h𝒮_pi]; exact isClosed_set_pi fun _ _ ↦ isClosed_Icc
  let u0 : Fin 50 → Fin 1 → ℝ := 0
  have hzero_ext : ∀ k : ℕ, mpcExtendControl u0 k = 0 := fun k ↦ by
    by_cases hk : k < 50
    · rw [mpcExtendControl_of_lt _ hk]; rfl
    · rw [mpcExtendControl_of_ge _ (not_lt.mp hk)]
  let α : Fin 2 → ℝ := fun i ↦ 1 + (1 / 10000 : ℝ) * (-canonicalEigenval i.val + 24)
  have hα_bnd : ∀ i : Fin 2, 1 ≤ α i ∧ α i ≤ 101 / 100 := fun i ↦ by
    have hlam_pos : 0 < canonicalEigenval i.val := canonicalEigenval_pos i.val
    have hunst : 0 < -canonicalEigenval i.val + 24 := by
      fin_cases i
      · exact section5_unstable_modes.1
      · exact section5_unstable_modes.2
    dsimp only [α]
    constructor <;> linarith
  have hroll_zero : ∀ k : ℕ, ∀ i : Fin 2,
      Dynamics.stateRollout (fun _ x v ↦ Ad *ᵥ x + Bd *ᵥ v) Z₀
        (mpcExtendControl u0) k i = (α i) ^ k := by
    intro k
    induction k with
    | zero =>
      intro i
      fin_cases i <;> simp [Z₀, Dynamics.stateRollout_zero]
    | succ k ih =>
      intro i
      rw [Dynamics.stateRollout_succ, hzero_ext k, Matrix.mulVec_zero, add_zero]
      have hAd : (Ad *ᵥ Dynamics.stateRollout (fun _ x v ↦ Ad *ᵥ x + Bd *ᵥ v) Z₀
          (mpcExtendControl u0) k) i =
          α i * Dynamics.stateRollout (fun _ x v ↦ Ad *ᵥ x + Bd *ᵥ v) Z₀
            (mpcExtendControl u0) k i := by
        dsimp only [Ad]
        rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, truncStateMatrix_def, Matrix.mulVec_diagonal]
        dsimp only [α]
        ring
      rw [hAd, ih i, pow_succ']
  have hpow_le : ∀ k ≤ 50, ∀ i : Fin 2, 0 ≤ (α i) ^ k ∧ (α i) ^ k ≤ 2 := by
    intro k hk i
    obtain ⟨h1, h2⟩ := hα_bnd i
    have hnn : 0 ≤ α i := by linarith
    refine ⟨pow_nonneg hnn k, ?_⟩
    have hpow1 : (α i) ^ k ≤ (101 / 100 : ℝ) ^ k := pow_le_pow_left₀ hnn h2 k
    have hpow2 : (101 / 100 : ℝ) ^ k ≤ (101 / 100 : ℝ) ^ 50 :=
      pow_le_pow_right₀ (by norm_num) hk
    have h5 : (101 / 100 : ℝ) ^ 5 ≤ 106 / 100 := by norm_num
    have h25 : (101 / 100 : ℝ) ^ 25 ≤ (106 / 100 : ℝ) ^ 5 := by
      calc (101 / 100 : ℝ) ^ 25 = ((101 / 100 : ℝ) ^ 5) ^ 5 := by ring
        _ ≤ (106 / 100 : ℝ) ^ 5 := pow_le_pow_left₀ (by positivity) h5 5
    have h25_ub : (106 / 100 : ℝ) ^ 5 ≤ 135 / 100 := by norm_num
    have h50 : (101 / 100 : ℝ) ^ 50 ≤ 2 := by
      have h25' : (101 / 100 : ℝ) ^ 25 ≤ 135 / 100 := h25.trans h25_ub
      calc (101 / 100 : ℝ) ^ 50 = ((101 / 100 : ℝ) ^ 25) ^ 2 := by ring
        _ ≤ (135 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h25' 2
        _ ≤ 2 := by norm_num
    exact hpow1.trans (hpow2.trans h50)
  have hzero_mem : u0 ∈ mpcFeasibleSet (M := 50) Ad Bd 𝒰 𝒮 𝒮 Z₀ := by
    rw [mem_mpcFeasibleSet_iff]
    refine ⟨fun k ↦ ⟨?_, ?_⟩, ?_⟩
    · dsimp only [𝒰]; rw [mem_symmetricPolytope_iff]
      intro r; simp [u0, Matrix.mulVec_zero]
    · dsimp only [𝒮]; rw [mem_symmetricPolytope_iff]
      intro i
      rw [Matrix.one_mulVec, hroll_zero k.val i]
      fin_cases i
      · obtain ⟨hnn, hle⟩ := hpow_le k.val k.isLt.le 0
        change -section5aStateBound 0 ≤ α 0 ^ k.val ∧ α 0 ^ k.val ≤ section5aStateBound 0
        rw [section5aStateBound_zero]
        exact ⟨(by norm_num : (-2 : ℝ) ≤ 0).trans hnn, hle⟩
      · obtain ⟨hnn, hle⟩ := hpow_le k.val k.isLt.le 1
        change -section5aStateBound 1 ≤ α 1 ^ k.val ∧ α 1 ^ k.val ≤ section5aStateBound 1
        rw [section5aStateBound_one]
        exact ⟨(by norm_num : (-40 : ℝ) ≤ 0).trans hnn, hle.trans (by norm_num)⟩
    · dsimp only [𝒮]; rw [mem_symmetricPolytope_iff]
      intro i
      rw [Matrix.one_mulVec, hroll_zero 50 i]
      fin_cases i
      · obtain ⟨hnn, hle⟩ := hpow_le 50 le_rfl 0
        change -section5aStateBound 0 ≤ α 0 ^ 50 ∧ α 0 ^ 50 ≤ section5aStateBound 0
        rw [section5aStateBound_zero]
        exact ⟨(by norm_num : (-2 : ℝ) ≤ 0).trans hnn, hle⟩
      · obtain ⟨hnn, hle⟩ := hpow_le 50 le_rfl 1
        change -section5aStateBound 1 ≤ α 1 ^ 50 ∧ α 1 ^ 50 ≤ section5aStateBound 1
        rw [section5aStateBound_one]
        exact ⟨(by norm_num : (-40 : ℝ) ≤ 0).trans hnn, hle.trans (by norm_num)⟩
  have hne : (mpcFeasibleSet (M := 50) Ad Bd 𝒰 𝒮 𝒮 Z₀).Nonempty := ⟨u0, hzero_mem⟩
  refine ⟨hZ₀_ne, hQ_psd, hR_psd, hP_psd, h𝒰_comp, h𝒮_closed, hne,
    convex_mpcFeasibleSet Ad Bd h𝒰_conv h𝒮_conv h𝒮_conv Z₀,
    convexOn_mpcCost Ad Bd hQ_psd hR_psd hP_psd h𝒰_conv h𝒮_conv h𝒮_conv Z₀,
    exists_isMinOn_mpcCost Ad Bd Qbar Rbar Pbar h𝒰_comp h𝒮_closed h𝒮_closed hne⟩

/-! ### 3. Symbolic Cauchy pole placement and Section 5.A / 5.B joint certificates -/

private lemma cauchyPolePlacement_diag {n₀ : ℕ} (hn₀ : 0 < n₀)
    (a b μ : Fin n₀ → ℝ) (hab : ∀ i j, a i + μ j ≠ 0) :
    let V : Matrix (Fin n₀) (Fin n₀) ℝ := Matrix.of fun i j ↦ b i / (a i + μ j)
    V.det ≠ 0 →
    ∃ (K : Matrix (Fin 1) (Fin n₀) ℝ) (W : Matrix (Fin n₀) (Fin n₀) ℝ),
      K ≠ 0 ∧ W * V = 1 ∧
      (Matrix.diagonal a + (Matrix.of fun i (_ : Fin 1) ↦ b i) * K) * V =
        V * Matrix.diagonal (fun j ↦ -μ j) := by
  intro V hdet
  have hunit : IsUnit V.det := isUnit_iff_ne_zero.mpr hdet
  let W : Matrix (Fin n₀) (Fin n₀) ℝ := V⁻¹
  have hWV : W * V = 1 := Matrix.nonsing_inv_mul V hunit
  let ones : Matrix (Fin 1) (Fin n₀) ℝ := Matrix.of fun _ _ ↦ -1
  let K : Matrix (Fin 1) (Fin n₀) ℝ := ones * W
  have hKV : K * V = ones := by dsimp only [K]; rw [Matrix.mul_assoc, hWV, Matrix.mul_one]
  have hK_ne : K ≠ 0 := fun hK0 ↦ by
    have h0 : (K * V) 0 ⟨0, hn₀⟩ = 0 := by rw [hK0, Matrix.zero_mul, Matrix.zero_apply]
    rw [hKV] at h0
    have hone : ones 0 ⟨0, hn₀⟩ = -1 := rfl
    linarith
  refine ⟨K, W, hK_ne, hWV, ?_⟩
  rw [Matrix.add_mul, Matrix.mul_assoc, hKV]
  ext i j
  rw [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.mul_apply,
    Fin.sum_univ_one]
  simp only [Matrix.of_apply, V, ones]
  field_simp [hab i j]
  ring

private lemma det_cauchy2_ne_zero (a b μ : Fin 2 → ℝ)
    (hab : ∀ i j, a i + μ j ≠ 0) (hb0 : b 0 ≠ 0) (hb1 : b 1 ≠ 0)
    (ha : a 0 ≠ a 1) (hμ : μ 0 ≠ μ 1) :
    (Matrix.of fun i j ↦ b i / (a i + μ j)).det ≠ 0 := by
  let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ b i / (a i + μ j)
  have hid : V.det * ((a 0 + μ 0) * (a 1 + μ 1) * (a 0 + μ 1) * (a 1 + μ 0)) =
      b 0 * b 1 * (a 1 - a 0) * (μ 1 - μ 0) := by
    rw [Matrix.det_fin_two]
    simp only [V, Matrix.of_apply]
    field_simp [hab 0 0, hab 1 1, hab 0 1, hab 1 0]
    ring
  intro hdet
  rw [hdet, zero_mul] at hid
  have hrhs : b 0 * b 1 * (a 1 - a 0) * (μ 1 - μ 0) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hb0 hb1) (sub_ne_zero.mpr ha.symm))
      (sub_ne_zero.mpr hμ.symm)
  exact hrhs hid.symm

private lemma det_cauchy3_ne_zero (a b μ : Fin 3 → ℝ)
    (hab : ∀ i j, a i + μ j ≠ 0) (hb0 : b 0 ≠ 0) (hb1 : b 1 ≠ 0) (hb2 : b 2 ≠ 0)
    (ha01 : a 0 ≠ a 1) (ha02 : a 0 ≠ a 2) (ha12 : a 1 ≠ a 2)
    (hμ01 : μ 0 ≠ μ 1) (hμ02 : μ 0 ≠ μ 2) (hμ12 : μ 1 ≠ μ 2) :
    (Matrix.of fun i j ↦ b i / (a i + μ j)).det ≠ 0 := by
  let V : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ b i / (a i + μ j)
  let C : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ 1 / (a i + μ j)
  have hVC : V.det = b 0 * b 1 * b 2 * C.det := by
    rw [Matrix.det_fin_three, Matrix.det_fin_three]
    simp only [V, C, Matrix.of_apply]
    ring
  let D : ℝ :=
    ((a 0 + μ 0) * (a 0 + μ 1) * (a 0 + μ 2)) *
      ((a 1 + μ 0) * (a 1 + μ 1) * (a 1 + μ 2)) *
      ((a 2 + μ 0) * (a 2 + μ 1) * (a 2 + μ 2))
  have hid : C.det * D =
      (a 1 - a 0) * (a 2 - a 0) * (a 2 - a 1) *
        (μ 1 - μ 0) * (μ 2 - μ 0) * (μ 2 - μ 1) := by
    rw [Matrix.det_fin_three]
    simp only [C, Matrix.of_apply, D]
    field_simp [hab 0 0, hab 0 1, hab 0 2, hab 1 0, hab 1 1, hab 1 2, hab 2 0, hab 2 1, hab 2 2]
    ring
  intro hdet
  rw [hdet] at hVC
  have hC0 : C.det = 0 := by
    have hmul : b 0 * b 1 * b 2 ≠ 0 := mul_ne_zero (mul_ne_zero hb0 hb1) hb2
    exact (mul_eq_zero.mp hVC.symm).resolve_left hmul
  rw [hC0, zero_mul] at hid
  have hrhs :
      (a 1 - a 0) * (a 2 - a 0) * (a 2 - a 1) *
        (μ 1 - μ 0) * (μ 2 - μ 0) * (μ 2 - μ 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (sub_ne_zero.mpr ha01.symm) (sub_ne_zero.mpr ha02.symm))
      (sub_ne_zero.mpr ha12.symm)) (sub_ne_zero.mpr hμ01.symm))
      (sub_ne_zero.mpr hμ02.symm)) (sub_ne_zero.mpr hμ12.symm)
  exact hrhs hid.symm

private lemma twoLayerTanhController_shiftedTanhNormalizedBlock_eq {n₀ : ℕ}
    (K : Matrix (Fin 1) (Fin n₀) ℝ) (ε : ℝ) (zMin zMax : Fin n₀ → ℝ) :
    (twoLayerTanhController K ε).toIsolated.shiftedTanhNormalizedBlock
        (twoLayerTanhController K ε).isStrictLowerTriangular_toIsolated zMin zMax =
      (twoLayerTanhController K ε).toIsolated.tanhNormalizedBlock zMin zMax := by
  let nn := twoLayerTanhController K ε
  obtain ⟨_, hvb⟩ := nn.toIsolated_zero_biases (twoLayerTanhController_b K ε)
    (twoLayerTanhController_bOut K ε)
  have hφ0 : nn.toIsolated.φ 0 = 0 := by
    rw [nn.toIsolated_φ, twoLayerTanhController_φ, Real.tanh_zero]
  exact nn.toIsolated.shiftedTanhNormalizedBlock_zero nn.isStrictLowerTriangular_toIsolated
    hvb hφ0 zMin zMax

/-- Joint Section 5.A stability, safety, convex synthesis recovery, and infinite-dimensional
$L^2(0, 1)$ closed-loop exponential stabilization certificate ($q_c = 24$, $\delta = 5$,
$n_0 = 2$, $\tau = 1/10$, $|z_1| \le 2$, $|z_2| \le 40$, $|u_\phi| \le 20$) for a genuinely
non-zero 2-layer, 10-neuron-per-layer `tanh` `FeedforwardController 2 1 2`. -/
theorem section5a_certified_tanh_controller_exists :
    let qc : ℝ := 24
    let δ : ℝ := 5
    let τ : ℝ := 1 / 10
    let A := truncStateMatrix 2 canonicalEigenval qc
    let B := truncInputMatrix 2 canonicalBeta
    let zMax := section5aStateBound
    ∃ (K : Matrix (Fin 1) (Fin 2) ℝ) (ε : ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ)
      (lam : Fin 20 → ℝ) (v : SynthesisCertVars 2 1 20),
      0 < ε ∧
      let nn := twoLayerTanhController K ε
      let lam20 : Fin nn.totalNeurons → ℝ :=
        fun i ↦ lam ⟨i.val, i.isLt.trans_eq (twoLayerTanhController_totalNeurons K ε)⟩
      let v20 : SynthesisCertVars 2 1 nn.totalNeurons :=
        let h2 : Fin nn.totalNeurons → ℝ :=
          fun i ↦ v.h2 ⟨i.val, i.isLt.trans_eq (twoLayerTanhController_totalNeurons K ε)⟩
        let rowCast : Fin nn.totalNeurons → Fin 20 :=
          fun i ↦ ⟨i.val, i.isLt.trans_eq (twoLayerTanhController_totalNeurons K ε)⟩
        ⟨v.H1, h2, v.L1, Matrix.of (fun r c ↦ v.L2 r (rowCast c)),
          Matrix.of (fun r c ↦ v.L3 (rowCast r) c),
          Matrix.of (fun r c ↦ v.L4 (rowCast r) (rowCast c))⟩
      let tildeN := nn.toIsolated.tanhNormalizedBlock (-zMax) zMax
      nn.W 0 ≠ 0 ∧ nn.W 1 ≠ 0 ∧ nn.WOut ≠ 0 ∧
      P.PosDef ∧ (∀ i, 0 < lam20 i) ∧
      (-coreLyapunovMatrix A B P lam20 δ τ tildeN).PosDef ∧
      (∀ i, (stateConstraintLMI P 1 zMax i).PosSemidef) ∧
      (∀ i, (literalStateConstraintLMI P 1 zMax i).PosSemidef) ∧
      ellipsoidSet P ⊆ symmetricPolytope 1 zMax ∧
      ellipsoidSet P ⊆ roaSet A B nn.toIsolated nn.isStrictLowerTriangular_toIsolated 1 zMax ∧
      (∀ Z ∈ ellipsoidSet P, |nn.evalScalar Z| ≤ 20) ∧
      v20.H1.PosDef ∧ (∀ i, 0 < v20.h2 i) ∧ (synthesisLMI A B δ τ v20).PosDef ∧
      tildeN = v20.recoveredBlock ∧
      (∀ i, (stateConstraintLmiH1 v20.H1 1 zMax i).PosSemidef) ∧
      (∀ z₀Lp : L2UnitInterval,
        (fun i : Fin 2 ↦ @inner ℝ L2UnitInterval _ z₀Lp (canonicalHilbertBasis i.val)) ∈
          ellipsoidSet P →
        ∃ (z : ℕ → ℝ → ℝ) (zLp : ℝ → L2UnitInterval),
          zLp 0 = z₀Lp ∧
          IsModalClosedLoopSol 2 canonicalEigenval canonicalBeta qc
            nn.toIsolated nn.isStrictLowerTriangular_toIsolated z ∧
          (∀ t ≥ 0, ∀ n : ℕ, @inner ℝ L2UnitInterval _ (zLp t) (canonicalHilbertBasis n) = z n t) ∧
          (∀ t ≥ 0, (fun i : Fin 2 ↦ z i.val t) ∈ ellipsoidSet P ∧
            (fun i : Fin 2 ↦ z i.val t) ∈ symmetricPolytope (1 : Matrix (Fin 2) (Fin 2) ℝ) zMax) ∧
          (∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ 0, ‖zLp t‖ ^ 2 ≤ C * Real.exp (-2 * δ * t)) ∧
          Filter.Tendsto zLp Filter.atTop (nhds 0)) := by
  dsimp only
  set qc : ℝ := 24
  set δ : ℝ := 5
  set τ : ℝ := 1 / 10
  set A := truncStateMatrix 2 canonicalEigenval qc
  set B := truncInputMatrix 2 canonicalBeta
  set zMax := section5aStateBound
  let a : Fin 2 → ℝ := fun i ↦ -canonicalEigenval i.val + qc
  let b : Fin 2 → ℝ := fun i ↦ canonicalBeta i.val
  let μ : Fin 2 → ℝ := ![6, 7]
  have hab : ∀ i j, a i + μ j ≠ 0 := fun i j ↦ by
    have ha : 0 < a i := by
      fin_cases i
      · exact section5_unstable_modes.1
      · exact section5_unstable_modes.2
    have hμ : 0 < μ j := by fin_cases j <;> norm_num [μ]
    linarith
  have hb0 : b 0 ≠ 0 := canonicalBeta_ne_zero 0
  have hb1 : b 1 ≠ 0 := canonicalBeta_ne_zero 1
  have ha01 : a 0 ≠ a 1 := by
    have hlt := canonicalEigenval_strictMono (by decide : 0 < 1)
    dsimp only [a]; simp only [Fin.val_zero, Fin.val_one]; linarith
  have hμ01 : μ 0 ≠ μ 1 := by norm_num [μ]
  have hdet : (Matrix.of fun i j ↦ b i / (a i + μ j)).det ≠ 0 :=
    det_cauchy2_ne_zero a b μ hab hb0 hb1 ha01 hμ01
  obtain ⟨K, W, hK_ne, hWV, hAV⟩ := cauchyPolePlacement_diag (by decide : 0 < 2) a b μ hab hdet
  have hA_eq : A = Matrix.diagonal a := by
    dsimp only [A]; rw [truncStateMatrix_def]
  have hB_eq : B = Matrix.of fun i (_ : Fin 1) ↦ b i := by
    dsimp only [B]; rw [truncInputMatrix_def]
  have hAV' : (A + B * K) * (Matrix.of fun i j ↦ b i / (a i + μ j)) =
      (Matrix.of fun i j ↦ b i / (a i + μ j)) * Matrix.diagonal (fun j ↦ -μ j) := by
    rw [hA_eq, hB_eq]; exact hAV
  have hμ_margin : ∀ j : Fin 2, 2 * δ + τ < 2 * μ j := fun j ↦ by
    fin_cases j <;> norm_num [δ, τ, μ]
  obtain ⟨hP₀, c₁, hc₁, hquad_lb⟩ := quad_lb_of_left_inv_diag (by decide : 0 < 2) A B K W
    (Matrix.of fun i j ↦ b i / (a i + μ j)) μ hμ_margin hWV hAV'
  have hzMax_ge1 : ∀ i : Fin 2, 1 ≤ zMax i := fun i ↦ by
    fin_cases i <;> norm_num [zMax, section5aStateBound]
  obtain ⟨ε, P, lam0, v0, hε, hW0, hW1, hWOut, hP, hlam, hlmi1, hlmi4, hlmi4_lit,
      hSub_poly, hSub_roa, hu_safe, hH1, hh2, hSynth, hrec, hStateH1⟩ :=
    twoLayerTanhController_certified_of_quad_lb (by decide : 1 ≤ 2) (by decide : 2 ≤ 10)
      A B K hK_ne hP₀ (by norm_num [δ]) (by norm_num [τ]) (by norm_num [τ])
      hzMax_ge1 (by norm_num : (0 : ℝ) < 20) hc₁ hquad_lb
  let nn := twoLayerTanhController K ε
  let castFin : Fin 20 → Fin nn.totalNeurons :=
    fun i ↦ ⟨i.val, i.isLt.trans_eq (twoLayerTanhController_totalNeurons K ε).symm⟩
  let lamW : Fin 20 → ℝ := fun i ↦ lam0 (castFin i)
  let vW : SynthesisCertVars 2 1 20 :=
    ⟨v0.H1, fun i ↦ v0.h2 (castFin i), v0.L1, Matrix.of (fun r c ↦ v0.L2 r (castFin c)),
      Matrix.of (fun r c ↦ v0.L3 (castFin r) c),
      Matrix.of (fun r c ↦ v0.L4 (castFin r) (castFin c))⟩
  have hlam_eq : (fun i : Fin nn.totalNeurons ↦ lamW ⟨i.val, i.isLt.trans_eq
      (twoLayerTanhController_totalNeurons K ε)⟩) = lam0 := by
    ext i; rfl
  have hv_eq :
      (⟨vW.H1, fun i ↦ vW.h2 ⟨i.val, i.isLt.trans_eq (twoLayerTanhController_totalNeurons K ε)⟩,
        vW.L1, Matrix.of (fun r c ↦ vW.L2 r ⟨c.val, c.isLt.trans_eq
          (twoLayerTanhController_totalNeurons K ε)⟩),
        Matrix.of (fun r c ↦ vW.L3 ⟨r.val, r.isLt.trans_eq
          (twoLayerTanhController_totalNeurons K ε)⟩ c),
        Matrix.of (fun r c ↦ vW.L4 ⟨r.val, r.isLt.trans_eq
          (twoLayerTanhController_totalNeurons K ε)⟩
          ⟨c.val, c.isLt.trans_eq (twoLayerTanhController_totalNeurons K ε)⟩)⟩ :
        SynthesisCertVars 2 1 nn.totalNeurons) = v0 := by
    cases v0; rfl
  have hBox : symmetricPolytope (1 : Matrix (Fin 2) (Fin 2) ℝ) zMax ⊆
      hypercubeSet (-zMax) zMax := by
    rw [symmetricPolytope_one_eq_hypercubeSet]
  have hres_sum : Summable (fun k : ℕ ↦
      (canonicalBeta (k + 2) / (canonicalEigenval (k + 2) - qc - δ)) ^ 2) :=
    summable_canonicalBeta_div_eigenval_sq section5_stable_modes
  refine ⟨K, ε, P, lamW, vW, hε, hW0, hW1, hWOut, hP, ?_, ?_, hlmi4, hlmi4_lit,
    hSub_poly, hSub_roa, hu_safe, hH1, hh2, ?_, ?_, hStateH1, ?_⟩
  · exact hlam
  · rw [hlam_eq]; exact hlmi1
  · rw [hv_eq]; exact hSynth
  · rw [hv_eq]; exact hrec
  · intro z₀Lp hz₀_ell
    have h0_mem : (0 : Fin 2 → ℝ) ∈ hypercubeSet (-zMax) zMax := by
      rw [mem_hypercubeSet_iff]; intro i
      have hi : (0 : ℝ) ≤ zMax i := zero_le_one.trans (hzMax_ge1 i)
      exact ⟨neg_nonpos.mpr hi, hi⟩
    have heq0 : nn.eval 0 = 0 := nn.eval_zero_eq_zero (twoLayerTanhController_b K ε)
      (twoLayerTanhController_bOut K ε) (by rw [twoLayerTanhController_φ]; exact Real.tanh_zero)
    have hlmi1_sh : (-coreLyapunovMatrix (truncStateMatrix 2 canonicalEigenval qc)
        (truncInputMatrix 2 canonicalBeta) P lam0 δ τ
        (nn.toIsolated.shiftedTanhNormalizedBlock nn.isStrictLowerTriangular_toIsolated
          (-zMax) zMax)).PosDef := by
      rwa [twoLayerTanhController_shiftedTanhNormalizedBlock_eq K ε (-zMax) zMax]
    exact exists_l2Solution_of_dirichlet_certificate nn (twoLayerTanhController_φ K ε)
      canonicalEigenval canonicalBeta qc canonicalHilbertBasis 1
      (fun i ↦ zero_le_one.trans (hzMax_ge1 i)) (-zMax) zMax hBox h0_mem heq0 hP
      (fun i ↦ (hlam i).le) (by norm_num [δ]) (by norm_num [τ])
      hlmi1_sh hlmi4 section5_stable_modes hres_sum z₀Lp hz₀_ell

/-- Joint Section 5.B modal-augmentation stability, safety, convex synthesis recovery, and
infinite-dimensional $L^2(0, 1)$ closed-loop exponential stabilization certificate ($q_c = 24$,
$\delta = 1/10$, $n_0 = 3$, $\tau = 1/10$, $|z_1| \le 2$, $|z_2| \le 40$, $|z_3| \le 40$,
$|u_\phi| \le 20$) for a genuinely non-zero 2-layer, 10-neuron-per-layer `tanh`
`FeedforwardController 3 1 2`. -/
theorem section5b_certified_three_mode_tanh_controller_exists :
    let qc : ℝ := 24
    let δ : ℝ := 1 / 10
    let τ : ℝ := 1 / 10
    let A := truncStateMatrix 3 canonicalEigenval qc
    let B := truncInputMatrix 3 canonicalBeta
    let zMax := section5bStateBound
    ∃ (K : Matrix (Fin 1) (Fin 3) ℝ) (ε : ℝ) (P : Matrix (Fin 3) (Fin 3) ℝ)
      (lam : Fin 20 → ℝ) (v : SynthesisCertVars 3 1 20),
      0 < ε ∧
      let nn := twoLayerTanhController K ε
      let lam20 : Fin nn.totalNeurons → ℝ :=
        fun i ↦ lam ⟨i.val, i.isLt.trans_eq (twoLayerTanhController_totalNeurons K ε)⟩
      let v20 : SynthesisCertVars 3 1 nn.totalNeurons :=
        let h2 : Fin nn.totalNeurons → ℝ :=
          fun i ↦ v.h2 ⟨i.val, i.isLt.trans_eq (twoLayerTanhController_totalNeurons K ε)⟩
        let rowCast : Fin nn.totalNeurons → Fin 20 :=
          fun i ↦ ⟨i.val, i.isLt.trans_eq (twoLayerTanhController_totalNeurons K ε)⟩
        ⟨v.H1, h2, v.L1, Matrix.of (fun r c ↦ v.L2 r (rowCast c)),
          Matrix.of (fun r c ↦ v.L3 (rowCast r) c),
          Matrix.of (fun r c ↦ v.L4 (rowCast r) (rowCast c))⟩
      let tildeN := nn.toIsolated.tanhNormalizedBlock (-zMax) zMax
      nn.W 0 ≠ 0 ∧ nn.W 1 ≠ 0 ∧ nn.WOut ≠ 0 ∧
      P.PosDef ∧ (∀ i, 0 < lam20 i) ∧
      (-coreLyapunovMatrix A B P lam20 δ τ tildeN).PosDef ∧
      (∀ i, (stateConstraintLMI P 1 zMax i).PosSemidef) ∧
      (∀ i, (literalStateConstraintLMI P 1 zMax i).PosSemidef) ∧
      ellipsoidSet P ⊆ symmetricPolytope 1 zMax ∧
      ellipsoidSet P ⊆ roaSet A B nn.toIsolated nn.isStrictLowerTriangular_toIsolated 1 zMax ∧
      (∀ Z ∈ ellipsoidSet P, |nn.evalScalar Z| ≤ 20) ∧
      v20.H1.PosDef ∧ (∀ i, 0 < v20.h2 i) ∧ (synthesisLMI A B δ τ v20).PosDef ∧
      tildeN = v20.recoveredBlock ∧
      (∀ i, (stateConstraintLmiH1 v20.H1 1 zMax i).PosSemidef) ∧
      (∀ z₀Lp : L2UnitInterval,
        (fun i : Fin 3 ↦ @inner ℝ L2UnitInterval _ z₀Lp (canonicalHilbertBasis i.val)) ∈
          ellipsoidSet P →
        ∃ (z : ℕ → ℝ → ℝ) (zLp : ℝ → L2UnitInterval),
          zLp 0 = z₀Lp ∧
          IsModalClosedLoopSol 3 canonicalEigenval canonicalBeta qc
            nn.toIsolated nn.isStrictLowerTriangular_toIsolated z ∧
          (∀ t ≥ 0, ∀ n : ℕ, @inner ℝ L2UnitInterval _ (zLp t) (canonicalHilbertBasis n) = z n t) ∧
          (∀ t ≥ 0, (fun i : Fin 3 ↦ z i.val t) ∈ ellipsoidSet P ∧
            (fun i : Fin 3 ↦ z i.val t) ∈ symmetricPolytope (1 : Matrix (Fin 3) (Fin 3) ℝ) zMax) ∧
          (∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ 0, ‖zLp t‖ ^ 2 ≤ C * Real.exp (-2 * δ * t)) ∧
          Filter.Tendsto zLp Filter.atTop (nhds 0)) := by
  dsimp only
  let qc : ℝ := 24
  let δ : ℝ := 1 / 10
  let τ : ℝ := 1 / 10
  set A := truncStateMatrix 3 canonicalEigenval qc
  set B := truncInputMatrix 3 canonicalBeta
  set zMax := section5bStateBound
  let a : Fin 3 → ℝ := fun i ↦ -canonicalEigenval i.val + qc
  let b : Fin 3 → ℝ := fun i ↦ canonicalBeta i.val
  let μ : Fin 3 → ℝ := ![1, 2, 3]
  have ha2_neg : a 2 < -5 := section5_stable_modes 2 le_rfl
  have hab : ∀ i j, a i + μ j ≠ 0 := fun i j ↦ by
    fin_cases i
    · change a 0 + μ j ≠ 0
      have ha0 : 0 < a 0 := section5_unstable_modes.1
      have hμ : 0 < μ j := by fin_cases j <;> norm_num [μ]
      linarith
    · change a 1 + μ j ≠ 0
      have ha1 : 0 < a 1 := section5_unstable_modes.2
      have hμ : 0 < μ j := by fin_cases j <;> norm_num [μ]
      linarith
    · change a 2 + μ j ≠ 0
      have hμ : μ j ≤ 3 := by fin_cases j <;> norm_num [μ]
      linarith
  have ha01 : a 0 ≠ a 1 := by
    have hlt := canonicalEigenval_strictMono (by decide : 0 < 1)
    dsimp only [a]; simp only [Fin.val_zero, Fin.val_one]; linarith
  have ha02 : a 0 ≠ a 2 := by
    have hlt := canonicalEigenval_strictMono (by decide : 0 < 2)
    dsimp only [a]; simp only [Fin.val_zero, Fin.val_two]; linarith
  have ha12 : a 1 ≠ a 2 := by
    have hlt := canonicalEigenval_strictMono (by decide : 1 < 2)
    dsimp only [a]; simp only [Fin.val_one, Fin.val_two]; linarith
  have hdet : (Matrix.of fun i j ↦ b i / (a i + μ j)).det ≠ 0 :=
    det_cauchy3_ne_zero a b μ hab
      (canonicalBeta_ne_zero 0) (canonicalBeta_ne_zero 1) (canonicalBeta_ne_zero 2)
      ha01 ha02 ha12 (by norm_num [μ]) (by norm_num [μ]) (by norm_num [μ])
  obtain ⟨K, W, hK_ne, hWV, hAV⟩ := cauchyPolePlacement_diag (by decide : 0 < 3) a b μ hab hdet
  have hA_eq : A = Matrix.diagonal a := by
    dsimp only [A]; rw [truncStateMatrix_def]
  have hB_eq : B = Matrix.of fun i (_ : Fin 1) ↦ b i := by
    dsimp only [B]; rw [truncInputMatrix_def]
  have hAV' : (A + B * K) * (Matrix.of fun i j ↦ b i / (a i + μ j)) =
      (Matrix.of fun i j ↦ b i / (a i + μ j)) * Matrix.diagonal (fun j ↦ -μ j) := by
    rw [hA_eq, hB_eq]; exact hAV
  have hμ_margin : ∀ j : Fin 3, 2 * δ + τ < 2 * μ j := fun j ↦ by
    fin_cases j <;> norm_num [δ, τ, μ]
  obtain ⟨hP₀, c₁, hc₁, hquad_lb⟩ := quad_lb_of_left_inv_diag (by decide : 0 < 3) A B K W
    (Matrix.of fun i j ↦ b i / (a i + μ j)) μ hμ_margin hWV hAV'
  have hzMax_ge1 : ∀ i : Fin 3, 1 ≤ zMax i := fun i ↦ by
    fin_cases i <;> norm_num [zMax, section5bStateBound]
  obtain ⟨ε, P, lam0, v0, hε, hW0, hW1, hWOut, hP, hlam, hlmi1, hlmi4, hlmi4_lit,
      hSub_poly, hSub_roa, hu_safe, hH1, hh2, hSynth, hrec, hStateH1⟩ :=
    twoLayerTanhController_certified_of_quad_lb (by decide : 1 ≤ 3) (by decide : 3 ≤ 10)
      A B K hK_ne hP₀ (by norm_num [δ]) (by norm_num [τ]) (by norm_num [τ])
      hzMax_ge1 (by norm_num : (0 : ℝ) < 20) hc₁ hquad_lb
  let nn := twoLayerTanhController K ε
  let castFin : Fin 20 → Fin nn.totalNeurons :=
    fun i ↦ ⟨i.val, i.isLt.trans_eq (twoLayerTanhController_totalNeurons K ε).symm⟩
  let lamW : Fin 20 → ℝ := fun i ↦ lam0 (castFin i)
  let vW : SynthesisCertVars 3 1 20 :=
    ⟨v0.H1, fun i ↦ v0.h2 (castFin i), v0.L1, Matrix.of (fun r c ↦ v0.L2 r (castFin c)),
      Matrix.of (fun r c ↦ v0.L3 (castFin r) c),
      Matrix.of (fun r c ↦ v0.L4 (castFin r) (castFin c))⟩
  have hlam_eq : (fun i : Fin nn.totalNeurons ↦ lamW ⟨i.val, i.isLt.trans_eq
      (twoLayerTanhController_totalNeurons K ε)⟩) = lam0 := by
    ext i; rfl
  have hv_eq :
      (⟨vW.H1, fun i ↦ vW.h2 ⟨i.val, i.isLt.trans_eq (twoLayerTanhController_totalNeurons K ε)⟩,
        vW.L1, Matrix.of (fun r c ↦ vW.L2 r ⟨c.val, c.isLt.trans_eq
          (twoLayerTanhController_totalNeurons K ε)⟩),
        Matrix.of (fun r c ↦ vW.L3 ⟨r.val, r.isLt.trans_eq
          (twoLayerTanhController_totalNeurons K ε)⟩ c),
        Matrix.of (fun r c ↦ vW.L4 ⟨r.val, r.isLt.trans_eq
          (twoLayerTanhController_totalNeurons K ε)⟩
          ⟨c.val, c.isLt.trans_eq (twoLayerTanhController_totalNeurons K ε)⟩)⟩ :
        SynthesisCertVars 3 1 nn.totalNeurons) = v0 := by
    cases v0; rfl
  have hBox : symmetricPolytope (1 : Matrix (Fin 3) (Fin 3) ℝ) zMax ⊆
      hypercubeSet (-zMax) zMax := by
    rw [symmetricPolytope_one_eq_hypercubeSet]
  have hstab3 : ∀ k ≥ 3, -canonicalEigenval k + qc < -δ := fun k hk ↦
    section5_three_mode_stable k (by omega)
  have hres_sum : Summable (fun k : ℕ ↦
      (canonicalBeta (k + 3) / (canonicalEigenval (k + 3) - qc - δ)) ^ 2) :=
    summable_canonicalBeta_div_eigenval_sq hstab3
  refine ⟨K, ε, P, lamW, vW, hε, hW0, hW1, hWOut, hP, ?_, ?_, hlmi4, hlmi4_lit,
    hSub_poly, hSub_roa, hu_safe, hH1, hh2, ?_, ?_, hStateH1, ?_⟩
  · exact hlam
  · rw [hlam_eq]; exact hlmi1
  · rw [hv_eq]; exact hSynth
  · rw [hv_eq]; exact hrec
  · intro z₀Lp hz₀_ell
    have h0_mem : (0 : Fin 3 → ℝ) ∈ hypercubeSet (-zMax) zMax := by
      rw [mem_hypercubeSet_iff]; intro i
      have hi : (0 : ℝ) ≤ zMax i := zero_le_one.trans (hzMax_ge1 i)
      exact ⟨neg_nonpos.mpr hi, hi⟩
    have heq0 : nn.eval 0 = 0 := nn.eval_zero_eq_zero (twoLayerTanhController_b K ε)
      (twoLayerTanhController_bOut K ε) (by rw [twoLayerTanhController_φ]; exact Real.tanh_zero)
    have hlmi1_sh : (-coreLyapunovMatrix (truncStateMatrix 3 canonicalEigenval qc)
        (truncInputMatrix 3 canonicalBeta) P lam0 δ τ
        (nn.toIsolated.shiftedTanhNormalizedBlock nn.isStrictLowerTriangular_toIsolated
          (-zMax) zMax)).PosDef := by
      rwa [twoLayerTanhController_shiftedTanhNormalizedBlock_eq K ε (-zMax) zMax]
    exact exists_l2Solution_of_dirichlet_certificate nn (twoLayerTanhController_φ K ε)
      canonicalEigenval canonicalBeta qc canonicalHilbertBasis 1
      (fun i ↦ zero_le_one.trans (hzMax_ge1 i)) (-zMax) zMax hBox h0_mem heq0 hP
      (fun i ↦ (hlam i).le) (by norm_num [δ]) (by norm_num [τ])
      hlmi1_sh hlmi4 hstab3 hres_sum z₀Lp hz₀_ell

/-- Unconditional, non-degenerate joint witness for `pde_closedLoop_l2_stability_of_spectral_data`
on the Section 5.A certified two-layer `tanh` controller ($q_c = 24$, $\delta = 5$, $n_0 = 2$):
the third-mode classical solution $z(t, x) = e^{(-\lambda_2 + 24) t} \Phi_2(x)$ satisfies
$z(0, 0) = \sqrt{2}$, $\int_0^1 z(0, x)^2\,dx = 1$, and all closed-loop PDE hypotheses, yielding
forward invariance in $\mathcal{E}(P) \cap \mathcal{Z}$, exponential $L^2(0, 1)$ decay
$\int_0^1 z(t, x)^2\,dx \le C e^{-10 t}$, and convergence to $0$ as $t \to \infty$. -/
theorem nonvacuous_pde_closedLoop_l2_stability :
    ∃ (K : Matrix (Fin 1) (Fin 2) ℝ) (ε : ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ)
      (z : ℝ → ℝ → ℝ),
      0 < ε ∧ P.PosDef ∧
      z 0 0 = Real.sqrt 2 ∧
      (∫ x in (0 : ℝ)..1, (z 0 x) ^ 2) = 1 ∧
      IsReactionDiffusionSol (fun _ ↦ 1) 24 z
        (fun t ↦ (twoLayerTanhController K ε).evalScalar
          (fun i : Fin 2 ↦ ∫ x in (0 : ℝ)..1, z t x * canonicalEigenfun i.val x)) ∧
      (∀ t ≥ 0,
        (fun i : Fin 2 ↦ ∫ x in (0 : ℝ)..1, z t x * canonicalEigenfun i.val x) ∈ ellipsoidSet P ∧
        (fun i : Fin 2 ↦ ∫ x in (0 : ℝ)..1, z t x * canonicalEigenfun i.val x) ∈
          symmetricPolytope (1 : Matrix (Fin 2) (Fin 2) ℝ) section5aStateBound) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ 0, (∫ x in (0 : ℝ)..1, (z t x) ^ 2) ≤ C * Real.exp (-2 * 5 * t)) ∧
      Filter.Tendsto (fun t ↦ ∫ x in (0 : ℝ)..1, (z t x) ^ 2) Filter.atTop (nhds 0) := by
  obtain ⟨K, ε, P, lamW, _, hε, _, _, _, hP, hlam, hlmi1, hlmi4, _,
    _, _, _, _, _, _, _, _, _⟩ := section5a_certified_tanh_controller_exists
  let nn := twoLayerTanhController K ε
  let lam20 : Fin nn.totalNeurons → ℝ :=
    fun i ↦ lamW ⟨i.val, i.isLt.trans_eq (twoLayerTanhController_totalNeurons K ε)⟩
  let α : ℝ := -canonicalEigenval 2 + 24
  let z : ℝ → ℝ → ℝ := fun t x ↦ Real.exp (α * t) * canonicalEigenfun 2 x
  have hz0 : z 0 = canonicalEigenfun 2 := by ext x; simp [z]
  have hz00 : z 0 0 = Real.sqrt 2 := by rw [hz0, canonicalEigenfun_apply]; simp
  have hz0_norm : (∫ x in (0 : ℝ)..1, (z 0 x) ^ 2) = 1 := by
    have hsq : (fun x : ℝ ↦ (z 0 x) ^ 2) =
        fun x ↦ canonicalEigenfun 2 x * canonicalEigenfun 2 x := by ext x; rw [hz0, sq]
    rw [hsq, integral_canonicalEigenfun_mul 2 2]; simp
  have hz_modal : ∀ (n : ℕ) (t : ℝ),
      (∫ x in (0 : ℝ)..1, z t x * canonicalEigenfun n x) =
        Real.exp (α * t) * (if 2 = n then 1 else 0) := fun n t ↦ by
    have hrew : (fun x : ℝ ↦ z t x * canonicalEigenfun n x) =
        fun x ↦ Real.exp (α * t) * (canonicalEigenfun 2 x * canonicalEigenfun n x) := by
      ext x; dsimp only [z]; ring
    rw [hrew, intervalIntegral.integral_const_mul, integral_canonicalEigenfun_mul 2 n]
  have hz_h2_eq : ∀ (n : ℕ) (t : ℝ),
      (∫ x in (0 : ℝ)..1, z t x *
        h2ValRep (canonicalEigenfunH2 n) (projIcc 0 1 zero_le_one x)) =
      ∫ x in (0 : ℝ)..1, z t x * canonicalEigenfun n x := fun n t ↦ by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le zero_le_one] at hx
    rw [h2ValRep_canonicalEigenfunH2 n, congrArg Subtype.val (projIcc_of_mem zero_le_one hx)]
  have hz_lead : ∀ t : ℝ,
      (fun i : Fin 2 ↦ ∫ x in (0 : ℝ)..1, z t x * canonicalEigenfun i.val x) = 0 := fun t ↦ by
    ext i; rw [hz_modal i.val t, ite_eq_right_iff.mpr (by omega), mul_zero]; rfl
  have hz_lead_h2 : ∀ t : ℝ,
      (fun i : Fin 2 ↦ ∫ x in (0 : ℝ)..1, z t x *
        h2ValRep (canonicalEigenfunH2 i.val) (projIcc 0 1 zero_le_one x)) =
      fun i : Fin 2 ↦ ∫ x in (0 : ℝ)..1, z t x * canonicalEigenfun i.val x := fun t ↦ by
    ext i; exact hz_h2_eq i.val t
  have heq0 : nn.eval 0 = 0 := nn.eval_zero_eq_zero (twoLayerTanhController_b K ε)
    (twoLayerTanhController_bOut K ε) (by rw [twoLayerTanhController_φ]; exact Real.tanh_zero)
  have hu_eq : ∀ t : ℝ,
      nn.evalScalar (fun i : Fin 2 ↦ ∫ x in (0 : ℝ)..1, z t x * canonicalEigenfun i.val x) = 0 :=
    fun t ↦ by rw [hz_lead t, FeedforwardController.evalScalar_def, heq0]; rfl
  have hΦ₂_cd : ContDiff ℝ 2 (canonicalEigenfun 2) := contDiff_canonicalEigenfun 2
  have hexp_deriv : ∀ t : ℝ,
      HasDerivAt (fun r : ℝ ↦ Real.exp (α * r)) (α * Real.exp (α * t)) t := fun t ↦
    ((Real.hasDerivAt_exp (α * t)).comp t
      (by simpa using (hasDerivAt_id t).const_mul α)).congr_deriv (by ring)
  have hz_spatial : ∀ t : ℝ, ∀ x ∈ Icc (0 : ℝ) 1,
      derivWithin (fun y ↦ (1 : ℝ) * derivWithin (z t) (Icc 0 1) y) (Icc 0 1) x + 24 * z t x =
        α * z t x := fun t x hx ↦ by
    have hzt_dw : EqOn (derivWithin (z t) (Icc 0 1))
        (fun y ↦ Real.exp (α * t) * deriv (canonicalEigenfun 2) y) (Icc 0 1) := fun y hy ↦ by
      have hd := ((hΦ₂_cd.of_le one_le_two).differentiable one_ne_zero y).hasDerivAt.const_mul
        (Real.exp (α * t))
      exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one y hy)
    have hmul_eq : EqOn (fun y ↦ (1 : ℝ) * derivWithin (z t) (Icc 0 1) y)
        (fun y ↦ Real.exp (α * t) * ((1 : ℝ) * deriv (canonicalEigenfun 2) y)) (Icc 0 1) :=
      fun y hy ↦ by dsimp only; rw [hzt_dw hy]; ring
    have hdiff : DifferentiableAt ℝ (fun y ↦ (1 : ℝ) * deriv (canonicalEigenfun 2) y) x :=
      ((contDiff_const.mul hΦ₂_cd.deriv').differentiable one_ne_zero) x
    have hderiv2 : derivWithin (fun y ↦ (1 : ℝ) * derivWithin (z t) (Icc 0 1) y) (Icc 0 1) x =
        Real.exp (α * t) * deriv (fun y ↦ (1 : ℝ) * deriv (canonicalEigenfun 2) y) x := by
      rw [derivWithin_congr hmul_eq (hmul_eq hx)]
      exact (hdiff.hasDerivAt.const_mul (Real.exp (α * t))).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc zero_lt_one x hx)
    have heig := sturmLiouvilleOp_one_canonicalEigenfun 2 x
    rw [sturmLiouvilleOp_apply] at heig
    have heig' : deriv (fun y ↦ (1 : ℝ) * deriv (canonicalEigenfun 2) y) x =
        -canonicalEigenval 2 * canonicalEigenfun 2 x := by linarith
    rw [hderiv2, heig']; dsimp only [z, α]; ring
  have hz : IsReactionDiffusionSol (fun _ ↦ 1) 24 z
      (fun t ↦ nn.evalScalar
        (fun i : Fin 2 ↦ ∫ x in (0 : ℝ)..1, z t x * canonicalEigenfun i.val x)) := by
    rw [isReactionDiffusionSol_iff]; intro t _
    refine ⟨(contDiff_const.mul hΦ₂_cd).contDiffOn, ?_, ?_, fun x hx ↦ ?_⟩
    · have hd0 := ((hΦ₂_cd.of_le one_le_two).differentiable one_ne_zero 0).hasDerivAt.const_mul
        (Real.exp (α * t))
      rw [hd0.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.2 zero_le_one)),
        deriv_canonicalEigenfun_zero 2, mul_zero]
    · rw [hu_eq t]; dsimp only [z]; rw [canonicalEigenfun_one 2, mul_zero]
    · rw [hz_spatial t x hx]
      exact ((hexp_deriv t).mul_const (canonicalEigenfun 2 x)).hasDerivWithinAt.congr_deriv
        (by dsimp only [z]; ring)
  have hz_h2 : IsReactionDiffusionSol (fun _ ↦ 1) 24 z
      (fun t ↦ nn.evalScalar (fun i : Fin 2 ↦ ∫ x in (0 : ℝ)..1, z t x *
        h2ValRep (canonicalEigenfunH2 i.val) (projIcc 0 1 zero_le_one x))) := by
    simpa only [hz_lead_h2] using hz
  have hz_cont : ContinuousOn (fun q : ℝ × ℝ ↦
      derivWithin (fun y ↦ (1 : ℝ) * derivWithin (z q.1) (Icc 0 1) y) (Icc 0 1) q.2 +
        24 * z q.1 q.2) (Ici 0 ×ˢ Icc 0 1) :=
    (continuousOn_const.mul ((Real.continuous_exp.comp
      (continuous_const.mul continuous_fst)).continuousOn.mul
      (hΦ₂_cd.continuous.comp continuous_snd).continuousOn)).congr
      fun q hq ↦ hz_spatial q.1 q.2 hq.2
  have hz₀_ell : (fun i : Fin 2 ↦ ∫ x in (0 : ℝ)..1, z 0 x *
      h2ValRep (canonicalEigenfunH2 i.val) (projIcc 0 1 zero_le_one x)) ∈ ellipsoidSet P := by
    rw [hz_lead_h2 0, hz_lead 0, mem_ellipsoidSet_iff, Matrix.mulVec_zero, dotProduct_zero]
    exact zero_le_one
  have hBox : symmetricPolytope (1 : Matrix (Fin 2) (Fin 2) ℝ) section5aStateBound ⊆
      hypercubeSet (-section5aStateBound) section5aStateBound := by
    rw [symmetricPolytope_one_eq_hypercubeSet]
  have hs : ∀ i : Fin 2, 0 ≤ section5aStateBound i := fun i ↦ by
    fin_cases i <;> norm_num [section5aStateBound]
  have h0_mem : (0 : Fin 2 → ℝ) ∈ hypercubeSet (-section5aStateBound) section5aStateBound := by
    rw [mem_hypercubeSet_iff]; intro i; exact ⟨neg_nonpos.mpr (hs i), hs i⟩
  have hlmi1_sh : (-coreLyapunovMatrix (truncStateMatrix 2 canonicalEigenval 24)
      (truncInputMatrix 2 canonicalBeta) P lam20 5 (1 / 10)
      (nn.toIsolated.shiftedTanhNormalizedBlock nn.isStrictLowerTriangular_toIsolated
        (-section5aStateBound) section5aStateBound)).PosDef := by
    rwa [twoLayerTanhController_shiftedTanhNormalizedBlock_eq K ε
      (-section5aStateBound) section5aStateBound]
  have hβ_eq : ∀ n : ℕ, canonicalBeta n = -(1 : ℝ) * h2Deriv1 (canonicalEigenfunH2 n) := fun n ↦ by
    set ω : ℝ := ((n : ℝ) + 1 / 2) * Real.pi
    have hlin : HasDerivAt (fun x : ℝ ↦ ω * x) ω 1 := by simpa using (hasDerivAt_id 1).const_mul ω
    have hd : HasDerivAt (canonicalEigenfun n) (-Real.sqrt 2 * ω * Real.sin (ω * 1)) 1 := by
      have hcos := ((Real.hasDerivAt_cos (ω * 1)).comp 1 hlin).const_mul (Real.sqrt 2)
      refine (hcos.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
      · rw [canonicalEigenfun_apply]; rfl
      · rw [mul_one]; ring
    rw [h2Deriv1_canonicalEigenfunH2, hd.deriv, canonicalBeta_def]
    have harg : ω * 1 = (n : ℝ) * Real.pi + Real.pi / 2 := by dsimp only [ω]; ring
    rw [harg, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]
    dsimp only [ω]; ring
  have hres_sum : Summable (fun k : ℕ ↦
      (canonicalBeta (k + 2) / (canonicalEigenval (k + 2) - 24 - 5)) ^ 2) :=
    summable_canonicalBeta_div_eigenval_sq section5_stable_modes
  obtain ⟨hinv, hdecay, htend⟩ := pde_closedLoop_l2_stability_of_spectral_data
    (p := fun _ ↦ (1 : ℝ)) contDiff_const canonicalEigenval canonicalBeta canonicalEigenfunH2
    canonicalHilbertBasis inSystemDomain_canonicalEigenfun
    (fun n ↦ (h2ValLp_canonicalEigenfunH2 n).trans (canonicalHilbertBasis_apply n).symm)
    sturmLiouvilleOpH2_one_canonicalEigenfun hβ_eq nn (twoLayerTanhController_φ K ε) 24 1 hs
    (-section5aStateBound) section5aStateBound hBox h0_mem heq0 hP (fun i ↦ (hlam i).le)
    (by norm_num : (0 : ℝ) < 5) (by norm_num : (0 : ℝ) < 1 / 10) hlmi1_sh hlmi4
    section5_stable_modes hres_sum hz_h2 hz_cont hz₀_ell
  have hinv' : ∀ t ≥ 0,
      (fun i : Fin 2 ↦ ∫ x in (0 : ℝ)..1, z t x * canonicalEigenfun i.val x) ∈ ellipsoidSet P ∧
      (fun i : Fin 2 ↦ ∫ x in (0 : ℝ)..1, z t x * canonicalEigenfun i.val x) ∈
        symmetricPolytope (1 : Matrix (Fin 2) (Fin 2) ℝ) section5aStateBound := fun t ht ↦ by
    simpa only [hz_lead_h2 t] using hinv t ht
  exact ⟨K, ε, P, z, hε, hP, hz00, hz0_norm, hz, hinv', hdecay, htend⟩

end Papers.arxiv_2511_11997
