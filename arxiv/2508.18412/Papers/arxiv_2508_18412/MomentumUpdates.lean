module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingcheng Lu, Li Wang, Jeff Calder,
   "Controlling instability in the Vlasov-Poisson system through moment-based optimization",
   arXiv:2508.18412, https://arxiv.org/abs/2508.18412v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.HeavyBall

/-!
# Momentum Gradient Descent, Heavy-Ball Bridge, and Jacobs' Adaptive Learning-Rate Scheme

This module formalizes the parameter-update algorithms from Section 4.2 (`main_v1.tex:798-826`)
under standard Lean axioms: gradient descent with momentum (`eq:GD momentum`), its exact bridge to
Polyak's heavy-ball iteration `Optimization.heavyBallIter`, and Jacobs' adaptive component-wise
learning-rate scheme (`eq:jacobs adaptation`) with positivity, EMA boundedness, and paper-parameter
specializations ($\gamma = 0.3$, $\theta = 0.7$, $\kappa = \eta_0 / 10$).

## Main declarations

- `Papers.arxiv_2508_18412.momentumGDStep`,
  `Papers.arxiv_2508_18412.momentumGDState`,
  `Papers.arxiv_2508_18412.momentumGDAlpha`,
  `Papers.arxiv_2508_18412.momentumGDW`,
  `Papers.arxiv_2508_18412.momentumGDStopCond`: momentum gradient descent trajectory
  (`eq:GD momentum`, `main_v1.tex:799-807`) and stopping criterion (`main_v1.tex:825`).
- `Papers.arxiv_2508_18412.momentumGD_beta_zero_eq_gd`,
  `Papers.arxiv_2508_18412.momentumGD_beta_zero_const_stepsize_eq`,
  `Papers.arxiv_2508_18412.momentumGD_const_stepsize_eq_heavyBallIter`,
  `Papers.arxiv_2508_18412.momentumGD_paper_params_stop`: $\beta = 0$ vanilla gradient descent
  reductions, exact Polyak heavy-ball equivalence (`main_v1.tex:808-809`), and stopping criterion
  characterization under paper parameters (`main_v1.tex:825`).
- `Papers.arxiv_2508_18412.jacobsEMAGrad`,
  `Papers.arxiv_2508_18412.jacobsLearningRate`,
  `Papers.arxiv_2508_18412.jacobsLearningRate_pos`,
  `Papers.arxiv_2508_18412.jacobsLearningRate_increase_of_pos`,
  `Papers.arxiv_2508_18412.jacobsLearningRate_decrease_of_neg`,
  `Papers.arxiv_2508_18412.jacobsLearningRate_strict_mono_or_contract`,
  `Papers.arxiv_2508_18412.abs_jacobsEMAGrad_le`,
  `Papers.arxiv_2508_18412.jacobsLearningRate_paper_params_pos`,
  `Papers.arxiv_2508_18412.abs_jacobsEMAGrad_paper_params_le`: Jacobs' adaptive learning-rate
  scheme, positivity, step monotonicity/contraction, EMA gradient bound, and paper-parameter
  specializations (`eq:jacobs adaptation`, `main_v1.tex:812-825`).
-/

public section

namespace Papers.arxiv_2508_18412

/-- One step of gradient descent with momentum (`eq:GD momentum`, `main_v1.tex:803-805`):
$w^{(i+1)} = \beta w^{(i)} + \nabla_\alpha L^{(i)}$,
$\alpha^{(i+1)} = \alpha^{(i)} - \eta \odot w^{(i+1)}$. -/
def momentumGDStep {K : ℕ} (grad : (Fin K → ℝ) → (Fin K → ℝ))
    (η : Fin K → ℝ) (β : ℝ) (st : (Fin K → ℝ) × (Fin K → ℝ)) :
    (Fin K → ℝ) × (Fin K → ℝ) :=
  let wNext : Fin K → ℝ := fun k ↦ β * st.2 k + grad st.1 k
  (fun k ↦ st.1 k - η k * wNext k, wNext)

theorem momentumGDStep_def {K : ℕ} (grad : (Fin K → ℝ) → (Fin K → ℝ))
    (η : Fin K → ℝ) (β : ℝ) (st : (Fin K → ℝ) × (Fin K → ℝ)) :
    momentumGDStep grad η β st =
      (fun k ↦ st.1 k - η k * (β * st.2 k + grad st.1 k),
        fun k ↦ β * st.2 k + grad st.1 k) :=
  by unfold momentumGDStep; rfl

/-- Paired trajectory `(α^{(i)}, w^{(i)})` initialized with zero momentum `w^{(0)} = 0`
(`eq:GD momentum`, `main_v1.tex:799-807`). -/
def momentumGDState {K : ℕ} (grad : (Fin K → ℝ) → (Fin K → ℝ))
    (η : ℕ → Fin K → ℝ) (β : ℝ) (α₀ : Fin K → ℝ) :
    ℕ → (Fin K → ℝ) × (Fin K → ℝ)
  | 0 => (α₀, 0)
  | i + 1 => momentumGDStep grad (η (i + 1)) β (momentumGDState grad η β α₀ i)

theorem momentumGDState_def {K : ℕ} (grad : (Fin K → ℝ) → (Fin K → ℝ))
    (η : ℕ → Fin K → ℝ) (β : ℝ) (α₀ : Fin K → ℝ) (i : ℕ) :
    momentumGDState grad η β α₀ i = match i with
      | 0 => (α₀, 0)
      | j + 1 => momentumGDStep grad (η (j + 1)) β (momentumGDState grad η β α₀ j) := by
  cases i with
  | zero => rfl
  | succ j => rfl

@[simp]
theorem momentumGDState_zero {K : ℕ} (grad : (Fin K → ℝ) → (Fin K → ℝ))
    (η : ℕ → Fin K → ℝ) (β : ℝ) (α₀ : Fin K → ℝ) :
    momentumGDState grad η β α₀ 0 = (α₀, 0) := by
  rw [momentumGDState_def]

theorem momentumGDState_succ {K : ℕ} (grad : (Fin K → ℝ) → (Fin K → ℝ))
    (η : ℕ → Fin K → ℝ) (β : ℝ) (α₀ : Fin K → ℝ) (i : ℕ) :
    momentumGDState grad η β α₀ (i + 1) =
      momentumGDStep grad (η (i + 1)) β (momentumGDState grad η β α₀ i) := by
  rw [momentumGDState_def]

/-- Parameter iterate `α^{(i)}` from `momentumGDState`. -/
def momentumGDAlpha {K : ℕ} (grad : (Fin K → ℝ) → (Fin K → ℝ))
    (η : ℕ → Fin K → ℝ) (β : ℝ) (α₀ : Fin K → ℝ) (i : ℕ) : Fin K → ℝ :=
  (momentumGDState grad η β α₀ i).1

theorem momentumGDAlpha_def {K : ℕ} (grad : (Fin K → ℝ) → (Fin K → ℝ))
    (η : ℕ → Fin K → ℝ) (β : ℝ) (α₀ : Fin K → ℝ) (i : ℕ) :
    momentumGDAlpha grad η β α₀ i = (momentumGDState grad η β α₀ i).1 :=
  by unfold momentumGDAlpha; rfl

@[simp]
theorem momentumGDAlpha_zero {K : ℕ} (grad : (Fin K → ℝ) → (Fin K → ℝ))
    (η : ℕ → Fin K → ℝ) (β : ℝ) (α₀ : Fin K → ℝ) :
    momentumGDAlpha grad η β α₀ 0 = α₀ := by
  rw [momentumGDAlpha_def, momentumGDState_zero]

/-- Momentum iterate `w^{(i)}` from `momentumGDState`. -/
def momentumGDW {K : ℕ} (grad : (Fin K → ℝ) → (Fin K → ℝ))
    (η : ℕ → Fin K → ℝ) (β : ℝ) (α₀ : Fin K → ℝ) (i : ℕ) : Fin K → ℝ :=
  (momentumGDState grad η β α₀ i).2

theorem momentumGDW_def {K : ℕ} (grad : (Fin K → ℝ) → (Fin K → ℝ))
    (η : ℕ → Fin K → ℝ) (β : ℝ) (α₀ : Fin K → ℝ) (i : ℕ) :
    momentumGDW grad η β α₀ i = (momentumGDState grad η β α₀ i).2 :=
  by unfold momentumGDW; rfl

@[simp]
theorem momentumGDW_zero {K : ℕ} (grad : (Fin K → ℝ) → (Fin K → ℝ))
    (η : ℕ → Fin K → ℝ) (β : ℝ) (α₀ : Fin K → ℝ) :
    momentumGDW grad η β α₀ 0 = 0 := by
  rw [momentumGDW_def, momentumGDState_zero]

/-- When inertia $\beta = 0$, `momentumGDAlpha` reduces to vanilla gradient descent
(`main_v1.tex:809`). -/
theorem momentumGD_beta_zero_eq_gd {K : ℕ} (grad : (Fin K → ℝ) → (Fin K → ℝ))
    (η : ℕ → Fin K → ℝ) (α₀ : Fin K → ℝ) (i : ℕ) (k : Fin K) :
    momentumGDAlpha grad η 0 α₀ (i + 1) k =
      momentumGDAlpha grad η 0 α₀ i k - η (i + 1) k * grad (momentumGDAlpha grad η 0 α₀ i) k := by
  rw [momentumGDAlpha_def, momentumGDState_succ, momentumGDStep_def]
  simp [momentumGDAlpha_def]

/-- With uniform constant learning rate $\eta^{(i)}_k = \eta_0$ and zero inertia $\beta = 0$,
`momentumGDAlpha` coincides with iterating the vanilla gradient descent map
`fun α ↦ α - η₀ • grad α` (`main_v1.tex:809`). -/
theorem momentumGD_beta_zero_const_stepsize_eq {K : ℕ}
    (grad : (Fin K → ℝ) → (Fin K → ℝ)) (η₀ : ℝ) (α₀ : Fin K → ℝ) (i : ℕ) :
    momentumGDAlpha grad (fun _ _ ↦ η₀) 0 α₀ i =
      (fun α : Fin K → ℝ ↦ α - η₀ • grad α)^[i] α₀ := by
  induction i with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    ext k
    rw [momentumGD_beta_zero_eq_gd, ih]
    simp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]

/-- With uniform constant learning rate $\eta^{(i)}_k = \eta_0$ and initial momentum $w^{(0)} = 0$,
`momentumGDAlpha` coincides identically with Polyak's heavy ball iteration
`Optimization.heavyBallIter grad η₀ β α₀ α₀ i` for all $i \in \mathbb{N}$
(`main_v1.tex:808-809`). -/
theorem momentumGD_const_stepsize_eq_heavyBallIter {K : ℕ}
    (grad : (Fin K → ℝ) → (Fin K → ℝ)) (η₀ β : ℝ) (α₀ : Fin K → ℝ) (i : ℕ) :
    momentumGDAlpha grad (fun _ _ ↦ η₀) β α₀ i =
      Optimization.heavyBallIter grad η₀ β α₀ α₀ i := by
  have hpair : ∀ n : ℕ,
      momentumGDAlpha grad (fun _ _ ↦ η₀) β α₀ n =
        Optimization.heavyBallIter grad η₀ β α₀ α₀ n ∧
      momentumGDAlpha grad (fun _ _ ↦ η₀) β α₀ (n + 1) =
        Optimization.heavyBallIter grad η₀ β α₀ α₀ (n + 1) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · rw [momentumGDAlpha_def, momentumGDState_zero, Optimization.heavyBallIter_zero]
      · ext k
        rw [momentumGDAlpha_def, momentumGDState_succ, momentumGDState_zero, momentumGDStep_def,
          Optimization.heavyBallIter_one]
        simp
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      ext k
      have hα0 := congrFun ih.1 k
      have hsucc1 : momentumGDAlpha grad (fun _ _ ↦ η₀) β α₀ (m + 1) k =
          momentumGDAlpha grad (fun _ _ ↦ η₀) β α₀ m k -
            η₀ * momentumGDW grad (fun _ _ ↦ η₀) β α₀ (m + 1) k := by
        rw [momentumGDAlpha_def, momentumGDState_succ, momentumGDStep_def, momentumGDW_def,
          momentumGDState_succ, momentumGDStep_def]
        rfl
      have hsucc2 : momentumGDAlpha grad (fun _ _ ↦ η₀) β α₀ (m + 2) k =
          momentumGDAlpha grad (fun _ _ ↦ η₀) β α₀ (m + 1) k -
            η₀ * (β * momentumGDW grad (fun _ _ ↦ η₀) β α₀ (m + 1) k +
              grad (momentumGDAlpha grad (fun _ _ ↦ η₀) β α₀ (m + 1)) k) := by
        rw [momentumGDAlpha_def, momentumGDState_succ, momentumGDStep_def, momentumGDAlpha_def,
          momentumGDW_def]
      rw [hsucc2, Optimization.heavyBallIter_succ_succ]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [← ih.2, ← hα0]
      have hW : momentumGDAlpha grad (fun _ _ ↦ η₀) β α₀ (m + 1) k -
          momentumGDAlpha grad (fun _ _ ↦ η₀) β α₀ m k =
          -(η₀ * momentumGDW grad (fun _ _ ↦ η₀) β α₀ (m + 1) k) := by
        linarith [hsucc1]
      rw [hW]
      ring
  exact (hpair i).1

/-- Stopping condition for momentum gradient descent (`main_v1.tex:825`): iterations stop at step
$i$ when $\|\nabla_\alpha L(\alpha^{(i)})\|_\infty < \mathrm{tol}$ or $i \ge \mathrm{maxIter}$. -/
def momentumGDStopCond {K : ℕ} (grad : (Fin K → ℝ) → (Fin K → ℝ))
    (η : ℕ → Fin K → ℝ) (β : ℝ) (α₀ : Fin K → ℝ) (tol : ℝ) (maxIter i : ℕ) : Prop :=
  ‖grad (momentumGDAlpha grad η β α₀ i)‖ < tol ∨ maxIter ≤ i

theorem momentumGDStopCond_def {K : ℕ} (grad : (Fin K → ℝ) → (Fin K → ℝ))
    (η : ℕ → Fin K → ℝ) (β : ℝ) (α₀ : Fin K → ℝ) (tol : ℝ) (maxIter i : ℕ) :
    momentumGDStopCond grad η β α₀ tol maxIter i =
      (‖grad (momentumGDAlpha grad η β α₀ i)‖ < tol ∨ maxIter ≤ i) := by
  unfold momentumGDStopCond; rfl

@[simp, grind =]
theorem momentumGDStopCond_iff {K : ℕ} (grad : (Fin K → ℝ) → (Fin K → ℝ))
    (η : ℕ → Fin K → ℝ) (β : ℝ) (α₀ : Fin K → ℝ) {tol : ℝ} (htol : 0 < tol)
    (maxIter i : ℕ) :
    momentumGDStopCond grad η β α₀ tol maxIter i ↔
      (∀ k : Fin K, |grad (momentumGDAlpha grad η β α₀ i) k| < tol) ∨ maxIter ≤ i := by
  rw [momentumGDStopCond_def, pi_norm_lt_iff htol]
  simp only [Real.norm_eq_abs]

/-- Exponential moving average of the partial derivative $\overline{\delta}_k^{(i)}$
(`main_v1.tex:821`):
$\overline{\delta}_k^{(i)} = (1 - \theta)\delta_k^{(i)} + \theta \overline{\delta}_k^{(i-1)}$
with $\overline{\delta}_k^{(-1)} = 0$. -/
def jacobsEMAGrad (δ : ℕ → ℝ) (θ : ℝ) : ℕ → ℝ
  | 0 => (1 - θ) * δ 0
  | i + 1 => (1 - θ) * δ (i + 1) + θ * jacobsEMAGrad δ θ i

theorem jacobsEMAGrad_def (δ : ℕ → ℝ) (θ : ℝ) (i : ℕ) :
    jacobsEMAGrad δ θ i = match i with
      | 0 => (1 - θ) * δ 0
      | j + 1 => (1 - θ) * δ (j + 1) + θ * jacobsEMAGrad δ θ j := by
  cases i with
  | zero => rfl
  | succ j => rfl

@[simp]
theorem jacobsEMAGrad_zero (δ : ℕ → ℝ) (θ : ℝ) :
    jacobsEMAGrad δ θ 0 = (1 - θ) * δ 0 := by
  rw [jacobsEMAGrad_def]

@[simp]
theorem jacobsEMAGrad_succ (δ : ℕ → ℝ) (θ : ℝ) (i : ℕ) :
    jacobsEMAGrad δ θ (i + 1) = (1 - θ) * δ (i + 1) + θ * jacobsEMAGrad δ θ i := by
  rw [jacobsEMAGrad_def]

/-- Jacobs' adaptive component-wise learning rate $\eta_k^{(i)}$ (`eq:jacobs adaptation`,
`main_v1.tex:812-818, 825`), initialized at $\eta_k^{(1)} = \eta_0$ with decay factor
$1 - \gamma$ (written $0 < \phi < 1$ in `main_v1.tex:817` for $\gamma$ in `815, 825`). -/
noncomputable def jacobsLearningRate (δ : ℕ → ℝ) (θ η₀ κ γ : ℝ) : ℕ → ℝ
  | 0 => η₀
  | 1 => η₀
  | i + 2 =>
    let prev := jacobsLearningRate δ θ η₀ κ γ (i + 1)
    let prod := jacobsEMAGrad δ θ i * δ (i + 1)
    if 0 < prod then prev + κ else if prod < 0 then (1 - γ) * prev else prev

theorem jacobsLearningRate_def (δ : ℕ → ℝ) (θ η₀ κ γ : ℝ) (i : ℕ) :
    jacobsLearningRate δ θ η₀ κ γ i = match i with
      | 0 => η₀
      | 1 => η₀
      | j + 2 =>
        let prev := jacobsLearningRate δ θ η₀ κ γ (j + 1)
        let prod := jacobsEMAGrad δ θ j * δ (j + 1)
        if 0 < prod then prev + κ else if prod < 0 then (1 - γ) * prev else prev := by
  rcases i with _ | _ | j <;> rfl

@[simp]
theorem jacobsLearningRate_zero (δ : ℕ → ℝ) (θ η₀ κ γ : ℝ) :
    jacobsLearningRate δ θ η₀ κ γ 0 = η₀ := by
  rw [jacobsLearningRate_def]

@[simp]
theorem jacobsLearningRate_one (δ : ℕ → ℝ) (θ η₀ κ γ : ℝ) :
    jacobsLearningRate δ θ η₀ κ γ 1 = η₀ := by
  rw [jacobsLearningRate_def]

theorem jacobsLearningRate_succ_succ (δ : ℕ → ℝ) (θ η₀ κ γ : ℝ) (i : ℕ) :
    jacobsLearningRate δ θ η₀ κ γ (i + 2) =
      let prev := jacobsLearningRate δ θ η₀ κ γ (i + 1)
      let prod := jacobsEMAGrad δ θ i * δ (i + 1)
      if 0 < prod then prev + κ else if prod < 0 then (1 - γ) * prev else prev := by
  rw [jacobsLearningRate_def]

/-- Positivity preservation of Jacobs' adaptive learning rate (`main_v1.tex:812-818`):
if $0 < \eta_0$, $0 < \kappa$, and $\gamma < 1$, then $0 < \eta_k^{(i)}$ for all $i$. -/
theorem jacobsLearningRate_pos {δ : ℕ → ℝ} {θ η₀ κ γ : ℝ}
    (hη : 0 < η₀) (hκ : 0 < κ) (hγ : γ < 1) (i : ℕ) :
    0 < jacobsLearningRate δ θ η₀ κ γ i := by
  induction i with
  | zero => simpa using hη
  | succ j ih =>
    cases j with
    | zero => simpa using hη
    | succ m =>
      rw [jacobsLearningRate_succ_succ]
      dsimp only
      split_ifs
      · exact add_pos ih hκ
      · exact mul_pos (sub_pos.mpr hγ) ih
      · exact ih

/-- Positivity of Jacobs' adaptive learning rate under the paper parameter choice $\gamma = 0.3$,
$\theta = 0.7$, $\kappa = \eta_0 / 10$ with $0 < \eta_0$ (`main_v1.tex:825`). -/
theorem jacobsLearningRate_paper_params_pos {δ : ℕ → ℝ} {η₀ : ℝ}
    (hη : 0 < η₀) (i : ℕ) :
    0 < jacobsLearningRate δ (0.7 : ℝ) η₀ (η₀ / 10) (0.3 : ℝ) i :=
  jacobsLearningRate_pos hη (by linarith) (by norm_num) i

/-- Additive increase of Jacobs' adaptive learning rate when
$\overline{\delta}_k^{(i)} \cdot \delta_k^{(i+1)} > 0$ (`eq:jacobs adaptation`,
`main_v1.tex:814`). -/
theorem jacobsLearningRate_increase_of_pos {δ : ℕ → ℝ} {θ η₀ κ γ : ℝ} (i : ℕ)
    (hpos : 0 < jacobsEMAGrad δ θ i * δ (i + 1)) :
    jacobsLearningRate δ θ η₀ κ γ (i + 2) = jacobsLearningRate δ θ η₀ κ γ (i + 1) + κ := by
  rw [jacobsLearningRate_succ_succ]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hpos h

/-- Multiplicative contraction of Jacobs' adaptive learning rate when
$\overline{\delta}_k^{(i)} \cdot \delta_k^{(i+1)} < 0$ (`eq:jacobs adaptation`,
`main_v1.tex:815`). -/
theorem jacobsLearningRate_decrease_of_neg {δ : ℕ → ℝ} {θ η₀ κ γ : ℝ} (i : ℕ)
    (hneg : jacobsEMAGrad δ θ i * δ (i + 1) < 0) :
    jacobsLearningRate δ θ η₀ κ γ (i + 2) =
      (1 - γ) * jacobsLearningRate δ θ η₀ κ γ (i + 1) := by
  rw [jacobsLearningRate_succ_succ]
  dsimp only
  rw [ite_eq_right_iff.mpr fun h ↦ absurd (hneg.trans h) (lt_irrefl _),
    ite_eq_left_iff.mpr fun h ↦ absurd hneg h]

/-- Strict increase on aligned gradient products and strict contraction on opposing gradient
products for Jacobs' adaptive learning rate (`eq:jacobs adaptation`, `main_v1.tex:812-818`). -/
theorem jacobsLearningRate_strict_mono_or_contract {δ : ℕ → ℝ} {θ η₀ κ γ : ℝ}
    (hη : 0 < η₀) (hκ : 0 < κ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (i : ℕ) :
    (0 < jacobsEMAGrad δ θ i * δ (i + 1) →
      jacobsLearningRate δ θ η₀ κ γ (i + 1) < jacobsLearningRate δ θ η₀ κ γ (i + 2)) ∧
    (jacobsEMAGrad δ θ i * δ (i + 1) < 0 →
      jacobsLearningRate δ θ η₀ κ γ (i + 2) < jacobsLearningRate δ θ η₀ κ γ (i + 1)) := by
  refine ⟨fun hpos ↦ ?_, fun hneg ↦ ?_⟩
  · rw [jacobsLearningRate_increase_of_pos i hpos]
    linarith
  · rw [jacobsLearningRate_decrease_of_neg i hneg]
    have hprev : 0 < jacobsLearningRate δ θ η₀ κ γ (i + 1) :=
      jacobsLearningRate_pos hη hκ hγ1 (i + 1)
    nlinarith

/-- Boundedness of the exponential moving average gradient `jacobsEMAGrad` when $0 \le \theta \le 1$
(`main_v1.tex:821`): if $|\delta_k^{(j)}| \le M$ for all $j \le i$, then
$|\overline{\delta}_k^{(i)}| \le M$. -/
theorem abs_jacobsEMAGrad_le {δ : ℕ → ℝ} {θ M : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ∀ (i : ℕ), (∀ j ≤ i, |δ j| ≤ M) → |jacobsEMAGrad δ θ i| ≤ M := by
  intro i
  induction i with
  | zero =>
    intro hδ
    have hM : 0 ≤ M := (abs_nonneg (δ 0)).trans (hδ 0 (le_refl 0))
    have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
    rw [jacobsEMAGrad_zero, abs_mul, abs_of_nonneg h1θ]
    calc
      (1 - θ) * |δ 0| ≤ (1 - θ) * M := mul_le_mul_of_nonneg_left (hδ 0 (le_refl 0)) h1θ
      _ ≤ 1 * M := mul_le_mul_of_nonneg_right (by linarith) hM
      _ = M := one_mul M
  | succ n ih =>
    intro hδ
    have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
    have ih' : |jacobsEMAGrad δ θ n| ≤ M := ih fun j hj ↦ hδ j (Nat.le_succ_of_le hj)
    rw [jacobsEMAGrad_succ]
    calc
      |(1 - θ) * δ (n + 1) + θ * jacobsEMAGrad δ θ n|
          ≤ |(1 - θ) * δ (n + 1)| + |θ * jacobsEMAGrad δ θ n| := abs_add_le _ _
      _ = (1 - θ) * |δ (n + 1)| + θ * |jacobsEMAGrad δ θ n| := by
        rw [abs_mul, abs_mul, abs_of_nonneg h1θ, abs_of_nonneg hθ0]
      _ ≤ (1 - θ) * M + θ * M :=
        add_le_add (mul_le_mul_of_nonneg_left (hδ (n + 1) (le_refl _)) h1θ)
          (mul_le_mul_of_nonneg_left ih' hθ0)
      _ = M := by ring

/-- Boundedness of Jacobs' EMA gradient under the paper parameter choice $\theta = 0.7$
(`main_v1.tex:825`). -/
theorem abs_jacobsEMAGrad_paper_params_le {δ : ℕ → ℝ} {M : ℝ}
    (i : ℕ) (hδ : ∀ j ≤ i, |δ j| ≤ M) :
    |jacobsEMAGrad δ (0.7 : ℝ) i| ≤ M :=
  abs_jacobsEMAGrad_le (by norm_num) (by norm_num) i hδ

/-- Paper-parameter configuration (`main_v1.tex:825`): starting from $\alpha^{(0)} = 0$,
$\beta = 0.9$, $\gamma = 0.3$, $\theta = 0.7$, $\kappa = \eta_0 / 10$, and stopping tolerance
$10^{-3}$ with maximum iteration $1000$, iterations stop at step $i$ iff every partial derivative
satisfies $|\nabla_\alpha L(\alpha^{(i)})_k| < 10^{-3}$ or $1000 \le i$. -/
theorem momentumGD_paper_params_stop {K : ℕ} (grad : (Fin K → ℝ) → (Fin K → ℝ))
    (η : ℕ → Fin K → ℝ) (i : ℕ) :
    momentumGDStopCond grad η (0.9 : ℝ) 0 (1e-3 : ℝ) 1000 i ↔
      (∀ k : Fin K, |grad (momentumGDAlpha grad η (0.9 : ℝ) 0 i) k| < (1e-3 : ℝ)) ∨
        1000 ≤ i :=
  momentumGDStopCond_iff grad η (0.9 : ℝ) 0 (by norm_num) 1000 i

end Papers.arxiv_2508_18412
