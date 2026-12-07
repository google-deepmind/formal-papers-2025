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
public import PaperLib.Optimization.InputConvexNetwork.Partial
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Hadamard Product and the Adam Optimizer on Euclidean Parameter Space

Formalization of the Adam optimization algorithm and its Hadamard second-moment update, closed-form
geometric moving-average expansions, bias-correction exactness, and coordinatewise / Euclidean
$\ell^2$ step-size bounds from Section 3.2 of De Deyn, Herty, and Samaey, *Mean-Field Model for
Two-Layer Neural Networks Trained with Consensus-Based Optimization* (`arXiv:2511.21466v3`). All
declarations build directly on the canonical upstream carriers `Optimization.hadamard`,
`Optimization.AdamParams`, `Optimization.AdamState`, `Optimization.adamStep`, and
`Optimization.adamRollout`, and are proved under standard Lean axioms.

## Main declarations

* `adamStep_secondMoment_eq_hadamard`: expresses the second-moment recursion via
  `Optimization.hadamard`.
* `adamRollout_init_firstMoment_eq_sum`, `adamRollout_init_secondMoment_eq_sum`: general
  geometric moving-average finite-sum expansions along `Optimization.adamRollout`.
* `adam_const_grad_biasCorrected_euclid`: constant-gradient exactness in `EuclideanSpace ℝ (Fin D)`.
* `abs_adamStep_params_sub_le_euclid`, `abs_adamRollout_step_le_of_bounded_euclid`,
  `abs_adamRollout_step_lt_lr_of_beta_eq_euclid`, `norm_adamRollout_step_lt_of_beta_eq_euclid`:
  coordinatewise and Euclidean $\ell^2$ step bounds specialized to `EuclideanSpace ℝ (Fin D)`.

## Source correspondence

* Adam moment recursions `\eqref{eq:adam_moments}`, bias correction
  `\eqref{eq:adam_moments_normal}`, and parameter update (188):
  `Optimization.AdamParams`, `Optimization.AdamState`, `Optimization.adamFirstMomentHat`,
  `Optimization.adamSecondMomentHat`, `Optimization.adamStep`, `Optimization.adamRollout`,
  `adamStep_secondMoment_eq_hadamard`, `adamRollout_init_firstMoment_eq_sum`,
  `adamRollout_init_secondMoment_eq_sum`, `adam_const_grad_biasCorrected_euclid`,
  `norm_adamRollout_step_lt_of_beta_eq_euclid`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2511_21466

/-! ### Adam Moment Expansions and Euclidean Parameter-Space Bounds -/

section AdamOptimizer

/-- Coordinatewise second-moment recursion `\eqref{eq:adam_moments}` expressed explicitly in terms
of the Hadamard product `Optimization.hadamard d.ofLp d.ofLp`. -/
theorem adamStep_secondMoment_eq_hadamard {D : ℕ} (cfg : Optimization.AdamParams)
    (st : Optimization.AdamState (Fin D)) (d : EuclideanSpace ℝ (Fin D)) :
    (Optimization.adamStep cfg st d.ofLp).secondMoment =
      fun i ↦ cfg.beta2 * st.secondMoment i +
        (1 - cfg.beta2) * Optimization.hadamard d.ofLp d.ofLp i := by
  funext i
  simp [Optimization.adamStep_secondMoment, Optimization.hadamard_apply, sq]

private lemma geomEma_step_eq (β : ℝ) (u : ℕ → ℝ) (x : ℕ → ℝ) (hx0 : x 0 = 0)
    (hstep : ∀ k, x (k + 1) = β * x k + (1 - β) * u k) (k : ℕ) :
    x k = (1 - β) * ∑ j ∈ Finset.range k, β ^ (k - 1 - j) * u j := by
  induction k with
  | zero => simp [hx0]
  | succ k ih =>
    rw [hstep k, ih, Finset.sum_range_succ, Nat.succ_sub_one, Nat.sub_self, pow_zero, one_mul,
      mul_add]
    congr 1
    rw [mul_left_comm β (1 - β), Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun j hj ↦ ?_)
    have hj_lt : j < k := Finset.mem_range.mp hj
    have hexp : k - j = (k - 1 - j) + 1 := by omega
    rw [hexp, pow_succ', mul_assoc]

/-- Closed-form geometric series expansion for the first moment along a general
`Optimization.adamRollout` initialized at `Optimization.AdamState.init θ₀`. -/
theorem adamRollout_init_firstMoment_eq_sum {ι : Type*} (cfg : Optimization.AdamParams)
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (k : ℕ) (θ₀ : ι → ℝ) (i : ι) :
    (Optimization.adamRollout cfg grad k (Optimization.AdamState.init θ₀)).firstMoment i =
      (1 - cfg.beta1) * ∑ j ∈ Finset.range k, cfg.beta1 ^ (k - 1 - j) *
        grad j (Optimization.adamRollout cfg grad j (Optimization.AdamState.init θ₀)).params i :=
  geomEma_step_eq cfg.beta1
    (fun j ↦
      grad j (Optimization.adamRollout cfg grad j (Optimization.AdamState.init θ₀)).params i)
    (fun m ↦
      (Optimization.adamRollout cfg grad m (Optimization.AdamState.init θ₀)).firstMoment i)
    rfl (fun m ↦ by simp) k

/-- Closed-form geometric series expansion for the second moment along a general
`Optimization.adamRollout` initialized at `Optimization.AdamState.init θ₀`, expressed via
`Optimization.hadamard`. -/
theorem adamRollout_init_secondMoment_eq_sum {ι : Type*} (cfg : Optimization.AdamParams)
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (k : ℕ) (θ₀ : ι → ℝ) (i : ι) :
    (Optimization.adamRollout cfg grad k (Optimization.AdamState.init θ₀)).secondMoment i =
      (1 - cfg.beta2) * ∑ j ∈ Finset.range k, cfg.beta2 ^ (k - 1 - j) *
        Optimization.hadamard
          (grad j (Optimization.adamRollout cfg grad j (Optimization.AdamState.init θ₀)).params)
          (grad j (Optimization.adamRollout cfg grad j (Optimization.AdamState.init θ₀)).params)
          i :=
  geomEma_step_eq cfg.beta2
    (fun j ↦
      let gj :=
        grad j (Optimization.adamRollout cfg grad j (Optimization.AdamState.init θ₀)).params
      Optimization.hadamard gj gj i)
    (fun m ↦
      (Optimization.adamRollout cfg grad m (Optimization.AdamState.init θ₀)).secondMoment i)
    rfl (fun m ↦ by simp [sq]) k

/-- On a constant Euclidean gradient sequence `d j = g` (`j ≤ k`), Adam's bias-corrected moments at
step `k + 1` recover `g` and `g ⊙ g` (`Optimization.hadamard g.ofLp g.ofLp`) exactly. -/
theorem adam_const_grad_biasCorrected_euclid {D : ℕ} {cfg : Optimization.AdamParams}
    (hcfg : cfg.IsAdmissible) (θ₀ g : EuclideanSpace ℝ (Fin D))
    (d : ℕ → EuclideanSpace ℝ (Fin D)) (k : ℕ) (hconst : ∀ j ≤ k, d j = g) :
    (WithLp.toLp 2 (Optimization.adamFirstMomentHat cfg
      (Optimization.adamRollout cfg (fun m _ ↦ if m ≤ k then (d m).ofLp else g.ofLp)
        (k + 1) (Optimization.AdamState.init θ₀.ofLp))) = g) ∧
    (Optimization.adamSecondMomentHat cfg
      (Optimization.adamRollout cfg (fun m _ ↦ if m ≤ k then (d m).ofLp else g.ofLp)
        (k + 1) (Optimization.AdamState.init θ₀.ofLp)) =
      Optimization.hadamard g.ofLp g.ofLp) := by
  have hc : ∀ m (_ : Fin D → ℝ) (i : Fin D),
      (if m ≤ k then (d m).ofLp else g.ofLp) i = g i := by
    intro m _ i
    split_ifs with hm
    · rw [hconst m hm]
    · rfl
  refine ⟨?_, ?_⟩
  · ext i
    exact Optimization.adamFirstMomentHat_rollout_init_const cfg
      (fun m _ ↦ if m ≤ k then (d m).ofLp else g.ofLp) (k + 1) θ₀.ofLp i (g i) hcfg
      (Nat.succ_ne_zero k) (fun m θ ↦ hc m θ i)
  · funext i
    rw [Optimization.hadamard_apply, ← sq]
    exact Optimization.adamSecondMomentHat_rollout_init_const cfg
      (fun m _ ↦ if m ≤ k then (d m).ofLp else g.ofLp) (k + 1) θ₀.ofLp i (g i) hcfg
      (Nat.succ_ne_zero k) (fun m θ ↦ hc m θ i)

/-- Single-step coordinate displacement bound on `EuclideanSpace ℝ (Fin D)` via
`Optimization.abs_adamStep_params_sub_le`. -/
theorem abs_adamStep_params_sub_le_euclid {D : ℕ} {cfg : Optimization.AdamParams}
    (hcfg : cfg.IsAdmissible) (st : Optimization.AdamState (Fin D))
    (d : EuclideanSpace ℝ (Fin D)) (i : Fin D) :
    |(Optimization.adamStep cfg st d.ofLp).params i - st.params i| ≤
      cfg.lr * |Optimization.adamFirstMomentHat cfg (Optimization.adamStep cfg st d.ofLp) i| /
        cfg.eps :=
  Optimization.abs_adamStep_params_sub_le cfg st d.ofLp i hcfg

/-- Bounded-gradient coordinate step envelope on `EuclideanSpace ℝ (Fin D)` via
`Optimization.abs_adamRollout_init_step_le_of_bounded`. -/
theorem abs_adamRollout_step_le_of_bounded_euclid {D : ℕ} {cfg : Optimization.AdamParams}
    (hcfg : cfg.IsAdmissible) (M : ℝ) (θ₀ : EuclideanSpace ℝ (Fin D))
    (d : ℕ → EuclideanSpace ℝ (Fin D)) (k : ℕ) (hbd : ∀ j ≤ k, ∀ i : Fin D, |d j i| ≤ M)
    (i : Fin D) :
    |(Optimization.adamRollout cfg (fun m _ ↦ (d m).ofLp) (k + 1)
        (Optimization.AdamState.init θ₀.ofLp)).params i -
      (Optimization.adamRollout cfg (fun m _ ↦ (d m).ofLp) k
        (Optimization.AdamState.init θ₀.ofLp)).params i| ≤
      cfg.lr * M / cfg.eps :=
  Optimization.abs_adamRollout_init_step_le_of_bounded cfg (fun m _ ↦ (d m).ofLp) k θ₀.ofLp i M
    hcfg fun j hj ↦ hbd j hj i

/-- Equal-decay (`β₁ = β₂`) coordinate step bound `< cfg.lr` on `EuclideanSpace ℝ (Fin D)` via
`Optimization.abs_adamRollout_init_step_lt_lr_of_beta_eq`. -/
theorem abs_adamRollout_step_lt_lr_of_beta_eq_euclid {D : ℕ} {cfg : Optimization.AdamParams}
    (hcfg : cfg.IsAdmissible) (hβ : cfg.beta1 = cfg.beta2) (θ₀ : EuclideanSpace ℝ (Fin D))
    (d : ℕ → EuclideanSpace ℝ (Fin D)) (k : ℕ) (i : Fin D) :
    |(Optimization.adamRollout cfg (fun m _ ↦ (d m).ofLp) (k + 1)
        (Optimization.AdamState.init θ₀.ofLp)).params i -
      (Optimization.adamRollout cfg (fun m _ ↦ (d m).ofLp) k
        (Optimization.AdamState.init θ₀.ofLp)).params i| < cfg.lr :=
  Optimization.abs_adamRollout_init_step_lt_lr_of_beta_eq cfg (fun m _ ↦ (d m).ofLp) k θ₀.ofLp i
    hcfg hβ

/-- Equal-decay (`β₁ = β₂`) Euclidean $\ell^2$ step bound: for `0 < D`, every Adam step in
`EuclideanSpace ℝ (Fin D)` satisfies `‖θ^{k+1} - θ^k‖ < √D * cfg.lr`. -/
theorem norm_adamRollout_step_lt_of_beta_eq_euclid {D : ℕ} (hD : 0 < D)
    {cfg : Optimization.AdamParams} (hcfg : cfg.IsAdmissible) (hβ : cfg.beta1 = cfg.beta2)
    (θ₀ : EuclideanSpace ℝ (Fin D)) (d : ℕ → EuclideanSpace ℝ (Fin D)) (k : ℕ) :
    ‖WithLp.toLp 2 (Optimization.adamRollout cfg (fun m _ ↦ (d m).ofLp) (k + 1)
        (Optimization.AdamState.init θ₀.ofLp)).params -
      WithLp.toLp 2 (Optimization.adamRollout cfg (fun m _ ↦ (d m).ofLp) k
        (Optimization.AdamState.init θ₀.ofLp)).params‖ < Real.sqrt D * cfg.lr := by
  have hcoord : ∀ i : Fin D,
      |(Optimization.adamRollout cfg (fun m _ ↦ (d m).ofLp) (k + 1)
          (Optimization.AdamState.init θ₀.ofLp)).params i -
        (Optimization.adamRollout cfg (fun m _ ↦ (d m).ofLp) k
          (Optimization.AdamState.init θ₀.ofLp)).params i| ^ 2 < cfg.lr ^ 2 := by
    intro i
    have hlt := abs_adamRollout_step_lt_lr_of_beta_eq_euclid hcfg hβ θ₀ d k i
    have hnn : 0 ≤ |(|(Optimization.adamRollout cfg (fun m _ ↦ (d m).ofLp) (k + 1)
        (Optimization.AdamState.init θ₀.ofLp)).params i -
      (Optimization.adamRollout cfg (fun m _ ↦ (d m).ofLp) k
        (Optimization.AdamState.init θ₀.ofLp)).params i|)| := abs_nonneg _
    nlinarith [abs_nonneg ((Optimization.adamRollout cfg (fun m _ ↦ (d m).ofLp) (k + 1)
        (Optimization.AdamState.init θ₀.ofLp)).params i -
      (Optimization.adamRollout cfg (fun m _ ↦ (d m).ofLp) k
        (Optimization.AdamState.init θ₀.ofLp)).params i), hcfg.lr_pos]
  have hsq :
      ‖WithLp.toLp 2 (Optimization.adamRollout cfg (fun m _ ↦ (d m).ofLp) (k + 1)
          (Optimization.AdamState.init θ₀.ofLp)).params -
        WithLp.toLp 2 (Optimization.adamRollout cfg (fun m _ ↦ (d m).ofLp) k
          (Optimization.AdamState.init θ₀.ofLp)).params‖ ^ 2 <
        (Real.sqrt D * cfg.lr) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hsum_lt :
        ∑ i : Fin D,
          ((WithLp.toLp 2 (Optimization.adamRollout cfg (fun m _ ↦ (d m).ofLp) (k + 1)
              (Optimization.AdamState.init θ₀.ofLp)).params -
            WithLp.toLp 2 (Optimization.adamRollout cfg (fun m _ ↦ (d m).ofLp) k
              (Optimization.AdamState.init θ₀.ofLp)).params) i) ^ 2 <
          ∑ _i : Fin D, cfg.lr ^ 2 := by
      refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, hD⟩, Finset.mem_univ _⟩ fun i _ ↦ ?_
      rw [PiLp.sub_apply, PiLp.toLp_apply, PiLp.toLp_apply, ← sq_abs]
      exact hcoord i
    have hD_sq : ∑ _i : Fin D, cfg.lr ^ 2 = (Real.sqrt D * cfg.lr) ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow,
        Real.sq_sqrt (Nat.cast_nonneg D)]
    exact hD_sq ▸ hsum_lt
  nlinarith [norm_nonneg (WithLp.toLp 2 (Optimization.adamRollout cfg (fun m _ ↦ (d m).ofLp)
    (k + 1) (Optimization.AdamState.init θ₀.ofLp)).params -
    WithLp.toLp 2 (Optimization.adamRollout cfg (fun m _ ↦ (d m).ofLp) k
    (Optimization.AdamState.init θ₀.ofLp)).params),
    mul_nonneg (Real.sqrt_nonneg D) hcfg.lr_pos.le]

end AdamOptimizer

end Papers.arxiv_2511_21466
