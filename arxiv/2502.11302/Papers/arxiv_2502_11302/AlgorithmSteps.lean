module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank E. Curtis, Shima Dezfulian, Andreas
   Waechter, "An interior-point algorithm for continuous nonlinearly constrained optimization
   with noisy function and derivative evaluations", arXiv:2502.11302 (v1),
   https://arxiv.org/abs/2502.11302, DOI: https://doi.org/10.1007/s10107-026-02433-2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_11302.Subproblems

/-!
# Merit Function, Merit-Parameter Update, Line Search, and Slack Reset (`arxiv-2502.11302`)

Formalizes Sections 3 and 4.2 of Curtis, Dezfulian, and Wächter: true/noisy barrier merit
functions, model reduction, `ModelRedCond`, `tauStep` update (`(18)`),
fraction-to-the-boundary bound (`(19)`), relaxed Armijo backtracking
(`(20)`), and slack reset (`(21)`, `Remark 3.1`).

## Main declarations

- Merit & model reduction: `NlpProblem.trueMerit`, `NoisyOracle.merit`,
  `abs_trueMerit_sub_merit_le`, `modelRed`, `ModelRedCond`, `tauTrialVal`, `tauStep`,
  `tauStep_pos_of_pos`, `modelRedCond_tauStep`.
- Line search & slack reset: `fracToBoundaryBound`, `IsFracToBoundary`,
  `neg_etaS_le_mul_of_le_fracToBoundaryBound`, `inv_fracToBoundaryBound_le`, `SatisfiesArmijo`,
  `exists_armijo_pow_two`, `slackReset`, `merit_slackReset_le`.

## Source correspondence

* `body.tex`, Section 3:
  `Eq. (15)`, `Eq. (16)`, `Eq. (17)`, `Eq. (18)`, `Eq. (19)`, `Eq. (20)`,
  `Eq. (21)`, `Remark 3.1`.

## Formalization notes

* Trial-segment slack bound (`body.tex:55, 765, 794`): `neg_etaS_le_mul_of_le_fracToBoundaryBound`
  gives componentwise `-η_s ≤ α d_k^s`.
-/

public section

open Filter Matrix Set
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator MatrixOrder Topology

namespace Papers.arxiv_2502_11302

noncomputable section

private lemma inner_toEuclideanLin_eq_transpose {m p : Type*} [Fintype m] [DecidableEq m]
    [Fintype p] [DecidableEq p] (A : Matrix m p ℝ) (x : EuclideanSpace ℝ p)
    (y : EuclideanSpace ℝ m) : ⟪A.toEuclideanLin x, y⟫_ℝ = ⟪x, Aᵀ.toEuclideanLin y⟫_ℝ := by
  have hadj : Aᵀ.toEuclideanLin = LinearMap.adjoint A.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [hadj, LinearMap.adjoint_inner_right]

/-! ### 4. Merit Function, Model Reduction, and Merit Parameter Update -/

section MeritAndTau

variable {n q : ℕ}

/-- True barrier merit function `ϕ̄(z, τ) = τ f̄(z) + ‖c̄(z)‖`. -/
def NlpProblem.trueMerit (P : NlpProblem n q) (μ τ : ℝ)
    (z : EuclideanSpace ℝ (Fin n ⊕ Fin q)) : ℝ :=
  τ * P.trueBarrierObj μ z + ‖P.trueBarrierCon z‖

/-- Noisy barrier merit function `ϕ(z, τ) = τ f(z) + ‖c(z)‖`. -/
def NoisyOracle.merit (O : NoisyOracle n q) (μ τ : ℝ)
    (z : EuclideanSpace ℝ (Fin n ⊕ Fin q)) : ℝ :=
  τ * O.barrierObj μ z + ‖O.barrierCon z‖

theorem NlpProblem.trueMerit_def (P : NlpProblem n q) (μ τ : ℝ)
    (z : EuclideanSpace ℝ (Fin n ⊕ Fin q)) :
    P.trueMerit μ τ z = τ * P.trueBarrierObj μ z + ‖P.trueBarrierCon z‖ := by rfl

theorem NoisyOracle.merit_def (O : NoisyOracle n q) (μ τ : ℝ)
    (z : EuclideanSpace ℝ (Fin n ⊕ Fin q)) :
    O.merit μ τ z = τ * O.barrierObj μ z + ‖O.barrierCon z‖ := by rfl

theorem abs_trueMerit_sub_merit_le {P : NlpProblem n q} {O : NoisyOracle n q} {ε : NoiseBounds}
    {X : Set (EuclideanSpace ℝ (Fin n))} {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    (hErr : AssumptionErr0 P O ε X xSeq) (μ : ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    {z : EuclideanSpace ℝ (Fin n ⊕ Fin q)} (hx : primalX z ∈ X) :
    |P.trueMerit μ τ z - O.merit μ τ z| ≤ τ * ε.epsF + ε.epsC := by
  rw [NlpProblem.trueMerit_def, NoisyOracle.merit_def]
  have hobj := mul_le_mul_of_nonneg_left (hErr.barrierObj_error_le μ hx) hτ
  have hcon := (abs_norm_sub_norm_le _ _).trans (hErr.barrierCon_error_le hx)
  rw [show τ * P.trueBarrierObj μ z + ‖P.trueBarrierCon z‖ -
      (τ * O.barrierObj μ z + ‖O.barrierCon z‖) =
      τ * (P.trueBarrierObj μ z - O.barrierObj μ z) +
        (‖P.trueBarrierCon z‖ - ‖O.barrierCon z‖) by ring]
  have habs := abs_add_le (τ * (P.trueBarrierObj μ z - O.barrierObj μ z))
    (‖P.trueBarrierCon z‖ - ‖O.barrierCon z‖)
  rw [abs_mul, abs_of_nonneg hτ] at habs; linarith

/-- Linearized merit model reduction `Δm(d, τ) = -τ ⟨g, d⟩ + ‖c‖ - ‖c + J d‖`
(`(15)`). -/
def modelRed (g : EuclideanSpace ℝ (Fin n ⊕ Fin q)) (c : EuclideanSpace ℝ (Fin q))
    (J : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ) (d : EuclideanSpace ℝ (Fin n ⊕ Fin q)) (τ : ℝ) : ℝ :=
  -τ * ⟪g, d⟫_ℝ + ‖c‖ - ‖c + J.toEuclideanLin d‖

theorem modelRed_def (g : EuclideanSpace ℝ (Fin n ⊕ Fin q)) (c : EuclideanSpace ℝ (Fin q))
    (J : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ) (d : EuclideanSpace ℝ (Fin n ⊕ Fin q)) (τ : ℝ) :
    modelRed g c J d τ = -τ * ⟪g, d⟫_ℝ + ‖c‖ - ‖c + J.toEuclideanLin d‖ := by rfl

theorem modelRed_eq_of_con_eq (g : EuclideanSpace ℝ (Fin n ⊕ Fin q))
    (c : EuclideanSpace ℝ (Fin q)) (J : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ)
    {v d : EuclideanSpace ℝ (Fin n ⊕ Fin q)} (hcon : J.toEuclideanLin d = J.toEuclideanLin v)
    (τ : ℝ) : modelRed g c J d τ = -τ * ⟪g, d⟫_ℝ + ‖c‖ - ‖c + J.toEuclideanLin v‖ := by
  rw [modelRed_def, hcon]

/-- Model-reduction condition `(16)`. -/
@[expose] def ModelRedCond (σ : ℝ) (g : EuclideanSpace ℝ (Fin n ⊕ Fin q))
    (W : Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ) (c : EuclideanSpace ℝ (Fin q))
    (J : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ) (v u d : EuclideanSpace ℝ (Fin n ⊕ Fin q))
    (τ : ℝ) : Prop :=
  modelRed g c J d τ ≥
    (1 / 2 : ℝ) * τ * ⟪u, W.toEuclideanLin u⟫_ℝ + σ * (‖c‖ - ‖c + J.toEuclideanLin v‖)

theorem modelRedCond_def (σ : ℝ) (g : EuclideanSpace ℝ (Fin n ⊕ Fin q))
    (W : Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ) (c : EuclideanSpace ℝ (Fin q))
    (J : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ) (v u d : EuclideanSpace ℝ (Fin n ⊕ Fin q))
    (τ : ℝ) :
    ModelRedCond σ g W c J v u d τ ↔
      modelRed g c J d τ ≥
        (1 / 2 : ℝ) * τ * ⟪u, W.toEuclideanLin u⟫_ℝ + σ * (‖c‖ - ‖c + J.toEuclideanLin v‖) :=
  by rfl

/-- Trial merit parameter `τ_k^{trial} ∈ ℝ ∪ {∞}` (`(17)`). -/
def tauTrialVal (σ : ℝ) (g : EuclideanSpace ℝ (Fin n ⊕ Fin q)) (c : EuclideanSpace ℝ (Fin q))
    (J : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ) (W : Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ)
    (v u d : EuclideanSpace ℝ (Fin n ⊕ Fin q)) : WithTop ℝ :=
  let denom : ℝ := ⟪g, d⟫_ℝ + (1 / 2 : ℝ) * ⟪u, W.toEuclideanLin u⟫_ℝ
  if denom ≤ 0 then ⊤ else ↑((1 - σ) * (‖c‖ - ‖c + J.toEuclideanLin v‖) / denom)

theorem tauTrialVal_def (σ : ℝ) (g : EuclideanSpace ℝ (Fin n ⊕ Fin q))
    (c : EuclideanSpace ℝ (Fin q)) (J : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ)
    (W : Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ) (v u d : EuclideanSpace ℝ (Fin n ⊕ Fin q)) :
    tauTrialVal σ g c J W v u d =
      let denom : ℝ := ⟪g, d⟫_ℝ + (1 / 2 : ℝ) * ⟪u, W.toEuclideanLin u⟫_ℝ
      if denom ≤ 0 then ⊤
      else ↑((1 - σ) * (‖c‖ - ‖c + J.toEuclideanLin v‖) / denom) := by rfl

/-- Merit parameter update rule `(18)`. -/
def tauStep (σ δτ τPrev : ℝ) (g : EuclideanSpace ℝ (Fin n ⊕ Fin q))
    (c : EuclideanSpace ℝ (Fin q)) (J : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ)
    (W : Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ) (v u d : EuclideanSpace ℝ (Fin n ⊕ Fin q)) :
    ℝ :=
  let denom : ℝ := ⟪g, d⟫_ℝ + (1 / 2 : ℝ) * ⟪u, W.toEuclideanLin u⟫_ℝ
  if (τPrev : WithTop ℝ) ≤ tauTrialVal σ g c J W v u d then τPrev
  else min ((1 - δτ) * τPrev) ((1 - σ) * (‖c‖ - ‖c + J.toEuclideanLin v‖) / denom)

theorem tauStep_def (σ δτ τPrev : ℝ) (g : EuclideanSpace ℝ (Fin n ⊕ Fin q))
    (c : EuclideanSpace ℝ (Fin q)) (J : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ)
    (W : Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ) (v u d : EuclideanSpace ℝ (Fin n ⊕ Fin q)) :
    tauStep σ δτ τPrev g c J W v u d =
      let denom : ℝ := ⟪g, d⟫_ℝ + (1 / 2 : ℝ) * ⟪u, W.toEuclideanLin u⟫_ℝ
      if (τPrev : WithTop ℝ) ≤ tauTrialVal σ g c J W v u d then τPrev
      else min ((1 - δτ) * τPrev) ((1 - σ) * (‖c‖ - ‖c + J.toEuclideanLin v‖) / denom) := by rfl

theorem tauStep_le (σ δτ : ℝ) (hδ : 0 ≤ δτ) {τPrev : ℝ} (hτ : 0 ≤ τPrev)
    (g : EuclideanSpace ℝ (Fin n ⊕ Fin q)) (c : EuclideanSpace ℝ (Fin q))
    (J : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ) (W : Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ)
    (v u d : EuclideanSpace ℝ (Fin n ⊕ Fin q)) :
    tauStep σ δτ τPrev g c J W v u d ≤ τPrev := by
  rw [tauStep_def]; split_ifs; exacts [le_rfl, min_le_of_left_le (by nlinarith)]

private lemma denom_pos_of_not_le_tauTrialVal {σ τPrev : ℝ}
    {g v u d : EuclideanSpace ℝ (Fin n ⊕ Fin q)} {c : EuclideanSpace ℝ (Fin q)}
    {J : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ} {W : Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ}
    (hle : ¬ (τPrev : WithTop ℝ) ≤ tauTrialVal σ g c J W v u d) :
    0 < ⟪g, d⟫_ℝ + (1 / 2 : ℝ) * ⟪u, W.toEuclideanLin u⟫_ℝ := by
  by_contra hdn; push Not at hdn; apply hle; dsimp only [tauTrialVal]
  split_ifs with hdn2; exacts [le_top, False.elim (hdn2 hdn)]

theorem tauStep_nonneg {σ δτ τPrev : ℝ} (hσ : σ ≤ 1) (hδ : δτ ≤ 1) (hτ : 0 ≤ τPrev)
    (g : EuclideanSpace ℝ (Fin n ⊕ Fin q)) (c : EuclideanSpace ℝ (Fin q))
    (J : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ) (W : Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ)
    (v u d : EuclideanSpace ℝ (Fin n ⊕ Fin q)) (hprog : 0 ≤ ‖c‖ - ‖c + J.toEuclideanLin v‖) :
    0 ≤ tauStep σ δτ τPrev g c J W v u d := by
  rw [tauStep_def]; split_ifs with hle
  · exact hτ
  · exact le_min (mul_nonneg (sub_nonneg.mpr hδ) hτ)
      (div_nonneg (mul_nonneg (sub_nonneg.mpr hσ) hprog) (denom_pos_of_not_le_tauTrialVal hle).le)

theorem tauStep_pos_of_denom_le_or_progress_pos {σ δτ τPrev : ℝ}
    (hσ : σ < 1) (hδ : δτ < 1) (hτ : 0 < τPrev)
    (g : EuclideanSpace ℝ (Fin n ⊕ Fin q)) (c : EuclideanSpace ℝ (Fin q))
    (J : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ) (W : Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ)
    (v u d : EuclideanSpace ℝ (Fin n ⊕ Fin q))
    (hcase : ⟪g, d⟫_ℝ + (1 / 2 : ℝ) * ⟪u, W.toEuclideanLin u⟫_ℝ ≤ 0 ∨
      0 < ‖c‖ - ‖c + J.toEuclideanLin v‖) :
    0 < tauStep σ δτ τPrev g c J W v u d := by
  rw [tauStep_def]; split_ifs with hle
  · exact hτ
  · have hd := denom_pos_of_not_le_tauTrialVal hle
    exact lt_min (mul_pos (sub_pos.mpr hδ) hτ) (div_pos (mul_pos (sub_pos.mpr hσ)
      (hcase.elim (fun h ↦ False.elim (h.not_gt hd)) id)) hd)

theorem tauStep_pos_of_pos {σ δτ τPrev ω : ℝ} (hσ : σ < 1) (hδ : δτ < 1) (hτ : 0 < τPrev)
    (hω : 0 < ω) {g v u d : EuclideanSpace ℝ (Fin n ⊕ Fin q)} {c y : EuclideanSpace ℝ (Fin q)}
    {J : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ} {W : Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ}
    (hv : IsNormalTRStep J c ω v) (hsol : IsPerturbedNewtonSol W J g v d y) (hu : u = tangStep d v)
    (hpsd : ∀ p : EuclideanSpace ℝ (Fin n ⊕ Fin q),
      J.toEuclideanLin p = 0 → 0 ≤ ⟪p, W.toEuclideanLin p⟫_ℝ) :
    0 < tauStep σ δτ τPrev g c J W v u d := by
  refine tauStep_pos_of_denom_le_or_progress_pos hσ hδ hτ g c J W v u d ?_
  by_cases hc : Jᵀ.toEuclideanLin c = 0
  · left
    have hdu : d = u := by
      rw [hu, tangStep_def, hv.eq_zero_of_transpose_mulVec_eq_zero hc, sub_zero]
    have hJu : J.toEuclideanLin u = 0 := by rw [hu]; exact hsol.J_tangStep_eq_zero
    have h1 : W.toEuclideanLin u + Jᵀ.toEuclideanLin y = -g := by simpa only [← hdu] using hsol.1
    have h2 : g = -(W.toEuclideanLin u + Jᵀ.toEuclideanLin y) :=
      eq_neg_of_add_eq_zero_left (by rw [add_comm, h1, neg_add_cancel])
    have hinner : ⟪g, d⟫_ℝ = -⟪u, W.toEuclideanLin u⟫_ℝ := by
      rw [hdu, h2, inner_neg_left, inner_add_left, real_inner_comm (W.toEuclideanLin u) u,
        inner_toEuclideanLin_eq_transpose Jᵀ y u, Matrix.transpose_transpose, hJu,
        inner_zero_right, add_zero]
    rw [hinner]; linarith [hpsd u hJu]
  · exact Or.inr ((hv.progress_pos_iff hω).mpr hc)

theorem modelRedCond_tauStep {σ δτ τPrev : ℝ} (hσ : σ ≤ 1) (hδ : δτ ≤ 1) (hτ : 0 ≤ τPrev)
    (g : EuclideanSpace ℝ (Fin n ⊕ Fin q)) (c : EuclideanSpace ℝ (Fin q))
    (J : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ) (W : Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ)
    {v u d : EuclideanSpace ℝ (Fin n ⊕ Fin q)} (hcon : J.toEuclideanLin d = J.toEuclideanLin v)
    (hprog : 0 ≤ ‖c‖ - ‖c + J.toEuclideanLin v‖) :
    ModelRedCond σ g W c J v u d (tauStep σ δτ τPrev g c J W v u d) := by
  rw [modelRedCond_def, modelRed_eq_of_con_eq g c J hcon]
  let τ := tauStep σ δτ τPrev g c J W v u d
  let denom := ⟪g, d⟫_ℝ + (1 / 2 : ℝ) * ⟪u, W.toEuclideanLin u⟫_ℝ
  let Δv := ‖c‖ - ‖c + J.toEuclideanLin v‖
  have hprod : τ * denom ≤ (1 - σ) * Δv := by
    by_cases hd : denom ≤ 0
    · exact (mul_nonpos_of_nonneg_of_nonpos (tauStep_nonneg hσ hδ hτ g c J W v u d hprog)
        hd).trans (mul_nonneg (sub_nonneg.mpr hσ) hprog)
    · have htrial : tauTrialVal σ g c J W v u d = ↑((1 - σ) * Δv / denom) := by
        dsimp only [tauTrialVal]; split_ifs with hd2; exacts [False.elim (hd hd2), rfl]
      have hτ_le : τ ≤ (1 - σ) * Δv / denom := by
        dsimp only [τ, tauStep]; split_ifs with hle
        exacts [WithTop.coe_le_coe.mp (htrial ▸ hle), min_le_right _ _]
      exact (le_div_iff₀ (lt_of_not_ge hd)).mp hτ_le
  have halg : τ * denom = τ * ⟪g, d⟫_ℝ + (1 / 2 : ℝ) * τ * ⟪u, W.toEuclideanLin u⟫_ℝ := by
    simp only [denom]; ring
  dsimp only [τ, Δv] at hprod halg; linarith

end MeritAndTau

/-! ### 5. Fraction-to-the-Boundary, Armijo Backtracking, and Slack Reset -/

section LineSearchAndSlackReset

variable {n q : ℕ}

private lemma le_fold_min_iff {ι : Type*} (S : Finset ι) (b : ℝ) (f : ι → ℝ) {c : ℝ} :
    c ≤ S.fold min b f ↔ c ≤ b ∧ ∀ x ∈ S, c ≤ f x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.fold_insert ha, le_min_iff, ih, Finset.forall_mem_insert]; tauto

private lemma lt_fold_min {ι : Type*} (S : Finset ι) (b : ℝ) (f : ι → ℝ) {c : ℝ}
    (hb : c < b) (hf : ∀ x ∈ S, c < f x) : c < S.fold min b f := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hb
  | insert a s ha ih =>
      rw [Finset.fold_insert ha]
      exact lt_min (hf a (Finset.mem_insert_self a s))
        (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

private lemma exists_eq_of_fold_min_lt {ι : Type*} (S : Finset ι) (b : ℝ) (f : ι → ℝ)
    (hlt : S.fold min b f < b) : ∃ x ∈ S, S.fold min b f = f x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.fold_empty] at hlt; exact False.elim (lt_irrefl b hlt)
  | insert a s ha ih =>
      rw [Finset.fold_insert ha] at hlt ⊢
      rcases le_or_gt (f a) (s.fold min b f) with hle | hgt
      · exact ⟨a, Finset.mem_insert_self a s, min_eq_left hle⟩
      · obtain ⟨x, hxs, hfx⟩ := ih ((min_eq_right hgt.le).symm ▸ hlt)
        exact ⟨x, Finset.mem_insert_of_mem hxs, (min_eq_right hgt.le).trans hfx⟩

/-- Closed-form maximum step size `α_k^{max} ∈ (0, 1]` satisfying `(19)`. -/
def fracToBoundaryBound (ηs : ℝ) (ds : EuclideanSpace ℝ (Fin q)) : ℝ :=
  Finset.univ.fold min 1 fun i ↦ if ds i < 0 then -ηs / ds i else 1

theorem fracToBoundaryBound_def (ηs : ℝ) (ds : EuclideanSpace ℝ (Fin q)) :
    fracToBoundaryBound ηs ds = Finset.univ.fold min 1 fun i ↦ if ds i < 0 then -ηs / ds i else 1 :=
  by rfl

theorem fracToBoundaryBound_pos {ηs : ℝ} (hη : 0 < ηs) (ds : EuclideanSpace ℝ (Fin q)) :
    0 < fracToBoundaryBound ηs ds := by
  rw [fracToBoundaryBound_def]; refine lt_fold_min Finset.univ 1 _ zero_lt_one fun i _ ↦ ?_
  split_ifs with hi
  · rw [show -ηs / ds i = ηs / (-ds i) by ring]; exact div_pos hη (neg_pos.mpr hi)
  · exact zero_lt_one

theorem fracToBoundaryBound_le_one (ηs : ℝ) (ds : EuclideanSpace ℝ (Fin q)) :
    fracToBoundaryBound ηs ds ≤ 1 := ((le_fold_min_iff Finset.univ 1 _).mp le_rfl).1

theorem fracToBoundaryBound_le_entry (ηs : ℝ) (ds : EuclideanSpace ℝ (Fin q)) (i : Fin q) :
    fracToBoundaryBound ηs ds ≤ if ds i < 0 then -ηs / ds i else 1 :=
  ((le_fold_min_iff Finset.univ 1 _).mp le_rfl).2 i (Finset.mem_univ i)

/-- Fraction-to-the-boundary maximality predicate `(19)`. -/
@[expose] def IsFracToBoundary (ηs : ℝ) (s ds : EuclideanSpace ℝ (Fin q)) (αMax : ℝ) : Prop :=
  IsGreatest
    {α : ℝ | α ∈ Set.Ioc 0 1 ∧ ∀ i, (1 - ηs) * s i ≤ s i + α * (diagMat s).toEuclideanLin ds i}
    αMax

theorem isFracToBoundary_def (ηs : ℝ) (s ds : EuclideanSpace ℝ (Fin q)) (αMax : ℝ) :
    IsFracToBoundary ηs s ds αMax ↔ IsGreatest {α : ℝ | α ∈ Set.Ioc 0 1 ∧
      ∀ i, (1 - ηs) * s i ≤ s i + α * (diagMat s).toEuclideanLin ds i} αMax := by rfl

theorem neg_etaS_le_mul_of_le_fracToBoundaryBound {ηs α : ℝ} (hη : 0 ≤ ηs) (hα_nn : 0 ≤ α)
    {ds : EuclideanSpace ℝ (Fin q)} (hα_le : α ≤ fracToBoundaryBound ηs ds) (i : Fin q) :
    -ηs ≤ α * ds i := by
  by_cases hi : ds i < 0
  · have hle := hα_le.trans (fracToBoundaryBound_le_entry ηs ds i)
    dsimp only at hle; split_ifs at hle with h
    · have hmul := mul_le_mul_of_nonpos_right hle hi.le; rwa [div_mul_cancel₀ _ hi.ne] at hmul
    · exact False.elim (h hi)
  · exact (neg_nonpos.mpr hη).trans (mul_nonneg hα_nn (not_lt.mp hi))

theorem isFracToBoundary_fracToBoundaryBound {ηs : ℝ} (hη : 0 < ηs)
    {s : EuclideanSpace ℝ (Fin q)} (hs : ∀ i, 0 < s i) (ds : EuclideanSpace ℝ (Fin q)) :
    IsFracToBoundary ηs s ds (fracToBoundaryBound ηs ds) := by
  rw [isFracToBoundary_def]
  refine ⟨⟨⟨fracToBoundaryBound_pos hη ds, fracToBoundaryBound_le_one ηs ds⟩, fun i ↦ ?_⟩,
    fun α hα ↦ ?_⟩
  · rw [diagMat_toEuclideanLin_apply]
    linarith [mul_le_mul_of_nonneg_right (neg_etaS_le_mul_of_le_fracToBoundaryBound hη.le
      (fracToBoundaryBound_pos hη ds).le le_rfl i) (hs i).le]
  · rw [fracToBoundaryBound_def, le_fold_min_iff]; refine ⟨hα.1.2, fun i _ ↦ ?_⟩
    split_ifs with hi
    · have hc := hα.2 i; rw [diagMat_toEuclideanLin_apply] at hc
      exact (le_div_iff_of_neg hi).mpr (le_of_mul_le_mul_right (by linarith) (hs i))
    · exact hα.1.2

theorem isFracToBoundary_iff {ηs : ℝ} (hη : 0 < ηs) {s : EuclideanSpace ℝ (Fin q)}
    (hs : ∀ i, 0 < s i) (ds : EuclideanSpace ℝ (Fin q)) (αMax : ℝ) :
    IsFracToBoundary ηs s ds αMax ↔ αMax = fracToBoundaryBound ηs ds :=
  ⟨fun h ↦ h.unique (isFracToBoundary_fracToBoundaryBound hη hs ds),
    fun h ↦ h ▸ isFracToBoundary_fracToBoundaryBound hη hs ds⟩

theorem inv_fracToBoundaryBound_le_of_lt_one {ηs : ℝ} (hη : 0 < ηs)
    {ds : EuclideanSpace ℝ (Fin q)} (hlt : fracToBoundaryBound ηs ds < 1) :
    (fracToBoundaryBound ηs ds)⁻¹ ≤ ‖ds‖ / ηs := by
  rw [fracToBoundaryBound_def] at hlt
  obtain ⟨i, _, hi⟩ := exists_eq_of_fold_min_lt Finset.univ 1 _ hlt
  rw [← fracToBoundaryBound_def] at hi; split_ifs at hi with hds_neg
  · rw [hi, inv_div, show ds i / (-ηs) = (-ds i) / ηs by ring]
    have h1 : |ds i| ≤ ‖ds‖ := by simpa using PiLp.norm_apply_le ds i
    rw [abs_of_neg hds_neg] at h1; exact div_le_div_of_nonneg_right h1 hη.le
  · rw [fracToBoundaryBound_def] at hi; exact False.elim (lt_irrefl 1 (hi ▸ hlt))

theorem inv_fracToBoundaryBound_le {ηs : ℝ} (hη : 0 < ηs) (ds : EuclideanSpace ℝ (Fin q)) :
    (fracToBoundaryBound ηs ds)⁻¹ ≤ max 1 (‖ds‖ / ηs) := by
  rcases eq_or_lt_of_le (fracToBoundaryBound_le_one ηs ds) with heq | hlt
  · rw [heq, inv_one]; exact le_max_left _ _
  · exact (inv_fracToBoundaryBound_le_of_lt_one hη hlt).trans (le_max_right _ _)

/-- Relaxed Armijo sufficient-decrease condition `(20)`. -/
@[expose] def SatisfiesArmijo (O : NoisyOracle n q) (μ epsF epsC ηφ ζ τ α : ℝ)
    (z d : EuclideanSpace ℝ (Fin n ⊕ Fin q)) : Prop :=
  let dHat := unscaleDir (primalS z) d
  O.merit μ τ (z + α • dHat) ≤
    O.merit μ τ z -
      ηφ * α * modelRed (O.barrierGrad μ z) (O.barrierCon z) (O.barrierJac z) d τ +
      (2 + ζ) * (τ * epsF + epsC)

theorem satisfiesArmijo_def (O : NoisyOracle n q) (μ epsF epsC ηφ ζ τ α : ℝ)
    (z d : EuclideanSpace ℝ (Fin n ⊕ Fin q)) :
    SatisfiesArmijo O μ epsF epsC ηφ ζ τ α z d ↔
      O.merit μ τ (z + α • unscaleDir (primalS z) d) ≤
        O.merit μ τ z -
          ηφ * α * modelRed (O.barrierGrad μ z) (O.barrierCon z) (O.barrierJac z) d τ +
          (2 + ζ) * (τ * epsF + epsC) := by rfl

theorem exists_armijo_pow_two {P : NlpProblem n q} {O : NoisyOracle n q} {ε : NoiseBounds}
    {X : Set (EuclideanSpace ℝ (Fin n))} {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    (hErr : AssumptionErr0 P O ε X xSeq) (μ ηφ : ℝ) {ζ τ αMax : ℝ}
    (hζ : 0 < ζ) (hτ : 0 ≤ τ) (hα : 0 < αMax)
    {z d : EuclideanSpace ℝ (Fin n ⊕ Fin q)} (hx : primalX z ∈ X)
    (hs : ∀ i, 0 < primalS z i) :
    ∃ j : ℕ, 0 < (1 / 2 : ℝ) ^ j * αMax ∧
      SatisfiesArmijo O μ ε.epsF ε.epsC ηφ ζ τ ((1 / 2 : ℝ) ^ j * αMax) z d ∧
        primalX (z + ((1 / 2 : ℝ) ^ j * αMax) • unscaleDir (primalS z) d) ∈ X := by
  let dHat := unscaleDir (primalS z) d; let eps := τ * ε.epsF + ε.epsC
  have heps_pos : 0 < eps := by have := hErr.pos_noise.1; have := hErr.pos_noise.2.2.1; nlinarith
  have hpow : Tendsto (fun j : ℕ ↦ (1 / 2 : ℝ) ^ j * αMax) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).mul_const αMax
  have hx_tend : Tendsto (fun α : ℝ ↦ primalX (z + α • dHat)) (𝓝 0) (𝓝 (primalX z)) := by
    rw [show (fun α : ℝ ↦ primalX (z + α • dHat)) = fun α ↦ primalX z + α • primalX dHat by
      ext α i; simp [primalX_add, primalX_smul]]
    simpa using tendsto_const_nhds.add
      ((continuousAt_id (x := (0 : ℝ))).smul (tendsto_const_nhds (x := primalX dHat)))
  have hs_tend : Tendsto (fun α : ℝ ↦ primalS (z + α • dHat)) (𝓝 0) (𝓝 (primalS z)) := by
    rw [show (fun α : ℝ ↦ primalS (z + α • dHat)) = fun α ↦ primalS z + α • primalS dHat by
      ext α i; simp [primalS_add, primalS_smul]]
    simpa using tendsto_const_nhds.add
      ((continuousAt_id (x := (0 : ℝ))).smul (tendsto_const_nhds (x := primalS dHat)))
  have htend_merit : Tendsto (fun α : ℝ ↦ P.trueMerit μ τ (z + α • dHat)) (𝓝 0)
      (𝓝 (P.trueMerit μ τ z)) := by
    have htend_f := (hErr.contDiff_fBar0.continuousOn.continuousAt
      (hErr.isOpen_X.mem_nhds hx)).tendsto.comp hx_tend
    have htend_c := (hErr.contDiff_cBarI.continuousOn.continuousAt
      (hErr.isOpen_X.mem_nhds hx)).tendsto.comp hx_tend
    have hsum : Tendsto (fun α : ℝ ↦ ∑ i : Fin q, Real.log (primalS (z + α • dHat) i)) (𝓝 0)
        (𝓝 (∑ i : Fin q, Real.log (primalS z i))) :=
      tendsto_finsetSum Finset.univ fun i _ ↦ (Real.continuousAt_log (hs i).ne').tendsto.comp
        ((PiLp.continuous_apply 2 (fun _ : Fin q ↦ ℝ) i).continuousAt.tendsto.comp hs_tend)
    simpa [NlpProblem.trueMerit_def, NlpProblem.trueBarrierObj_def, NlpProblem.trueBarrierCon_def]
      using (tendsto_const_nhds.mul (htend_f.sub (tendsto_const_nhds.mul hsum))).add
        (htend_c.add hs_tend).norm
  let m := modelRed (O.barrierGrad μ z) (O.barrierCon z) (O.barrierJac z) d τ
  have htend_lhs : Tendsto (fun α : ℝ ↦ P.trueMerit μ τ (z + α • dHat) - P.trueMerit μ τ z +
      ηφ * α * m) (𝓝 0) (𝓝 0) := by
    conv_rhs => rw [show (0 : ℝ) = P.trueMerit μ τ z - P.trueMerit μ τ z + ηφ * 0 * m by ring]
    exact (htend_merit.sub tendsto_const_nhds).add
      ((tendsto_const_nhds.mul tendsto_id).mul tendsto_const_nhds)
  have hev : ∀ᶠ j : ℕ in atTop, primalX (z + ((1 / 2 : ℝ) ^ j * αMax) • dHat) ∈ X ∧
      P.trueMerit μ τ (z + ((1 / 2 : ℝ) ^ j * αMax) • dHat) - P.trueMerit μ τ z +
        ηφ * ((1 / 2 : ℝ) ^ j * αMax) * m ≤ ζ * eps :=
    (hpow.eventually (hx_tend.eventually (hErr.isOpen_X.mem_nhds hx))).and
      (hpow.eventually (htend_lhs.eventually (Iic_mem_nhds (mul_pos hζ heps_pos))))
  obtain ⟨j, hj_mem, hj_ineq⟩ := hev.exists
  refine ⟨j, mul_pos (pow_pos (by norm_num) j) hα, ?_, hj_mem⟩
  let α := (1 / 2 : ℝ) ^ j * αMax
  have he1 := (abs_le.mp (abs_trueMerit_sub_merit_le hErr μ hτ hj_mem)).1
  have he0 := (abs_le.mp (abs_trueMerit_sub_merit_le hErr μ hτ hx)).2
  rw [satisfiesArmijo_def]
  change O.merit μ τ (z + α • dHat) ≤ O.merit μ τ z - ηφ * α * m + (2 + ζ) * eps; linarith

/-- Componentwise slack reset `s_{k+1} = max(sTrial, -c_I(x_{k+1}))` (`(21)`). -/
def slackReset (O : NoisyOracle n q) (xNext : EuclideanSpace ℝ (Fin n))
    (sTrial : EuclideanSpace ℝ (Fin q)) : EuclideanSpace ℝ (Fin q) :=
  WithLp.toLp 2 fun i ↦ max (sTrial i) (-O.cI xNext i)

theorem slackReset_def (O : NoisyOracle n q) (xNext : EuclideanSpace ℝ (Fin n))
    (sTrial : EuclideanSpace ℝ (Fin q)) :
    slackReset O xNext sTrial = WithLp.toLp 2 fun i ↦ max (sTrial i) (-O.cI xNext i) := by rfl

@[simp, grind =]
theorem slackReset_apply (O : NoisyOracle n q) (xNext : EuclideanSpace ℝ (Fin n))
    (sTrial : EuclideanSpace ℝ (Fin q)) (i : Fin q) :
    slackReset O xNext sTrial i = max (sTrial i) (-O.cI xNext i) := by rfl

theorem le_slackReset (O : NoisyOracle n q) (xNext : EuclideanSpace ℝ (Fin n))
    (sTrial : EuclideanSpace ℝ (Fin q)) (i : Fin q) :
    sTrial i ≤ slackReset O xNext sTrial i := by
  rw [slackReset_apply O xNext sTrial i]; exact le_max_left _ _

theorem pos_slackReset (O : NoisyOracle n q) (xNext : EuclideanSpace ℝ (Fin n))
    {sTrial : EuclideanSpace ℝ (Fin q)} (hs : ∀ i, 0 < sTrial i) (i : Fin q) :
    0 < slackReset O xNext sTrial i := (hs i).trans_le (le_slackReset O xNext sTrial i)

theorem barrierCon_slackReset_nonneg (O : NoisyOracle n q) (xNext : EuclideanSpace ℝ (Fin n))
    (sTrial : EuclideanSpace ℝ (Fin q)) (i : Fin q) :
    0 ≤ O.barrierCon (mkPrimal xNext (slackReset O xNext sTrial)) i := by
  rw [NoisyOracle.barrierCon_def, primalX_mkPrimal, primalS_mkPrimal]
  change 0 ≤ O.cI xNext i + max (sTrial i) (-O.cI xNext i)
  linarith [le_max_right (sTrial i) (-O.cI xNext i)]

theorem merit_slackReset_le (O : NoisyOracle n q) {μ τ : ℝ} (hμ : 0 ≤ μ) (hτ : 0 ≤ τ)
    (xNext : EuclideanSpace ℝ (Fin n)) {sTrial : EuclideanSpace ℝ (Fin q)}
    (hs : ∀ i, 0 < sTrial i) :
    O.merit μ τ (mkPrimal xNext (slackReset O xNext sTrial)) ≤
      O.merit μ τ (mkPrimal xNext sTrial) := by
  let sNext := slackReset O xNext sTrial; rw [NoisyOracle.merit_def, NoisyOracle.merit_def]
  have hobj : O.barrierObj μ (mkPrimal xNext sNext) ≤ O.barrierObj μ (mkPrimal xNext sTrial) := by
    simp only [NoisyOracle.barrierObj_def, primalX_mkPrimal, primalS_mkPrimal]
    nlinarith [Finset.sum_le_sum (s := Finset.univ) fun (i : Fin q) _ ↦
      Real.log_le_log (hs i) (le_slackReset O xNext sTrial i)]
  have hcon_sq :
      ‖O.barrierCon (mkPrimal xNext sNext)‖ ^ 2 ≤ ‖O.barrierCon (mkPrimal xNext sTrial)‖ ^ 2 := by
    simp only [NoisyOracle.barrierCon_def, primalX_mkPrimal, primalS_mkPrimal,
      EuclideanSpace.norm_sq_eq, PiLp.add_apply, Real.norm_eq_abs, sq_abs]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    change (O.cI xNext i + sNext i) ^ 2 ≤ (O.cI xNext i + sTrial i) ^ 2
    rcases le_or_gt (-O.cI xNext i) (sTrial i) with hle | hlt
    exacts [by rw [show sNext i = sTrial i from max_eq_left hle],
      by rw [show sNext i = -O.cI xNext i from max_eq_right hlt.le, add_neg_cancel,
        zero_pow two_ne_zero]; exact sq_nonneg _]
  nlinarith [(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hcon_sq]

end LineSearchAndSlackReset

end

end Papers.arxiv_2502_11302
