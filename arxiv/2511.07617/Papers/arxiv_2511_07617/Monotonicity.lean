module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Szilárd Szalay, "The three kinds of
   three-qubit entanglement", arXiv:2511.07617 (v3), https://arxiv.org/abs/2511.07617v3, DOI:
   https://doi.org/10.22331/q-2026-10-22-2242. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_07617.Defs

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Papers.arxiv_2511_07617.KrausReduction
import Papers.arxiv_2511_07617.ReducedInvariants
import Papers.arxiv_2511_07617.SingleQubitSVD
import Papers.arxiv_2511_07617.TensorActions
import Papers.arxiv_2511_07617.TensorInvariants

/-!
# Entanglement Monotonicity and Higher-Degree Counterexamples

Proves pure-state LOCC entanglement monotonicity for $\omega$ (Result (i) and product-Kraus form),
$c_{a|bc}^2$, $c_{a|bc}$, and $\tau$, and refutes monotonicity of $\tau^2$, $c_{a|bc}^4$, and
$\omega^2$ using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
Corresponds to `3qbW.tex` (`arXiv:2511.07617v3`, Sec. 3 & App. A.1).
Formalization notes: None.
-/

public section

noncomputable section

open scoped ComplexOrder Matrix

namespace Papers.arxiv_2511_07617

/-! ### 1. Basis Equivalence and Permutation Reduction to Qubit 0 -/

private def fin3ProdEquiv : (Fin 2 × Fin 2 × Fin 2) ≃ (Fin 3 → Fin 2) where
  toFun p := idx₃ p.1 p.2.1 p.2.2
  invFun τ := (τ 0, τ 1, τ 2)
  left_inv _ := rfl
  right_inv τ := funext fun a ↦ by fin_cases a <;> rfl

private lemma norm_sq_threeQubitVec (ψ : ThreeQubitVec) :
    ‖ψ‖ ^ 2 = ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, ‖ψ.ofLp (idx₃ i j k)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp fin3ProdEquiv (fun σ ↦ ‖ψ.ofLp σ‖ ^ 2)]
  have hfun (p : Fin 2 × Fin 2 × Fin 2) : fin3ProdEquiv p = idx₃ p.1 p.2.1 p.2.2 := rfl
  simp only [Fintype.sum_prod_type, hfun]

private lemma permAction_smul (π : Equiv.Perm (Fin 3)) (c : ℂ) (ψ : ThreeQubitVec) :
    permAction π (c • ψ) = c • permAction π ψ :=
  PiLp.ext fun σ ↦ by simp [permAction_apply]

private lemma permAction_localAction (π : Equiv.Perm (Fin 3))
    (A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (ψ : ThreeQubitVec) :
    permAction π (localAction A ψ) = localAction (fun a ↦ A (π⁻¹ a)) (permAction π ψ) := by
  refine PiLp.ext fun σ ↦ ?_
  rw [permAction_apply, localAction_apply, localAction_apply]
  let e : (Fin 3 → Fin 2) ≃ (Fin 3 → Fin 2) :=
    ⟨(· ∘ ⇑π), (· ∘ ⇑π⁻¹), fun _ ↦ funext fun _ ↦ by simp, fun _ ↦ funext fun _ ↦ by simp⟩
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun τ _ ↦ congrArg₂ (· * ·) ?_ (by rw [permAction_apply]; rfl)
  rw [← Equiv.prod_comp π (fun c ↦ A (π⁻¹ c) (σ c) (τ c))]
  exact Finset.prod_congr rfl fun a _ ↦ by simp [e]

private lemma permAction_singleLocalOp_swap (a : Fin 3) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (ψ : ThreeQubitVec) :
    permAction (Equiv.swap (0 : Fin 3) a) (localAction (singleLocalOp a M) ψ) =
      localAction (singleLocalOp 0 M) (permAction (Equiv.swap (0 : Fin 3) a) ψ) := by
  rw [permAction_localAction]; congr 1; funext b; simp only [Equiv.swap_inv]
  by_cases hb : b = 0
  · subst hb; simp
  · have hne : Equiv.swap (0 : Fin 3) a b ≠ a := fun h ↦
      hb ((Equiv.swap (0 : Fin 3) a).injective (h.trans (Equiv.swap_apply_left 0 a).symm))
    simp [singleLocalOp_ne hb, singleLocalOp_ne hne]

private lemma singlePartyProb_swap_zero (a : Fin 3) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (ψ : ThreeQubitVec) :
    singlePartyProb a M ψ = singlePartyProb 0 M (permAction (Equiv.swap (0 : Fin 3) a) ψ) := by
  rw [singlePartyProb_def, singlePartyProb_def,
    ← norm_permAction (Equiv.swap (0 : Fin 3) a) (localAction (singleLocalOp a M) ψ),
    permAction_singleLocalOp_swap]

private lemma permAction_singlePartyOutcome_swap (a : Fin 3) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (ψ : ThreeQubitVec) :
    permAction (Equiv.swap (0 : Fin 3) a) (singlePartyOutcome a M ψ) =
      singlePartyOutcome 0 M (permAction (Equiv.swap (0 : Fin 3) a) ψ) := by
  rw [singlePartyOutcome_def, singlePartyOutcome_def]; dsimp only
  rw [permAction_smul,
    ← norm_permAction (Equiv.swap (0 : Fin 3) a) (localAction (singleLocalOp a M) ψ),
    permAction_singleLocalOp_swap]

private lemma isTwoOutcomeSinglePartyMonotone_zero_of_perm {f : ThreeQubitVec → ℝ}
    (hf_perm : ∀ π ψ, f (permAction π ψ) = f ψ)
    (h0 : ∀ ψ, QuantumInformation.IsNormalizedState ψ →
      ∀ M : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ, IsSinglePartyKraus M →
      (∑ μ : Fin 2, if singlePartyProb 0 (M μ) ψ = 0 then 0
        else singlePartyProb 0 (M μ) ψ * f (singlePartyOutcome 0 (M μ) ψ)) ≤ f ψ) :
    IsTwoOutcomeSinglePartyMonotone f := by
  rw [isTwoOutcomeSinglePartyMonotone_iff]; intro ψ hψ q M hM
  let π := Equiv.swap (0 : Fin 3) q
  have hterm (μ : Fin 2) : (if singlePartyProb q (M μ) ψ = 0 then 0
      else singlePartyProb q (M μ) ψ * f (singlePartyOutcome q (M μ) ψ)) =
      (if singlePartyProb 0 (M μ) (permAction π ψ) = 0 then 0
      else singlePartyProb 0 (M μ) (permAction π ψ) *
        f (singlePartyOutcome 0 (M μ) (permAction π ψ))) := by
    rw [singlePartyProb_swap_zero, ← hf_perm π (singlePartyOutcome q (M μ) ψ),
      permAction_singlePartyOutcome_swap]
  simp_rw [hterm, ← hf_perm π ψ]
  exact h0 _ (by rwa [QuantumInformation.isNormalizedState_iff, norm_permAction,
    ← QuantumInformation.isNormalizedState_iff]) M hM

/-! ### 2. Simultaneous SVD Action Weights -/

private lemma localAction_singleLocalOp_unitary_norm (a : Fin 3)
    (U : Matrix.unitaryGroup (Fin 2) ℂ) (χ : ThreeQubitVec) :
    ‖localAction (singleLocalOp a (U : Matrix (Fin 2) (Fin 2) ℂ)) χ‖ = ‖χ‖ := by
  let W : Fin 3 → Matrix.unitaryGroup (Fin 2) ℂ := fun b ↦ if b = a then U else 1
  have hW : (fun b ↦ (W b : Matrix (Fin 2) (Fin 2) ℂ)) =
      singleLocalOp a (U : Matrix (Fin 2) (Fin 2) ℂ) :=
    funext fun b ↦ by by_cases h : b = a <;> simp [W, h]
  simpa [hW] using localAction_unitary_norm W χ

private def svdWeights (V : Matrix.unitaryGroup (Fin 2) ℂ) (χ : ThreeQubitVec)
    (i : Fin 2) : ℝ :=
  let ξ := localAction (singleLocalOp 0 (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) χ
  ∑ j : Fin 2, ∑ k : Fin 2, ‖ξ.ofLp (idx₃ i j k)‖ ^ 2

private lemma svdWeights_nonneg (V : Matrix.unitaryGroup (Fin 2) ℂ) (χ : ThreeQubitVec)
    (i : Fin 2) : 0 ≤ svdWeights V χ i :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma svdWeights_sum (V : Matrix.unitaryGroup (Fin 2) ℂ) (χ : ThreeQubitVec) :
    svdWeights V χ 0 + svdWeights V χ 1 = ‖χ‖ ^ 2 := by
  have h := localAction_singleLocalOp_unitary_norm 0 (star V) χ
  change ‖localAction (singleLocalOp 0 (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) χ‖ = ‖χ‖ at h
  rw [← h, norm_sq_threeQubitVec, Fin.sum_univ_two]; rfl

private lemma svd_action_norm_sq {U V : Matrix.unitaryGroup (Fin 2) ℂ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M = (U : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.diagonal
      ![((Real.sqrt a : ℂ)), ((Real.sqrt b : ℂ))] * (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ)
    (χ : ThreeQubitVec) :
    ‖localAction (singleLocalOp 0 M) χ‖ ^ 2 = svdWeights V χ 0 * a + svdWeights V χ 1 * b := by
  let ξ := localAction (singleLocalOp 0 (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) χ
  let D := Matrix.diagonal ![((Real.sqrt a : ℂ)), ((Real.sqrt b : ℂ))]
  have hsingle (A B : Matrix (Fin 2) (Fin 2) ℂ) :
      (fun c ↦ singleLocalOp (0 : Fin 3) A c * singleLocalOp 0 B c) = singleLocalOp 0 (A * B) :=
    funext fun c ↦ by by_cases hc : c = 0 <;> simp [hc]
  have hact : localAction (singleLocalOp 0 M) χ = localAction (singleLocalOp 0
      (U : Matrix (Fin 2) (Fin 2) ℂ)) (localAction (singleLocalOp 0 D) ξ) := by
    rw [hM, ← hsingle, ← hsingle, localAction_mul, localAction_mul]
  have hD0 (j k : Fin 2) : (localAction (singleLocalOp 0 D) ξ).ofLp (idx₃ 0 j k) =
      (Real.sqrt a : ℂ) * ξ.ofLp (idx₃ 0 j k) := by
    rw [localAction_singleLocalOp_zero, Fin.sum_univ_two]; simp [D]
  have hD1 (j k : Fin 2) : (localAction (singleLocalOp 0 D) ξ).ofLp (idx₃ 1 j k) =
      (Real.sqrt b : ℂ) * ξ.ofLp (idx₃ 1 j k) := by
    rw [localAction_singleLocalOp_zero, Fin.sum_univ_two]; simp [D]
  rw [hact, localAction_singleLocalOp_unitary_norm 0 U, norm_sq_threeQubitVec, Fin.sum_univ_two]
  simp_rw [hD0, hD1, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt ha, Real.sq_sqrt hb, ← Finset.mul_sum]
  simp only [svdWeights, ξ]; ring

private lemma norm_det_svd {U V : Matrix.unitaryGroup (Fin 2) ℂ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M = (U : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.diagonal
      ![((Real.sqrt a : ℂ)), ((Real.sqrt b : ℂ))] * (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) :
    ‖M.det‖ = Real.sqrt (a * b) ∧ ‖M.det‖ ^ 2 = a * b := by
  have hn : ‖M.det‖ = Real.sqrt (a * b) := by
    rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_two,
      Matrix.det_conjTranspose, norm_mul, norm_mul, norm_det_of_mem_unitaryGroup, norm_star,
      norm_det_of_mem_unitaryGroup, one_mul, mul_one]
    simp [Real.norm_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_mul ha]
  exact ⟨hn, by rw [hn, Real.sq_sqrt (mul_nonneg ha hb)]⟩

/-! ### 3. Result (i): Entanglement Monotonicity of `wMeasure` -/

private lemma sqrt_convex_denom_le {x₀ x₁ a b y : ℝ} (hx₀ : 0 ≤ x₀) (hx₁ : 0 ≤ x₁)
    (hx : x₀ + x₁ = 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (if x₀ * a + x₁ * b = 0 then 0 else Real.sqrt (a * b * y / (x₀ * a + x₁ * b))) ≤
      (x₀ * Real.sqrt b + x₁ * Real.sqrt a) * Real.sqrt y := by
  split_ifs with hp
  · positivity
  · have hp_pos : 0 < x₀ * a + x₁ * b :=
      lt_of_le_of_ne (add_nonneg (mul_nonneg hx₀ ha) (mul_nonneg hx₁ hb)) (Ne.symm hp)
    rw [mul_div_right_comm, Real.sqrt_mul (div_nonneg (mul_nonneg ha hb) hp_pos.le)]
    refine mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
      (Real.sqrt_nonneg y)
    rw [div_le_iff₀ hp_pos]; set u := Real.sqrt a; set v := Real.sqrt b
    have halg : (x₀ * v + x₁ * u) ^ 2 * (x₀ * a + x₁ * b) - a * b =
        x₀ * x₁ * (u - v) ^ 2 * (x₁ * u ^ 2 + 2 * u * v + x₀ * v ^ 2) := by
      rw [← Real.sq_sqrt ha, ← Real.sq_sqrt hb, show x₁ = 1 - x₀ by linarith]; ring
    have hnn : 0 ≤ x₀ * x₁ * (u - v) ^ 2 * (x₁ * u ^ 2 + 2 * u * v + x₀ * v ^ 2) := by positivity
    linarith

private lemma cauchy_schwarz_two {a₀ a₁ y₀ y₁ : ℝ} (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁)
    (hy₀ : 0 ≤ y₀) (hy₁ : 0 ≤ y₁) :
    Real.sqrt a₀ * Real.sqrt y₀ + Real.sqrt a₁ * Real.sqrt y₁ ≤
      Real.sqrt (a₀ + a₁) * Real.sqrt (y₀ + y₁) := by
  rw [← Real.sqrt_mul (add_nonneg ha₀ ha₁)]; refine Real.le_sqrt_of_sq_le ?_
  nlinarith [Real.sq_sqrt ha₀, Real.sq_sqrt ha₁, Real.sq_sqrt hy₀, Real.sq_sqrt hy₁,
    sq_nonneg (Real.sqrt a₀ * Real.sqrt y₁ - Real.sqrt a₁ * Real.sqrt y₀)]

/-- Result (i): the $W$-entanglement measure $\omega$ is a pure-state LOCC entanglement monotone.
-/
theorem wMeasure_isEntanglementMonotone : IsEntanglementMonotone wMeasure := by
  refine isEntanglementMonotone_of_twoOutcome
    (isTwoOutcomeSinglePartyMonotone_zero_of_perm wMeasure_permAction fun ψ hψ M hM ↦ ?_)
  have hnormψ : ‖ψ‖ = 1 := (QuantumInformation.isNormalizedState_iff ψ).mp hψ
  by_cases hw : wMeasure ψ = 0
  · have hT0 : cubicTensor ψ = 0 := by rw [wMeasure_def] at hw; simpa using hw
    have hterm (μ : Fin 2) : (if singlePartyProb 0 (M μ) ψ = 0 then 0
        else singlePartyProb 0 (M μ) ψ * wMeasure (singlePartyOutcome 0 (M μ) ψ)) = 0 := by
      split_ifs with hp
      · rfl
      · have hTloc : cubicTensor (localAction (singleLocalOp 0 (M μ)) ψ) = 0 := by
          rw [cubicTensor_localAction, hT0, localAction_def, WithLp.ofLp_zero]; simp
        rw [singlePartyOutcome_def, wMeasure_smul, wMeasure_def, hTloc]; simp
    rw [Finset.sum_eq_zero fun μ _ ↦ hterm μ, hw]
  · have hw_pos : 0 < wMeasure ψ := lt_of_le_of_ne (wMeasure_nonneg ψ) (Ne.symm hw)
    obtain ⟨U, V, a, b, hab_nn, ha_sum, hb_sum, hM_svd⟩ :=
      exists_simultaneous_svd_two_outcome hM
    let x := svdWeights V ψ; let z := svdWeights V (cubicTensor ψ); let Tsq := ‖cubicTensor ψ‖ ^ 2
    have hTsq_pos : 0 < Tsq := sq_pos_of_pos (by rw [wMeasure_def] at hw_pos; linarith)
    have hx_sum : x 0 + x 1 = 1 := by simpa [x, hnormψ] using svdWeights_sum V ψ
    let y : Fin 2 → ℝ := fun i ↦ z i / Tsq
    have hy (i : Fin 2) : 0 ≤ y i := div_nonneg (svdWeights_nonneg V (cubicTensor ψ) i) hTsq_pos.le
    have hy_sum : y 0 + y 1 = 1 := by
      simp only [y, ← add_div]; rw [svdWeights_sum, div_self hTsq_pos.ne']
    have hp_eq (μ : Fin 2) : singlePartyProb 0 (M μ) ψ = x 0 * a μ + x 1 * b μ := by
      rw [singlePartyProb_def]; exact svd_action_norm_sq (hab_nn μ).1 (hab_nn μ).2 (hM_svd μ) ψ
    have hT_eq (μ : Fin 2) : ‖localAction (singleLocalOp 0 (M μ)) (cubicTensor ψ)‖ ^ 2 =
        (y 0 * a μ + y 1 * b μ) * Tsq := by
      rw [svd_action_norm_sq (hab_nn μ).1 (hab_nn μ).2 (hM_svd μ) (cubicTensor ψ)]
      change z 0 * a μ + z 1 * b μ = (z 0 / Tsq * a μ + z 1 / Tsq * b μ) * Tsq
      field_simp [hTsq_pos.ne']
    have hterm_eq (μ : Fin 2) : (if singlePartyProb 0 (M μ) ψ = 0 then 0
          else singlePartyProb 0 (M μ) ψ * wMeasure (singlePartyOutcome 0 (M μ) ψ)) =
        (if x 0 * a μ + x 1 * b μ = 0 then 0 else Real.sqrt
          (a μ * b μ * (y 0 * a μ + y 1 * b μ) / (x 0 * a μ + x 1 * b μ))) * wMeasure ψ := by
      rw [hp_eq μ]; split_ifs with hp
      · simp
      · set φ := localAction (singleLocalOp 0 (M μ)) ψ
        have hφ_sq : x 0 * a μ + x 1 * b μ = ‖φ‖ ^ 2 := by
          simpa [singlePartyProb_def] using (hp_eq μ).symm
        have hy_nn : 0 ≤ y 0 * a μ + y 1 * b μ :=
          add_nonneg (mul_nonneg (hy 0) (hab_nn μ).1) (mul_nonneg (hy 1) (hab_nn μ).2)
        have hTnorm : ‖localAction (singleLocalOp 0 (M μ)) (cubicTensor ψ)‖ =
            Real.sqrt (y 0 * a μ + y 1 * b μ) * ‖cubicTensor ψ‖ := by
          rw [← Real.sqrt_sq (norm_nonneg _), hT_eq μ, Real.sqrt_mul hy_nn,
            Real.sqrt_sq (norm_nonneg _)]
        have hw_out : wMeasure (singlePartyOutcome 0 (M μ) ψ) = (‖φ‖⁻¹) ^ 3 *
            Real.sqrt (a μ * b μ) * Real.sqrt (y 0 * a μ + y 1 * b μ) * wMeasure ψ := by
          rw [singlePartyOutcome_def, wMeasure_smul, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg (norm_nonneg φ), wMeasure_def, cubicTensor_localAction,
            singleLocalOp_self, singleLocalOp_ne (by decide : (1 : Fin 3) ≠ 0),
            singleLocalOp_ne (by decide : (2 : Fin 3) ≠ 0), Matrix.det_one, mul_one, mul_one,
            norm_smul, (norm_det_svd (hab_nn μ).1 (hab_nn μ).2 (hM_svd μ)).1, hTnorm,
            wMeasure_def]; ring
        have hφ0 : ‖φ‖ ≠ 0 := fun h0 ↦ hp (by rw [hφ_sq, h0]; norm_num)
        rw [hw_out, Real.sqrt_div (mul_nonneg (mul_nonneg (hab_nn μ).1 (hab_nn μ).2) hy_nn),
          Real.sqrt_mul (mul_nonneg (hab_nn μ).1 (hab_nn μ).2), hφ_sq,
          Real.sqrt_sq (norm_nonneg φ)]
        field_simp [hφ0]
    simp_rw [hterm_eq, ← Finset.sum_mul]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hw_pos.le) (by rw [one_mul])
    have hY : (y 0 * a 0 + y 1 * b 0) + (y 0 * a 1 + y 1 * b 1) = 1 := by
      rw [show (y 0 * a 0 + y 1 * b 0) + (y 0 * a 1 + y 1 * b 1) =
        y 0 * (a 0 + a 1) + y 1 * (b 0 + b 1) by ring, ha_sum, hb_sum, mul_one, mul_one, hy_sum]
    have hcs (c : Fin 2 → ℝ) (hc0 : 0 ≤ c 0) (hc1 : 0 ≤ c 1) (hc : c 0 + c 1 = 1) :
        Real.sqrt (c 0) * Real.sqrt (y 0 * a 0 + y 1 * b 0) +
          Real.sqrt (c 1) * Real.sqrt (y 0 * a 1 + y 1 * b 1) ≤ 1 := by
      simpa [hc, hY] using cauchy_schwarz_two hc0 hc1
        (add_nonneg (mul_nonneg (hy 0) (hab_nn 0).1) (mul_nonneg (hy 1) (hab_nn 0).2))
        (add_nonneg (mul_nonneg (hy 0) (hab_nn 1).1) (mul_nonneg (hy 1) (hab_nn 1).2))
    calc (∑ μ : Fin 2, if x 0 * a μ + x 1 * b μ = 0 then 0 else Real.sqrt
          (a μ * b μ * (y 0 * a μ + y 1 * b μ) / (x 0 * a μ + x 1 * b μ)))
        ≤ ∑ μ : Fin 2, (x 0 * Real.sqrt (b μ) + x 1 * Real.sqrt (a μ)) *
            Real.sqrt (y 0 * a μ + y 1 * b μ) := Finset.sum_le_sum fun μ _ ↦
          sqrt_convex_denom_le (svdWeights_nonneg V ψ 0) (svdWeights_nonneg V ψ 1)
            hx_sum (hab_nn μ).1 (hab_nn μ).2
      _ = x 0 * (Real.sqrt (b 0) * Real.sqrt (y 0 * a 0 + y 1 * b 0) + Real.sqrt (b 1) *
            Real.sqrt (y 0 * a 1 + y 1 * b 1)) + x 1 * (Real.sqrt (a 0) *
            Real.sqrt (y 0 * a 0 + y 1 * b 0) + Real.sqrt (a 1) *
            Real.sqrt (y 0 * a 1 + y 1 * b 1)) := by rw [Fin.sum_univ_two]; ring
      _ ≤ x 0 * 1 + x 1 * 1 := add_le_add
          (mul_le_mul_of_nonneg_left (hcs b (hab_nn 0).2 (hab_nn 1).2 hb_sum)
            (svdWeights_nonneg V ψ 0))
          (mul_le_mul_of_nonneg_left (hcs a (hab_nn 0).1 (hab_nn 1).1 ha_sum)
            (svdWeights_nonneg V ψ 1))
      _ = 1 := by rw [mul_one, mul_one, hx_sum]

/-- Product-Kraus form of Result (i) (Eq. (32) of the source). -/
theorem productKraus_wMeasure_expectedValue_le {ψ : ThreeQubitVec}
    (hψ : QuantumInformation.IsNormalizedState ψ) {m : ℕ}
    {M : Fin m → Fin 3 → Matrix (Fin 2) (Fin 2) ℂ} (hM : IsProductKrausFamily M) :
    (∑ μ : Fin m,
      let φ := localAction (M μ) ψ
      let p := ‖φ‖ ^ 2
      if p = 0 then 0 else p * wMeasure (((‖φ‖ : ℂ)⁻¹) • φ)) ≤ wMeasure ψ :=
  productKraus_expectedValue_le_of_isEntanglementMonotone
    wMeasure_isEntanglementMonotone wMeasure_nonneg hψ hM

/-! ### 4. Monotonicity of `concurrence a ^ 2`, `concurrence a`, and `threeTangle` -/

private lemma piIsometry_singleLocalOp_eq_subsystemLift (a : Fin 3)
    (B : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.piIsometry (singleLocalOp a B) =
      Matrix.subsystemLift (α := fun _ : Fin 3 ↦ Fin 2) a B := by
  ext σ τ; rw [Matrix.piIsometry_apply, Matrix.subsystemLift_apply]
  split_ifs with h
  · rw [Fintype.prod_eq_single a (fun b hb ↦ by simp [singleLocalOp_ne hb, h b hb]),
      singleLocalOp_self]
  · push Not at h; obtain ⟨b, hba, hne⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ b) (by simp [singleLocalOp_ne hba, hne])

private lemma reduced₁_localAction_single_eq (a : Fin 3) (B : Matrix (Fin 2) (Fin 2) ℂ)
    (ψ : ThreeQubitVec) :
    reduced₁ a (localAction (singleLocalOp a B) ψ) = B * reduced₁ a ψ * Bᴴ := by
  rw [reduced₁_def, densityOp_localAction, piIsometry_singleLocalOp_eq_subsystemLift,
    ← Matrix.subsystemLift_conjTranspose, Matrix.marginal_mul_subsystemLift,
    Matrix.marginal_subsystemLift_mul, ← reduced₁_def]

private lemma singlePartyOutcome_reduced₁_eq_smul (a b : Fin 3) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (ψ : ThreeQubitVec) :
    reduced₁ a (singlePartyOutcome b M ψ) =
      ((singlePartyProb b M ψ : ℝ)⁻¹ : ℂ) •
        reduced₁ a (localAction (singleLocalOp b M) ψ) := by
  rw [singlePartyOutcome_def]; dsimp only
  rw [reduced₁_def, reduced₁_def, ← Matrix.marginal_smul, singlePartyProb_def]
  congr 1; ext σ τ
  simp only [densityOp_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, star_mul,
    Matrix.smul_apply, star_inv₀, RCLike.star_def, Complex.conj_ofReal]
  rw [Complex.ofReal_pow, ← inv_pow]; ring

private lemma sum_div_convex_comb_le {x a b : Fin 2 → ℝ} (hx0 : 0 ≤ x 0) (hx1 : 0 ≤ x 1)
    (hx : x 0 + x 1 = 1) (ha0 : 0 ≤ a 0) (ha1 : 0 ≤ a 1) (hb0 : 0 ≤ b 0) (hb1 : 0 ≤ b 1)
    (ha_sum : a 0 + a 1 = 1) (hb_sum : b 0 + b 1 = 1) :
    (∑ μ : Fin 2, if x 0 * a μ + x 1 * b μ = 0 then 0
      else a μ * b μ / (x 0 * a μ + x 1 * b μ)) ≤ 1 := by
  have hpt (μ : Fin 2) (ha : 0 ≤ a μ) (hb : 0 ≤ b μ) : (if x 0 * a μ + x 1 * b μ = 0 then 0
      else a μ * b μ / (x 0 * a μ + x 1 * b μ)) ≤ x 0 * b μ + x 1 * a μ := by
    split_ifs with hp
    · positivity
    · have hp_pos : 0 < x 0 * a μ + x 1 * b μ :=
        lt_of_le_of_ne (add_nonneg (mul_nonneg hx0 ha) (mul_nonneg hx1 hb)) (Ne.symm hp)
      rw [div_le_iff₀ hp_pos]
      have halg : (x 0 * b μ + x 1 * a μ) * (x 0 * a μ + x 1 * b μ) - a μ * b μ =
          x 0 * x 1 * (a μ - b μ) ^ 2 := by rw [show x 1 = 1 - x 0 by linarith]; ring
      nlinarith [show 0 ≤ x 0 * x 1 * (a μ - b μ) ^ 2 by positivity]
  rw [Fin.sum_univ_two]
  calc _ ≤ (x 0 * b 0 + x 1 * a 0) + (x 0 * b 1 + x 1 * a 1) :=
        add_le_add (hpt 0 ha0 hb0) (hpt 1 ha1 hb1)
    _ = x 0 * (b 0 + b 1) + x 1 * (a 0 + a 1) := by ring
    _ = 1 := by rw [ha_sum, hb_sum, mul_one, mul_one, hx]

private lemma marginal_sum {ι : Type*} (s : Finset ι) (a : Fin 3)
    (f : ι → Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ) :
    Matrix.marginal a (∑ μ ∈ s, f μ) = ∑ μ ∈ s, Matrix.marginal a (f μ) := by
  induction s using Finset.cons_induction <;> simp_all [Matrix.marginal_zero, Matrix.marginal_add]

private lemma subsystemLift_sum {ι : Type*} (s : Finset ι) (b : Fin 3)
    (f : ι → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.subsystemLift (α := fun _ : Fin 3 ↦ Fin 2) b (∑ μ ∈ s, f μ) =
      ∑ μ ∈ s, Matrix.subsystemLift (α := fun _ : Fin 3 ↦ Fin 2) b (f μ) := by
  induction s using Finset.cons_induction <;>
    simp_all [Matrix.subsystemLift_zero, Matrix.subsystemLift_add]

private lemma sum_marginal_subsystemLift_conj_ne {a b : Fin 3} (hba : b ≠ a) {m : ℕ}
    {M : Fin m → Matrix (Fin 2) (Fin 2) ℂ} (hM : IsSinglePartyKraus M)
    (Γ : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ) :
    ∑ μ : Fin m, Matrix.marginal a
        (Matrix.subsystemLift (α := fun _ : Fin 3 ↦ Fin 2) b (M μ) * Γ *
          (Matrix.subsystemLift (α := fun _ : Fin 3 ↦ Fin 2) b (M μ))ᴴ) =
      Matrix.marginal a Γ := by
  rw [isSinglePartyKraus_iff] at hM; rw [← marginal_sum]
  let G := ∑ μ : Fin m, Matrix.subsystemLift (α := fun _ : Fin 3 ↦ Fin 2) b (M μ) * Γ *
    (Matrix.subsystemLift (α := fun _ : Fin 3 ↦ Fin 2) b (M μ))ᴴ
  change Matrix.marginal a G = Matrix.marginal a Γ
  refine Matrix.ext fun i j ↦ ?_
  have htr (X : Matrix (Fin 2) (Fin 2) ℂ) : X i j = (X * Matrix.single j i (1 : ℂ)).trace := by
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two]
  rw [htr (Matrix.marginal a G), htr (Matrix.marginal a Γ), Matrix.trace_marginal_mul,
    Matrix.trace_marginal_mul]
  dsimp only [G]; rw [Finset.sum_mul, Matrix.trace_sum]
  have hterm (μ : Fin m) :
      (Matrix.subsystemLift (α := fun _ : Fin 3 ↦ Fin 2) b (M μ) * Γ *
          (Matrix.subsystemLift (α := fun _ : Fin 3 ↦ Fin 2) b (M μ))ᴴ *
          Matrix.subsystemLift (α := fun _ : Fin 3 ↦ Fin 2) a (Matrix.single j i (1 : ℂ))).trace =
        (Γ * Matrix.subsystemLift (α := fun _ : Fin 3 ↦ Fin 2) b ((M μ)ᴴ * M μ) *
          Matrix.subsystemLift (α := fun _ : Fin 3 ↦ Fin 2) a
            (Matrix.single j i (1 : ℂ))).trace := by
    set L := Matrix.subsystemLift (α := fun _ : Fin 3 ↦ Fin 2) b (M μ)
    set S := Matrix.subsystemLift (α := fun _ : Fin 3 ↦ Fin 2) a (Matrix.single j i (1 : ℂ))
    have hcomm := (Matrix.commute_subsystemLift_of_ne (α := fun _ : Fin 3 ↦ Fin 2) hba.symm
      (Matrix.single j i (1 : ℂ)) (M μ)).eq
    rw [mul_assoc L, mul_assoc L, Matrix.trace_mul_comm L, mul_assoc (Γ * Lᴴ) S L, hcomm,
      ← mul_assoc (Γ * Lᴴ) L S, mul_assoc Γ Lᴴ L, ← Matrix.subsystemLift_conjTranspose,
      ← Matrix.subsystemLift_mul]
  simp_rw [hterm, ← Matrix.trace_sum, ← Finset.sum_mul, ← Matrix.mul_sum,
    ← subsystemLift_sum, hM, Matrix.subsystemLift_one, Matrix.mul_one]

private lemma trace_sq_convex_comb_le {p₀ p₁ : ℝ} (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁)
    (hp : p₀ + p₁ = 1) {H₀ H₁ : Matrix (Fin 2) (Fin 2) ℂ}
    (hH₀ : H₀.IsHermitian) (hH₁ : H₁.IsHermitian) :
    RCLike.re ((((p₀ : ℂ) • H₀ + (p₁ : ℂ) • H₁) ^ 2).trace) ≤
      p₀ * RCLike.re (H₀ ^ 2).trace + p₁ * RCLike.re (H₁ ^ 2).trace := by
  let D : Matrix (Fin 2) (Fin 2) ℂ := H₀ - H₁
  have hD : Dᴴ = D := by simp [D, Matrix.conjTranspose_sub, hH₀.eq, hH₁.eq]
  have hp1c : (p₁ : ℂ) = 1 - (p₀ : ℂ) := by exact_mod_cast (show p₁ = 1 - p₀ by linarith)
  have hdiff : ((p₀ : ℂ) * (H₀ ^ 2).trace + (p₁ : ℂ) * (H₁ ^ 2).trace) -
      (((p₀ : ℂ) • H₀ + (p₁ : ℂ) • H₁) ^ 2).trace = ((p₀ * p₁ : ℝ) : ℂ) * (D ^ 2).trace := by
    rw [show ((p₀ : ℂ) • H₀ + (p₁ : ℂ) • H₁) ^ 2 = ((p₀ : ℂ) ^ 2) • (H₀ ^ 2) +
        ((p₀ : ℂ) * (p₁ : ℂ)) • (H₀ * H₁ + H₁ * H₀) + ((p₁ : ℂ) ^ 2) • (H₁ ^ 2) by
      simp only [sq, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add]
      module, show D ^ 2 = H₀ ^ 2 - (H₀ * H₁ + H₁ * H₀) + H₁ ^ 2 by
      simp only [D, sq, sub_mul, mul_sub]; abel]
    simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
      Matrix.trace_mul_comm H₁ H₀, Complex.ofReal_mul, hp1c]; ring
  have hre := congrArg RCLike.re hdiff
  simp only [RCLike.re_to_complex, Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul] at hre
  have hD2 : (D ^ 2).trace = ∑ i : Fin 2, ∑ j : Fin 2, ((‖D j i‖ ^ 2 : ℝ) : ℂ) := by
    rw [sq]; nth_rw 1 [← hD]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hD_re : 0 ≤ RCLike.re (D ^ 2).trace := by
    rw [hD2]; simp only [RCLike.re_to_complex, Complex.re_sum, Complex.ofReal_re]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hnn : 0 ≤ p₀ * p₁ * RCLike.re (D ^ 2).trace := mul_nonneg (mul_nonneg hp₀ hp₁) hD_re
  simp only [RCLike.re_to_complex] at hnn ⊢; linarith

/-- Each squared bipartite concurrence $c_{a|bc}^2$ is a pure-state LOCC entanglement monotone. -/
theorem concurrence_sq_isEntanglementMonotone (a : Fin 3) :
    IsEntanglementMonotone (fun ψ ↦ concurrence a ψ ^ 2) := by
  refine isEntanglementMonotone_of_twoOutcome ?_
  rw [isTwoOutcomeSinglePartyMonotone_iff]; intro ψ hψ b M hM
  have hnormψ : ‖ψ‖ = 1 := (QuantumInformation.isNormalizedState_iff ψ).mp hψ
  by_cases hba : b = a
  · subst hba
    obtain ⟨U, V, α, β, hab_nn, hα_sum, hβ_sum, hM_svd⟩ :=
      exists_simultaneous_svd_two_outcome hM
    let ψ' := permAction (Equiv.swap (0 : Fin 3) b) ψ
    have hnormψ' : ‖ψ'‖ = 1 := by rw [norm_permAction, hnormψ]
    let x := svdWeights V ψ'
    have hx_sum : x 0 + x 1 = 1 := by simpa [x, hnormψ'] using svdWeights_sum V ψ'
    have hp_eq (μ : Fin 2) : singlePartyProb b (M μ) ψ = x 0 * α μ + x 1 * β μ := by
      rw [singlePartyProb_swap_zero b (M μ) ψ, singlePartyProb_def]
      exact svd_action_norm_sq (hab_nn μ).1 (hab_nn μ).2 (hM_svd μ) ψ'
    have hterm (μ : Fin 2) : (if singlePartyProb b (M μ) ψ = 0 then 0
          else singlePartyProb b (M μ) ψ * concurrence b (singlePartyOutcome b (M μ) ψ) ^ 2) =
        (if x 0 * α μ + x 1 * β μ = 0 then 0
          else α μ * β μ / (x 0 * α μ + x 1 * β μ)) * concurrence b ψ ^ 2 := by
      rw [hp_eq μ]; split_ifs with hp
      · simp
      · have hdet_mul : (M μ).det * ((M μ)ᴴ).det = ((α μ * β μ : ℝ) : ℂ) := by
          rw [Matrix.det_conjTranspose, RCLike.star_def, Complex.mul_conj,
            Complex.normSq_eq_norm_sq, (norm_det_svd (hab_nn μ).1 (hab_nn μ).2 (hM_svd μ)).2]
        have hcsq : concurrence b (singlePartyOutcome b (M μ) ψ) ^ 2 =
            ((singlePartyProb b (M μ) ψ)⁻¹) ^ 2 * (α μ * β μ) * concurrence b ψ ^ 2 := by
          rw [concurrence_sq_eq_four_det, singlePartyOutcome_reduced₁_eq_smul b b (M μ) ψ,
            reduced₁_localAction_single_eq, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul,
            Matrix.det_mul, mul_assoc (M μ).det, mul_comm (reduced₁ b ψ).det,
            ← mul_assoc (M μ).det, hdet_mul, ← Complex.ofReal_inv, ← Complex.ofReal_pow,
            ← mul_assoc, ← Complex.ofReal_mul, RCLike.re_to_complex, Complex.re_ofReal_mul,
            ← RCLike.re_to_complex, concurrence_sq_eq_four_det]; ring
        rw [← hp_eq μ, hcsq]; field_simp [show singlePartyProb b (M μ) ψ ≠ 0 by rwa [hp_eq μ]]
    simp_rw [hterm, ← Finset.sum_mul]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (by rw [one_mul])
    exact sum_div_convex_comb_le (svdWeights_nonneg V ψ' 0) (svdWeights_nonneg V ψ' 1) hx_sum
      (hab_nn 0).1 (hab_nn 1).1 (hab_nn 0).2 (hab_nn 1).2 hα_sum hβ_sum
  · let p : Fin 2 → ℝ := fun μ ↦ singlePartyProb b (M μ) ψ
    have hp_nn (μ : Fin 2) : 0 ≤ p μ := by dsimp only [p]; rw [singlePartyProb_def]; positivity
    have hp_sum : p 0 + p 1 = 1 := by
      simpa [p, Fin.sum_univ_two] using sum_singlePartyProb_eq_one hM hψ
    let σ : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
      fun μ ↦ reduced₁ a (localAction (singleLocalOp b (M μ)) ψ)
    have hσ_sum : σ 0 + σ 1 = reduced₁ a ψ := by
      rw [reduced₁_def a ψ, ← sum_marginal_subsystemLift_conj_ne hba hM (densityOp ψ),
        Fin.sum_univ_two]
      simp only [σ, reduced₁_def, densityOp_localAction, piIsometry_singleLocalOp_eq_subsystemLift]
    have hσ_zero {μ : Fin 2} (h : p μ = 0) : σ μ = 0 := by
      dsimp only [p] at h; rw [singlePartyProb_def] at h
      have hloc : localAction (singleLocalOp b (M μ)) ψ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h)
      have hd0 : densityOp (0 : ThreeQubitVec) = 0 := by ext s t; simp [densityOp_apply]
      dsimp only [σ]; rw [reduced₁_def, hloc, hd0, Matrix.marginal_zero]
    have hσ_smul {μ : Fin 2} (h : p μ ≠ 0) :
        ((p μ : ℝ) : ℂ) • reduced₁ a (singlePartyOutcome b (M μ) ψ) = σ μ := by
      dsimp only [p] at h ⊢
      rw [singlePartyOutcome_reduced₁_eq_smul a b (M μ) ψ, smul_smul, ← Complex.ofReal_inv,
        ← Complex.ofReal_mul, mul_inv_cancel₀ h, Complex.ofReal_one, one_smul]
    rw [Fin.sum_univ_two]
    change (if p 0 = 0 then 0 else p 0 * concurrence a (singlePartyOutcome b (M 0) ψ) ^ 2) +
      (if p 1 = 0 then 0 else p 1 * concurrence a (singlePartyOutcome b (M 1) ψ) ^ 2) ≤
      concurrence a ψ ^ 2
    by_cases hp0 : p 0 = 0
    · have h1 := hσ_smul (by linarith : p 1 ≠ 0)
      rw [show p 1 = 1 by linarith, Complex.ofReal_one, one_smul,
        show σ 1 = reduced₁ a ψ by rw [← hσ_sum, hσ_zero hp0, zero_add]] at h1
      rw [ite_eq_left hp0, zero_add, ite_eq_right (by linarith : p 1 ≠ 0),
        show p 1 = 1 by linarith, one_mul, concurrence_sq_eq_linearEntropy,
        concurrence_sq_eq_linearEntropy, h1]
    · by_cases hp1 : p 1 = 0
      · have h0 := hσ_smul (by linarith : p 0 ≠ 0)
        rw [show p 0 = 1 by linarith, Complex.ofReal_one, one_smul,
          show σ 0 = reduced₁ a ψ by rw [← hσ_sum, hσ_zero hp1, add_zero]] at h0
        rw [ite_eq_right hp0, ite_eq_left hp1, add_zero, show p 0 = 1 by linarith, one_mul,
          concurrence_sq_eq_linearEntropy, concurrence_sq_eq_linearEntropy, h0]
      · rw [ite_eq_right hp0, ite_eq_right hp1]
        let ρ₀ := reduced₁ a (singlePartyOutcome b (M 0) ψ)
        let ρ₁ := reduced₁ a (singlePartyOutcome b (M 1) ψ)
        have htr (χ : ThreeQubitVec) (hχ : QuantumInformation.IsNormalizedState χ) :
            RCLike.re (reduced₁ a χ).trace = 1 := by
          rw [trace_reduced₁_eq_invI₀, ← norm_sq_eq_invI₀,
            (QuantumInformation.isNormalizedState_iff χ).mp hχ, one_pow]
        have hconc := trace_sq_convex_comb_le (hp_nn 0) (hp_nn 1) hp_sum
          (reduced₁_isHermitian a (singlePartyOutcome b (M 0) ψ))
          (reduced₁_isHermitian a (singlePartyOutcome b (M 1) ψ))
        rw [show (p 0 : ℂ) • ρ₀ + (p 1 : ℂ) • ρ₁ = reduced₁ a ψ by
          rw [hσ_smul hp0, hσ_smul hp1, hσ_sum]] at hconc
        simp_rw [concurrence_sq_eq_linearEntropy]
        change p 0 * (2 * (RCLike.re ρ₀.trace ^ 2 - RCLike.re (ρ₀ ^ 2).trace)) +
            p 1 * (2 * (RCLike.re ρ₁.trace ^ 2 - RCLike.re (ρ₁ ^ 2).trace)) ≤
          2 * (RCLike.re (reduced₁ a ψ).trace ^ 2 - RCLike.re (reduced₁ a ψ ^ 2).trace)
        rw [htr _ (isNormalizedState_singlePartyOutcome hp0),
          htr _ (isNormalizedState_singlePartyOutcome hp1), htr _ hψ]
        nlinarith [hp_sum, hconc]

/-- Each bipartite concurrence $c_{a|bc}$ is a pure-state LOCC entanglement monotone. -/
theorem concurrence_isEntanglementMonotone (a : Fin 3) :
    IsEntanglementMonotone (concurrence a) := by
  rw [show concurrence a = fun ψ ↦ Real.sqrt (concurrence a ψ ^ 2) from
    funext fun ψ ↦ (Real.sqrt_sq (concurrence_nonneg a ψ)).symm]
  exact isEntanglementMonotone_comp (concurrence_sq_isEntanglementMonotone a)
    (fun ψ ↦ sq_nonneg (concurrence a ψ))
    (fun _ _ _ _ h ↦ Real.sqrt_le_sqrt h) Real.strictConcaveOn_sqrt.concaveOn

/-- The three-tangle $\tau$ is a pure-state LOCC entanglement monotone. -/
theorem threeTangle_isEntanglementMonotone : IsEntanglementMonotone threeTangle := by
  refine isEntanglementMonotone_of_twoOutcome
    (isTwoOutcomeSinglePartyMonotone_zero_of_perm threeTangle_permAction fun ψ hψ M hM ↦ ?_)
  have hnormψ : ‖ψ‖ = 1 := (QuantumInformation.isNormalizedState_iff ψ).mp hψ
  obtain ⟨U, V, a, b, hab_nn, ha_sum, hb_sum, hM_svd⟩ :=
    exists_simultaneous_svd_two_outcome hM
  let x := svdWeights V ψ
  have hx_sum : x 0 + x 1 = 1 := by simpa [x, hnormψ] using svdWeights_sum V ψ
  have hp_eq (μ : Fin 2) : singlePartyProb 0 (M μ) ψ = x 0 * a μ + x 1 * b μ := by
    rw [singlePartyProb_def]; exact svd_action_norm_sq (hab_nn μ).1 (hab_nn μ).2 (hM_svd μ) ψ
  have hterm (μ : Fin 2) :
      (if singlePartyProb 0 (M μ) ψ = 0 then 0
        else singlePartyProb 0 (M μ) ψ * threeTangle (singlePartyOutcome 0 (M μ) ψ)) =
      (if x 0 * a μ + x 1 * b μ = 0 then 0
        else a μ * b μ / (x 0 * a μ + x 1 * b μ)) * threeTangle ψ := by
    rw [hp_eq μ]; split_ifs with hp
    · simp
    · set φ := localAction (singleLocalOp 0 (M μ)) ψ
      have hφ_sq : x 0 * a μ + x 1 * b μ = ‖φ‖ ^ 2 := by
        simpa [singlePartyProb_def] using (hp_eq μ).symm
      rw [singlePartyOutcome_def]; dsimp only
      rw [threeTangle_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg φ),
        threeTangle_localAction, singleLocalOp_self,
        singleLocalOp_ne (by decide : (1 : Fin 3) ≠ 0),
        singleLocalOp_ne (by decide : (2 : Fin 3) ≠ 0), Matrix.det_one, norm_one, one_pow,
        mul_one, mul_one, (norm_det_svd (hab_nn μ).1 (hab_nn μ).2 (hM_svd μ)).2,
        show ‖φ‖⁻¹ ^ 4 = ((‖φ‖ ^ 2)⁻¹) ^ 2 by ring, ← hφ_sq]
      field_simp [hp]
  simp_rw [hterm, ← Finset.sum_mul]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (threeTangle_nonneg ψ)) (by rw [one_mul])
  exact sum_div_convex_comb_le (svdWeights_nonneg V ψ 0) (svdWeights_nonneg V ψ 1) hx_sum
    (hab_nn 0).1 (hab_nn 1).1 (hab_nn 0).2 (hab_nn 1).2 ha_sum hb_sum

/-! ### 5. Non-Monotonicity Counterexamples for Higher-Degree Powers -/

private lemma ket₃_apply_idx₃ (i j k a b c : Fin 2) :
    (ket₃ i j k).ofLp (idx₃ a b c) = if a = i ∧ b = j ∧ c = k then 1 else 0 := by
  have heq : idx₃ a b c = idx₃ i j k ↔ a = i ∧ b = j ∧ c = k :=
    ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩, by rintro ⟨rfl, rfl, rfl⟩; rfl⟩
  simp only [ket₃_apply, heq]

private lemma norm_eq_one_of_sq {ψ : ThreeQubitVec} (h : ‖ψ‖ ^ 2 = 1) : ‖ψ‖ = 1 := by
  nlinarith [norm_nonneg ψ]

private lemma norm_inv_sqrt_sq (r : ℝ) (hr : 0 ≤ r) : ‖((Real.sqrt r : ℂ)⁻¹)‖ ^ 2 = r⁻¹ := by
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs, Real.sq_sqrt hr]

private lemma isSinglePartyKraus_diag {a b : ℂ}
    (h : (starRingEnd ℂ) a * a + (starRingEnd ℂ) b * b = 1) :
    IsSinglePartyKraus ![Matrix.diagonal ![1, a], Matrix.diagonal ![0, b]] := by
  rw [isSinglePartyKraus_iff, Fin.sum_univ_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp [RCLike.star_def, h]

private lemma diag0_localAction_apply (d : ℂ) (ψ : ThreeQubitVec) (i j k : Fin 2) :
    (localAction (singleLocalOp 0 (Matrix.diagonal ![1, d])) ψ).ofLp (idx₃ i j k) =
      (if i = 0 then 1 else d) * ψ.ofLp (idx₃ i j k) := by
  rw [localAction_singleLocalOp_zero, Fin.sum_univ_two]; fin_cases i <;> simp

private lemma singleParty_of_scaled {M : Matrix (Fin 2) (Fin 2) ℂ} {ψ χ : ThreeQubitVec}
    {c : ℝ} (hc : 0 < c) (hχ : ‖χ‖ = 1)
    (hact : localAction (singleLocalOp 0 M) ψ = ((c : ℝ) : ℂ) • χ) :
    singlePartyProb 0 M ψ = c ^ 2 ∧ singlePartyOutcome 0 M ψ = χ := by
  have hnorm : ‖localAction (singleLocalOp 0 M) ψ‖ = c := by
    rw [hact, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le, hχ, mul_one]
  refine ⟨by rw [singlePartyProb_def, hnorm], ?_⟩
  rw [singlePartyOutcome_def]; dsimp only
  rw [hnorm, hact, smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul, inv_mul_cancel₀ hc.ne',
    Complex.ofReal_one, one_smul]

private lemma twoOutcome_step0_counterexample {f : ThreeQubitVec → ℝ} (hf : ∀ ψ, 0 ≤ f ψ)
    {ψ ψ' : ThreeQubitVec} (hψ : QuantumInformation.IsNormalizedState ψ)
    (M : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (hM : IsSinglePartyKraus M)
    {p : ℝ} (hp : singlePartyProb 0 (M 0) ψ = p) (hp_pos : 0 < p)
    (hout : singlePartyOutcome 0 (M 0) ψ = ψ') (hlt : f ψ < p * f ψ') :
    ¬ IsEntanglementMonotone f := by
  intro hmono
  have hP := (isEntanglementMonotone_iff f).mp hmono ψ hψ
    (PureLOCCProtocol.step 0 2 M hM (fun _ ↦ .stop))
  rw [PureLOCCProtocol.expectedValue_step, Fin.sum_univ_two] at hP
  dsimp only at hP; simp only [PureLOCCProtocol.expectedValue_stop] at hP
  have hterm1_nn : 0 ≤ (if singlePartyProb 0 (M 1) ψ = 0 then 0
      else singlePartyProb 0 (M 1) ψ * f (singlePartyOutcome 0 (M 1) ψ)) := by
    split_ifs <;> [exact le_rfl; exact mul_nonneg (by rw [singlePartyProb_def]; positivity) (hf _)]
  rw [ite_eq_right (by linarith [hp]), hp, hout] at hP; linarith

private lemma ket000_add_ket111_invariants (c₀ c₁ : ℂ) :
    let ψ := c₀ • ket₃ 0 0 0 + c₁ • ket₃ 1 1 1
    threeTangle ψ = 4 * (‖c₀‖ * ‖c₁‖) ^ 2 ∧
      ∀ a : Fin 3, concurrence a ψ ^ 2 = 4 * (‖c₀‖ ^ 2 * ‖c₁‖ ^ 2) := by
  intro ψ
  have hψ (i j k : Fin 2) : ψ.ofLp (idx₃ i j k) =
      if i = 0 ∧ j = 0 ∧ k = 0 then c₀ else if i = 1 ∧ j = 1 ∧ k = 1 then c₁ else 0 := by
    simp only [ψ, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      ket₃_apply_idx₃]; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp
  have htau : threeTangle ψ = 4 * (‖c₀‖ * ‖c₁‖) ^ 2 := by
    have hdet : cayleyHyperdet ψ = (c₀ * c₁) ^ 2 := by rw [cayleyHyperdet_def]; simp [hψ]
    rw [threeTangle_eq_four_norm_hyperdet, hdet, norm_pow, norm_mul]
  refine ⟨htau, fun a ↦ ?_⟩
  rw [concurrence_sq_eq_four_det, Matrix.det_fin_two]
  have hn (z : ℂ) : z.re * z.re + z.im * z.im = ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl <;>
    (simp [reduced₁_zero_apply, reduced₁_one_apply, reduced₁_two_apply, Fin.sum_univ_two, hψ]
     simp only [hn]; ring)

private def ghzSkewVec : ThreeQubitVec :=
  ((Real.sqrt 10 : ℂ)⁻¹) • ket₃ 0 0 0 + ((3 : ℂ) * (Real.sqrt 10 : ℂ)⁻¹) • ket₃ 1 1 1

private lemma ghzSkew_data :
    QuantumInformation.IsNormalizedState ghzSkewVec ∧ IsSinglePartyKraus
      ![Matrix.diagonal ![1, (3⁻¹ : ℂ)], Matrix.diagonal ![0, ((Real.sqrt 8 / 3 : ℝ) : ℂ)]] ∧
    singlePartyProb 0 (Matrix.diagonal ![1, (3⁻¹ : ℂ)]) ghzSkewVec = 1 / 5 ∧
    singlePartyOutcome 0 (Matrix.diagonal ![1, (3⁻¹ : ℂ)]) ghzSkewVec = psiGHZ := by
  have hnorm_ghz : ‖psiGHZ‖ = 1 := norm_eq_one_of_sq <| by
    rw [norm_sq_threeQubitVec, psiGHZ_def]; simp [Fin.sum_univ_two]; norm_num
  have hnorm_skew : QuantumInformation.IsNormalizedState ghzSkewVec := by
    rw [QuantumInformation.isNormalizedState_iff]; refine norm_eq_one_of_sq ?_
    rw [norm_sq_threeQubitVec, ghzSkewVec]
    simpa [Fin.sum_univ_two, mul_pow, inv_pow, sq_abs] using
      (by norm_num : (10 : ℝ)⁻¹ + 3 ^ 2 * 10⁻¹ = 1)
  have hkraus : IsSinglePartyKraus ![Matrix.diagonal ![1, (3⁻¹ : ℂ)],
      Matrix.diagonal ![0, ((Real.sqrt 8 / 3 : ℝ) : ℂ)]] := by
    refine isSinglePartyKraus_diag ?_
    rw [show (3⁻¹ : ℂ) = ((3⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.conj_ofReal,
      Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      show (3⁻¹ : ℝ) * 3⁻¹ + Real.sqrt 8 / 3 * (Real.sqrt 8 / 3) = 1 by
        rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; norm_num, Complex.ofReal_one]
  have hscale : ((Real.sqrt 10 : ℂ)⁻¹) =
      (((Real.sqrt 5)⁻¹ : ℝ) : ℂ) * ((Real.sqrt 2 : ℂ)⁻¹) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
      ← Real.sqrt_mul (by norm_num)]; norm_num
  have hact : localAction (singleLocalOp 0 (Matrix.diagonal ![1, (3⁻¹ : ℂ)])) ghzSkewVec =
      (((Real.sqrt 5)⁻¹ : ℝ) : ℂ) • psiGHZ := by
    refine PiLp.ext fun σ ↦ ?_
    rw [idx₃_eta σ]; generalize σ 0 = i; generalize σ 1 = j; generalize σ 2 = k
    rw [diag0_localAction_apply, ghzSkewVec, psiGHZ_def]
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      ket₃_apply_idx₃]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [hscale]
  have hsp := singleParty_of_scaled (by positivity : (0 : ℝ) < (Real.sqrt 5)⁻¹) hnorm_ghz hact
  exact ⟨hnorm_skew, hkraus, by rw [hsp.1, inv_pow, Real.sq_sqrt (by norm_num), one_div], hsp.2⟩

/-- Counterexample showing that $\tau^2$ is not a pure-state LOCC entanglement monotone. -/
theorem not_isEntanglementMonotone_threeTangle_sq :
    ¬ IsEntanglementMonotone (fun ψ ↦ threeTangle ψ ^ 2) := by
  have hd := ghzSkew_data
  refine twoOutcome_step0_counterexample (fun ψ ↦ sq_nonneg _) hd.1 _ hd.2.1 hd.2.2.1
    (by norm_num) hd.2.2.2 ?_
  have ht1 := (ket000_add_ket111_invariants ((Real.sqrt 10 : ℂ)⁻¹) (3 * (Real.sqrt 10 : ℂ)⁻¹)).1
  have ht2 := (ket000_add_ket111_invariants ((Real.sqrt 2 : ℂ)⁻¹) ((Real.sqrt 2 : ℂ)⁻¹)).1
  change threeTangle ghzSkewVec = _ at ht1
  rw [← smul_add, ← psiGHZ_def] at ht2
  rw [ht1, ht2]
  simp only [mul_pow, norm_mul, Complex.norm_ofNat, norm_inv_sqrt_sq 10 (by norm_num),
    norm_inv_sqrt_sq 2 (by norm_num)]
  norm_num

/-- Counterexample showing that $c_{a|bc}^4$ is not a pure-state LOCC entanglement monotone. -/
theorem not_isEntanglementMonotone_concurrence_pow_four (a : Fin 3) :
    ¬ IsEntanglementMonotone (fun ψ ↦ concurrence a ψ ^ 4) := by
  have hd := ghzSkew_data
  refine twoOutcome_step0_counterexample (fun ψ ↦ pow_nonneg (concurrence_nonneg a ψ) 4)
    hd.1 _ hd.2.1 hd.2.2.1 (by norm_num) hd.2.2.2 ?_
  have hc1 := (ket000_add_ket111_invariants ((Real.sqrt 10 : ℂ)⁻¹) (3 * (Real.sqrt 10 : ℂ)⁻¹)).2 a
  have hc2 := (ket000_add_ket111_invariants ((Real.sqrt 2 : ℂ)⁻¹) ((Real.sqrt 2 : ℂ)⁻¹)).2 a
  change concurrence a ghzSkewVec ^ 2 = _ at hc1
  rw [← smul_add, ← psiGHZ_def] at hc2
  have h4 (x : ℝ) : x ^ 4 = (x ^ 2) ^ 2 := by ring
  rw [h4, h4, hc1, hc2]
  simp only [mul_pow, norm_mul, Complex.norm_ofNat, norm_inv_sqrt_sq 10 (by norm_num),
    norm_inv_sqrt_sq 2 (by norm_num)]
  norm_num

private lemma wBasisVec_wMeasure_sq (c₀ c₁ c₂ : ℂ) :
    wMeasure (c₀ • ket₃ 1 0 0 + c₁ • ket₃ 0 1 0 + c₂ • ket₃ 0 0 1) ^ 2 =
      16 * (‖c₀‖ ^ 2 * ‖c₁‖ ^ 2 * ‖c₂‖ ^ 2) := by
  set ψ := c₀ • ket₃ 1 0 0 + c₁ • ket₃ 0 1 0 + c₂ • ket₃ 0 0 1
  have hψ (i j k : Fin 2) : ψ.ofLp (idx₃ i j k) =
      if i = 1 ∧ j = 0 ∧ k = 0 then c₀ else if i = 0 ∧ j = 1 ∧ k = 0 then c₁
      else if i = 0 ∧ j = 0 ∧ k = 1 then c₂ else 0 := by
    simp only [ψ, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      ket₃_apply_idx₃]; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp
  have hc (i j k : Fin 2) : (cubicTensor ψ).ofLp (idx₃ i j k) =
      if i = 0 ∧ j = 0 ∧ k = 0 then 2 * c₀ * c₁ * c₂ else 0 := by
    rw [cubicTensor_apply]; fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [Fin.sum_univ_two, epsilon_zero_zero, epsilon_zero_one, epsilon_one_zero,
        epsilon_one_one, hψ]; ring
  rw [wMeasure_def, mul_pow, norm_sq_threeQubitVec]; simp_rw [hc]
  simp [Fin.sum_univ_two, mul_pow]; ring

private def wSkewVec : ThreeQubitVec :=
  ((Real.sqrt 7 : ℂ) / 3) • ket₃ 1 0 0 + (3⁻¹ : ℂ) • ket₃ 0 1 0 + (3⁻¹ : ℂ) • ket₃ 0 0 1

private lemma wSkew_data :
    QuantumInformation.IsNormalizedState wSkewVec ∧ IsSinglePartyKraus
      ![Matrix.diagonal ![1, ((Real.sqrt 7 : ℂ)⁻¹)],
        Matrix.diagonal ![0, ((Real.sqrt (6 / 7) : ℝ) : ℂ)]] ∧
    singlePartyProb 0 (Matrix.diagonal ![1, ((Real.sqrt 7 : ℂ)⁻¹)]) wSkewVec = 1 / 3 ∧
    singlePartyOutcome 0 (Matrix.diagonal ![1, ((Real.sqrt 7 : ℂ)⁻¹)]) wSkewVec = psiW := by
  have hnorm_w : ‖psiW‖ = 1 := norm_eq_one_of_sq <| by
    rw [norm_sq_threeQubitVec, psiW_def]; simp [Fin.sum_univ_two]; norm_num
  have hnorm_skew : QuantumInformation.IsNormalizedState wSkewVec := by
    rw [QuantumInformation.isNormalizedState_iff]; refine norm_eq_one_of_sq ?_
    rw [norm_sq_threeQubitVec, wSkewVec]
    simpa [Fin.sum_univ_two, div_pow, sq_abs] using
      (by norm_num : ((3 : ℝ) ^ 2)⁻¹ + ((3 : ℝ) ^ 2)⁻¹ + 7 / 3 ^ 2 = 1)
  have hkraus : IsSinglePartyKraus ![Matrix.diagonal ![1, ((Real.sqrt 7 : ℂ)⁻¹)],
      Matrix.diagonal ![0, ((Real.sqrt (6 / 7) : ℝ) : ℂ)]] := by
    refine isSinglePartyKraus_diag ?_
    rw [← Complex.ofReal_inv, Complex.conj_ofReal, Complex.conj_ofReal, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, ← Complex.ofReal_add,
      show (Real.sqrt 7)⁻¹ * (Real.sqrt 7)⁻¹ + Real.sqrt (6 / 7) * Real.sqrt (6 / 7) = 1 by
        rw [← mul_inv, Real.mul_self_sqrt (by norm_num), Real.mul_self_sqrt (by norm_num)]
        norm_num, Complex.ofReal_one]
  have hscale : (3⁻¹ : ℂ) = (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) * ((Real.sqrt 3 : ℂ)⁻¹) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    push_cast; rfl
  have hc7 : ((Real.sqrt 7 : ℂ)⁻¹) * ((Real.sqrt 7 : ℂ) / 3) = (3⁻¹ : ℂ) := by
    have hs : (Real.sqrt 7 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity); field_simp [hs]
  have hact : localAction (singleLocalOp 0 (Matrix.diagonal ![1, ((Real.sqrt 7 : ℂ)⁻¹)]))
      wSkewVec = (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) • psiW := by
    refine PiLp.ext fun σ ↦ ?_
    rw [idx₃_eta σ]; generalize σ 0 = i; generalize σ 1 = j; generalize σ 2 = k
    rw [diag0_localAction_apply, wSkewVec, psiW_def]
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      ket₃_apply_idx₃]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [hc7, hscale]
  have hsp := singleParty_of_scaled (by positivity : (0 : ℝ) < (Real.sqrt 3)⁻¹) hnorm_w hact
  exact ⟨hnorm_skew, hkraus, by rw [hsp.1, inv_pow, Real.sq_sqrt (by norm_num), one_div], hsp.2⟩

/-- Counterexample showing that $\omega^2$ is not a pure-state LOCC entanglement monotone. -/
theorem not_isEntanglementMonotone_wMeasure_sq :
    ¬ IsEntanglementMonotone (fun ψ ↦ wMeasure ψ ^ 2) := by
  have hd := wSkew_data
  refine twoOutcome_step0_counterexample (fun ψ ↦ sq_nonneg _) hd.1 _ hd.2.1 hd.2.2.1
    (by norm_num) hd.2.2.2 ?_
  have h7 : ‖(Real.sqrt 7 : ℂ) / 3‖ ^ 2 = 7 / 9 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat, div_pow, sq_abs,
      Real.sq_sqrt (by norm_num)]; norm_num
  have hw_skew : wMeasure wSkewVec ^ 2 = 112 / 729 := by
    rw [wSkewVec, wBasisVec_wMeasure_sq, h7]; norm_num
  have hw_psiW : wMeasure psiW ^ 2 = 16 / 27 := by
    rw [psiW_def, smul_add, smul_add, wBasisVec_wMeasure_sq, norm_inv_sqrt_sq 3 (by norm_num)]
    norm_num
  rw [hw_skew, hw_psiW]; norm_num

end Papers.arxiv_2511_07617

end

end
