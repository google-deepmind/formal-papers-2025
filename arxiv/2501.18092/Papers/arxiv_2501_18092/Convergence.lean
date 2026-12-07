module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Qingyu Song, Wei Lin, and Hong Xu, "Learning Provably Improves the Convergence of Gradient
Descent", arXiv:2501.18092 (v6), https://arxiv.org/abs/2501.18092v6. Original paper copyright (c)
2025 Qingyu Song, Wei Lin, and Hong Xu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2501_18092.Bounds

/-!
# Linear Training Convergence of Math-L2O and Non-Vacuity Witness

Formalization of Section 4.2 and Appendix A.5 of Qingyu Song, Wei Lin, and Hong Xu,
*"Learning Provably Improves the Convergence of Gradient Descent"* (`arXiv:2501.18092v6`),
establishing the repaired target bounds used in the training convergence proof under standard
Lean axioms (with the full induction, linear rate theorem, and non-vacuity witness in
`Papers.arxiv_2501_18092.LinearConvergence`).

## Main declarations

* `Papers.arxiv_2501_18092.sumInvLambdaSqPred`, `Papers.arxiv_2501_18092.repDelta2`,
  `Papers.arxiv_2501_18092.repSumLambdaPred`, `Papers.arxiv_2501_18092.repDelta4`:
  repaired Section 4.2 constants.
* `Papers.arxiv_2501_18092.minCoordAbs`, `Papers.arxiv_2501_18092.hybridTargetStep`,
  `Papers.arxiv_2501_18092.hiddenWeightDiffWeightedSum`,
  `Papers.arxiv_2501_18092.asymErrorCoeff`:
  minimum coordinate magnitude, hybrid target iterate (`eq:bounding_target2_g`), hidden weight
  difference sum, and $O(\eta^2)$ MVT asymmetry coefficient.
* `Papers.arxiv_2501_18092.half_norm_sub_trainStep_sq_le`,
  `Papers.arxiv_2501_18092.inner_trainStep_sub_hybridTargetStep_le`,
  `Papers.arxiv_2501_18092.inner_hybridTargetStep_sub_le`: repaired Appendix A.5 target
  bounds (`lemma:bounding_target1`, `lemma:bounding_target2_splited1_wponly`,
  `coro:over_para_lower_bound`, `lemma:bounding_target2_splited2_wponly`).

## Source correspondence

* `eq:bounding_target2_g` (`sec/appendix.tex`, line 1614): `hybridTargetStep`.
* `lemma:bounding_target1` (`sec/appendix.tex`, lines 1527–1594):
  `half_norm_sub_trainStep_sq_le`.
* `lemma:bounding_target2_splited1_wponly` (`sec/appendix.tex`, lines 1640–1870):
  `inner_trainStep_sub_hybridTargetStep_le`.
* `lemma:lb_gradient_input_vk2`, `lemma:lb_gradient_input_vk3`, `coro:over_para_lower_bound`,
  `lemma:bounding_target2_splited2_wponly` (`sec/appendix.tex`, lines 1872–2362):
  `abs_output_mul_innerOutput_le`, `twoSigmoidDeriv_mvt_lower_bound`,
  `coro_over_para_lower_bound`, `inner_hybridTargetStep_sub_le`.
-/

public section

open scoped BigOperators Matrix
namespace Papers.arxiv_2501_18092

/-! ### Section 1: Repaired Constants, Coordinate Minimums, and Hybrid Target -/

private theorem sum_range_eq_Icc (n : ℕ) (f : ℕ → ℝ) :
    ∑ m ∈ Finset.range n, f (m + 1) = ∑ ℓ ∈ Finset.Icc 1 n, f ℓ := by
  refine Finset.sum_bij (fun m _ ↦ m + 1) (fun m hm ↦ ?_) (fun _ _ _ _ h ↦ by omega)
    (fun ℓ hℓ ↦ ⟨ℓ - 1, Finset.mem_range.mpr (by
      have := Finset.mem_Icc.mp hℓ; omega), Nat.sub_add_cancel (Finset.mem_Icc.mp hℓ).1⟩)
    (fun _ _ ↦ rfl)
  simp only [Finset.mem_range] at hm; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

private theorem prod_range_eq_Icc (n : ℕ) (f : ℕ → ℝ) :
    ∏ m ∈ Finset.range n, f (m + 1) = ∏ ℓ ∈ Finset.Icc 1 n, f ℓ := by
  refine Finset.prod_bij (fun m _ ↦ m + 1) (fun m hm ↦ ?_) (fun _ _ _ _ h ↦ by omega)
    (fun ℓ hℓ ↦ ⟨ℓ - 1, Finset.mem_range.mpr (by
      have := Finset.mem_Icc.mp hℓ; omega), Nat.sub_add_cancel (Finset.mem_Icc.mp hℓ).1⟩)
    (fun _ _ ↦ rfl)
  simp only [Finset.mem_range] at hm; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

private theorem abs_ofLp_le_norm {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |v.ofLp i| ≤ ‖v‖ := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg v), EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))

private theorem norm_hadamard_le_of_abs_le {d : ℕ} (v x : EuclideanSpace ℝ (Fin d))
    {C : ℝ} (hC : 0 ≤ C) (hv : ∀ i, |v.ofLp i| ≤ C) : ‖hadamard v x‖ ≤ C * ‖x‖ := by
  rw [← toEuclideanLin_diagMatrix_eq_hadamard]
  exact (norm_toEuclideanLin_le _ _).trans
    (mul_le_mul_of_nonneg_right (spectralNorm_diagMatrix_le v hC hv) (norm_nonneg x))

theorem thetaProd_nonneg {L : ℕ} {lambdaBar : ℕ → ℝ}
    (hlb : ∀ ℓ ∈ Finset.Icc 1 L, 0 ≤ lambdaBar ℓ) : 0 ≤ thetaProd lambdaBar L := by
  rw [thetaProd_def]; exact Finset.prod_nonneg hlb

theorem thetaProd_pos {L : ℕ} {lambdaBar : ℕ → ℝ}
    (hlb : ∀ ℓ ∈ Finset.Icc 1 L, 0 < lambdaBar ℓ) : 0 < thetaProd lambdaBar L := by
  rw [thetaProd_def]; exact Finset.prod_pos hlb

private theorem thetaProd_pred_nonneg {L : ℕ} {lambdaBar : ℕ → ℝ}
    (hlb : ∀ ℓ ∈ Finset.Icc 1 L, 0 ≤ lambdaBar ℓ) : 0 ≤ thetaProd lambdaBar (L - 1) :=
  thetaProd_nonneg (fun ℓ hℓ ↦ hlb ℓ (Finset.mem_Icc.mpr
    ⟨(Finset.mem_Icc.mp hℓ).1, (Finset.mem_Icc.mp hℓ).2.trans (Nat.sub_le L 1)⟩))

theorem thetaProd_eq_mul_last {L : ℕ} (hL : 1 ≤ L) (lambdaBar : ℕ → ℝ) :
    thetaProd lambdaBar L = thetaProd lambdaBar (L - 1) * lambdaBar L := by
  rcases Nat.exists_eq_add_of_le' hL with ⟨k, rfl⟩
  rw [thetaProd_def, thetaProd_def, Nat.add_sub_cancel,
    Finset.prod_Icc_succ_top (by omega : 1 ≤ k + 1)]

/-- Sum of inverse squared layer bounds over hidden layers $1 \le \ell \le L - 1$. -/
@[expose] noncomputable def sumInvLambdaSqPred (lambdaBar : ℕ → ℝ) (L : ℕ) : ℝ :=
  ∑ ℓ ∈ Finset.Icc 1 (L - 1), (lambdaBar ℓ)⁻¹ ^ 2

theorem sumInvLambdaSqPred_def (lambdaBar : ℕ → ℝ) (L : ℕ) :
    sumInvLambdaSqPred lambdaBar L = ∑ ℓ ∈ Finset.Icc 1 (L - 1), (lambdaBar ℓ)⁻¹ ^ 2 := by rfl

theorem sumInvLambdaSqPred_nonneg (lambdaBar : ℕ → ℝ) (L : ℕ) :
    0 ≤ sumInvLambdaSqPred lambdaBar L :=
  Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)

theorem sumInvLambdaSq_nonneg (lambdaBar : ℕ → ℝ) (L : ℕ) :
    0 ≤ sumInvLambdaSq lambdaBar L := by
  rw [sumInvLambdaSq_def]; exact Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)

/-- Decomposition $S_{\bar{\lambda}, L} = S_{\bar{\lambda}, L - 1} + \bar{\lambda}_L^{-2}$
for $L \ge 1$. -/
theorem sumInvLambdaSq_eq_add {L : ℕ} (hL : 1 ≤ L) (lambdaBar : ℕ → ℝ) :
    sumInvLambdaSq lambdaBar L = sumInvLambdaSqPred lambdaBar L + (lambdaBar L)⁻¹ ^ 2 := by
  rcases Nat.exists_eq_add_of_le' hL with ⟨k, rfl⟩
  rw [sumInvLambdaSq_def, sumInvLambdaSqPred_def, Nat.add_sub_cancel,
    Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]

theorem sumInvLambdaSqPred_le {L : ℕ} (hL : 1 ≤ L) (lambdaBar : ℕ → ℝ) :
    sumInvLambdaSqPred lambdaBar L ≤ sumInvLambdaSq lambdaBar L := by
  rw [sumInvLambdaSq_eq_add hL]; linarith [sq_nonneg (lambdaBar L)⁻¹]

/-- Repaired intermediate accumulation factor $\delta_{2,\mathrm{rep}}$. -/
@[expose] noncomputable def repDelta2 {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ) (X₀ : EuclideanSpace ℝ (Fin d))
    (lambdaBar : ℕ → ℝ) (L T : ℕ) : ℝ :=
  ∑ s ∈ Finset.Icc 1 (T - 1),
    (∏ j ∈ Finset.Icc (s + 1) T,
      (Real.sqrt 2 + (1 + β) / 2 * thetaProd lambdaBar L * repPhiStep M Y β X₀ j)) *
    repLambdaStep M Y β X₀ s

theorem repDelta2_def {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b))
    (β : ℝ) (X₀ : EuclideanSpace ℝ (Fin d)) (lambdaBar : ℕ → ℝ) (L T : ℕ) :
    repDelta2 M Y β X₀ lambdaBar L T =
      ∑ s ∈ Finset.Icc 1 (T - 1),
        (∏ j ∈ Finset.Icc (s + 1) T,
          (Real.sqrt 2 + (1 + β) / 2 * thetaProd lambdaBar L * repPhiStep M Y β X₀ j)) *
        repLambdaStep M Y β X₀ s := by rfl

theorem repDelta1_nonneg {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) {β : ℝ} (hβ : 0 < β) (X₀ : EuclideanSpace ℝ (Fin d))
    {lambdaBar : ℕ → ℝ} {L : ℕ} (hlb : ∀ ℓ ∈ Finset.Icc 1 L, 0 ≤ lambdaBar ℓ) (t : ℕ) :
    0 ≤ repDelta1 M Y β X₀ lambdaBar L t := by
  rw [repDelta1_def]
  refine Finset.sum_nonneg (fun s _ ↦ mul_nonneg (Finset.prod_nonneg (fun j _ ↦ ?_))
    (repLambdaStep_nonneg M Y hβ X₀ s))
  exact add_nonneg (Real.sqrt_nonneg 2) (mul_nonneg (mul_nonneg (by linarith)
    (thetaProd_nonneg hlb)) (repPhiStep_nonneg M Y hβ X₀ j))

theorem repDelta2_nonneg {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) {β : ℝ} (hβ : 0 < β) (X₀ : EuclideanSpace ℝ (Fin d))
    {lambdaBar : ℕ → ℝ} {L : ℕ} (hlb : ∀ ℓ ∈ Finset.Icc 1 L, 0 ≤ lambdaBar ℓ) (T : ℕ) :
    0 ≤ repDelta2 M Y β X₀ lambdaBar L T := by
  rw [repDelta2_def]
  refine Finset.sum_nonneg (fun s _ ↦ mul_nonneg (Finset.prod_nonneg (fun j _ ↦ ?_))
    (repLambdaStep_nonneg M Y hβ X₀ s))
  exact add_nonneg (Real.sqrt_nonneg 2) (mul_nonneg (mul_nonneg (by linarith)
    (thetaProd_nonneg hlb)) (repPhiStep_nonneg M Y hβ X₀ j))

@[simp] theorem repDelta2_one {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ) (X₀ : EuclideanSpace ℝ (Fin d))
    (lambdaBar : ℕ → ℝ) (L : ℕ) : repDelta2 M Y β X₀ lambdaBar L 1 = 0 := by
  simp [repDelta2_def]

/-- Decomposition $\delta_{1,\mathrm{rep}}^T = \delta_{2,\mathrm{rep}} + \Lambda_{T,\mathrm{rep}}$
for $T \ge 1$. -/
theorem repDelta1_succ {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ) (X₀ : EuclideanSpace ℝ (Fin d))
    (lambdaBar : ℕ → ℝ) (L : ℕ) {T : ℕ} (hT : 1 ≤ T) :
    repDelta1 M Y β X₀ lambdaBar L T =
      repDelta2 M Y β X₀ lambdaBar L T + repLambdaStep M Y β X₀ T := by
  rcases Nat.exists_eq_add_of_le' hT with ⟨t, rfl⟩
  rw [repDelta1_def, repDelta2_def, Nat.add_sub_cancel,
    Finset.sum_Icc_succ_top (by omega : 1 ≤ t + 1)]
  simp

/-- Factorization $\delta_{2,\mathrm{rep}} = (\sqrt{2} + \frac{1+\beta}{2}\Theta_L
\Phi_{T,\mathrm{rep}}) \delta_{1,\mathrm{rep}}^{T-1}$ for $T \ge 1$. -/
theorem repDelta2_eq_mul_repDelta1_pred {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ) (X₀ : EuclideanSpace ℝ (Fin d))
    (lambdaBar : ℕ → ℝ) (L : ℕ) {T : ℕ} (hT : 1 ≤ T) :
    repDelta2 M Y β X₀ lambdaBar L T =
      (Real.sqrt 2 + (1 + β) / 2 * thetaProd lambdaBar L * repPhiStep M Y β X₀ T) *
        repDelta1 M Y β X₀ lambdaBar L (T - 1) := by
  rcases Nat.exists_eq_add_of_le' hT with ⟨t, rfl⟩
  rw [repDelta2_def, repDelta1_def, Nat.add_sub_cancel, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun s hs ↦ ?_)
  rw [Finset.prod_Icc_succ_top (Nat.add_le_add_right (Finset.mem_Icc.mp hs).2 1)]; ring

/-- Repaired partial weighted gradient sum over $1 \le t \le T - 1$. -/
@[expose] noncomputable def repSumLambdaPred {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ) (X₀ : EuclideanSpace ℝ (Fin d)) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc 1 (T - 1), (Real.sqrt 2) ^ (T - t) * repLambdaStep M Y β X₀ t

theorem repSumLambdaPred_def {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ) (X₀ : EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    repSumLambdaPred M Y β X₀ T =
      ∑ t ∈ Finset.Icc 1 (T - 1), (Real.sqrt 2) ^ (T - t) * repLambdaStep M Y β X₀ t := by rfl

theorem repSumLambdaPred_nonneg {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) {β : ℝ} (hβ : 0 < β) (X₀ : EuclideanSpace ℝ (Fin d))
    (T : ℕ) : 0 ≤ repSumLambdaPred M Y β X₀ T :=
  Finset.sum_nonneg (fun t _ ↦ mul_nonneg (pow_nonneg (Real.sqrt_nonneg 2) _)
    (repLambdaStep_nonneg M Y hβ X₀ t))

@[simp] theorem repSumLambdaPred_one {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ) (X₀ : EuclideanSpace ℝ (Fin d)) :
    repSumLambdaPred M Y β X₀ 1 = 0 := by simp [repSumLambdaPred_def]

theorem repSumLambda_eq_add {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ) (X₀ : EuclideanSpace ℝ (Fin d))
    {T : ℕ} (hT : 1 ≤ T) :
    repSumLambda M Y β X₀ T = repSumLambdaPred M Y β X₀ T + repLambdaStep M Y β X₀ T := by
  rcases Nat.exists_eq_add_of_le' hT with ⟨t, rfl⟩
  rw [repSumLambda_def, repSumLambdaPred_def, Nat.add_sub_cancel,
    Finset.sum_Icc_succ_top (by omega : 1 ≤ t + 1)]
  simp

/-- Repaired sigmoid derivative lower-bound factor $\delta_{4,\mathrm{rep}}$. -/
@[expose] noncomputable def repDelta4 {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ) (X₀ : EuclideanSpace ℝ (Fin d))
    (lambdaBar : ℕ → ℝ) (L T : ℕ) : ℝ :=
  Real.sigmoid (repGradBound M Y β X₀ T * thetaProd lambdaBar L) *
    (1 - Real.sigmoid (repGradBound M Y β X₀ T * thetaProd lambdaBar L))

theorem repDelta4_def {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ) (X₀ : EuclideanSpace ℝ (Fin d))
    (lambdaBar : ℕ → ℝ) (L T : ℕ) :
    repDelta4 M Y β X₀ lambdaBar L T =
      Real.sigmoid (repGradBound M Y β X₀ T * thetaProd lambdaBar L) *
        (1 - Real.sigmoid (repGradBound M Y β X₀ T * thetaProd lambdaBar L)) := by rfl

theorem repDelta4_pos {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ) (X₀ : EuclideanSpace ℝ (Fin d))
    (lambdaBar : ℕ → ℝ) (L T : ℕ) :
    0 < repDelta4 M Y β X₀ lambdaBar L T := sigmoid_mul_one_sub_pos _

theorem repDelta4_le_quarter {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ) (X₀ : EuclideanSpace ℝ (Fin d))
    (lambdaBar : ℕ → ℝ) (L T : ℕ) :
    repDelta4 M Y β X₀ lambdaBar L T ≤ 1 / 4 := sigmoid_mul_one_sub_le_quarter _

@[simp] theorem repDelta4_one {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ) (X₀ : EuclideanSpace ℝ (Fin d))
    (lambdaBar : ℕ → ℝ) (L : ℕ) :
    repDelta4 M Y β X₀ lambdaBar L 1 = delta4 M Y β X₀ lambdaBar L 1 := by
  rw [repDelta4_def, repGradBound_one, delta4_def]

/-- Minimum coordinate magnitude $\min_i |v_i|$ of a vector $v \in \mathbb{R}^d$. -/
@[expose] noncomputable def minCoordAbs {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if hd : 0 < d then Finset.univ.inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun i ↦ |v.ofLp i|)
  else 0

theorem minCoordAbs_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    minCoordAbs v =
      if hd : 0 < d then Finset.univ.inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun i ↦ |v.ofLp i|)
      else 0 := by rfl

theorem minCoordAbs_nonneg {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : 0 ≤ minCoordAbs v := by
  rw [minCoordAbs_def]; split_ifs
  · exact Finset.le_inf' _ _ (fun i _ ↦ abs_nonneg (v.ofLp i))
  · exact le_rfl

theorem minCoordAbs_le_abs {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    minCoordAbs v ≤ |v.ofLp i| := by
  have hd : 0 < d := Nat.zero_lt_of_lt i.isLt
  rw [minCoordAbs_def]; split_ifs
  exact Finset.inf'_le _ (Finset.mem_univ i)

theorem le_minCoordAbs_iff {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (hd : 0 < d) (c : ℝ) :
    c ≤ minCoordAbs v ↔ ∀ i : Fin d, c ≤ |v.ofLp i| := by
  refine ⟨fun h i ↦ h.trans (minCoordAbs_le_abs v i), fun h ↦ ?_⟩
  rw [minCoordAbs_def]; split_ifs
  exact Finset.le_inf' _ _ (fun i _ ↦ h i)

theorem minCoordAbs_mul_norm_sq_le {d : ℕ} (v x : EuclideanSpace ℝ (Fin d)) :
    (minCoordAbs v) ^ 2 * ‖x‖ ^ 2 ≤
      ‖WithLp.toLp 2 (fun i : Fin d ↦ v.ofLp i * x.ofLp i)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ ↦ ?_)
  simp only [Real.norm_eq_abs, sq_abs, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [← sq_abs (v.ofLp i)]
  exact pow_le_pow_left₀ (minCoordAbs_nonneg v) (minCoordAbs_le_abs v i) 2

theorem minCoordAbs_sub_norm_le {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    minCoordAbs u - ‖u - v‖ ≤ minCoordAbs v := by
  by_cases hd : 0 < d
  · rw [le_minCoordAbs_iff v hd]
    intro i
    have hi : minCoordAbs u ≤ |u.ofLp i| := minCoordAbs_le_abs u i
    have htri : |u.ofLp i| ≤ |v.ofLp i| + |u.ofLp i - v.ofLp i| := by
      simpa [add_sub_cancel] using abs_add_le (v.ofLp i) (u.ofLp i - v.ofLp i)
    have hsub : |(u - v).ofLp i| = |u.ofLp i - v.ofLp i| := rfl
    linarith [abs_ofLp_le_norm (u - v) i]
  · rw [minCoordAbs_def, minCoordAbs_def]; split_ifs
    linarith [norm_nonneg (u - v)]

/-- Hybrid target iterate $Z$ combining $W_{\mathrm{next}}$ in the output layer with
$W_{\mathrm{curr}}$ in the hidden layers and penultimate iterate (`eq:bounding_target2_g`). -/
@[expose] noncomputable def hybridTargetStep {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ}
    (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ)
    (T : ℕ) (X₀ : EuclideanSpace ℝ (Fin d))
    (W_next W_curr : MathL2OWeights hiddenWidth L) : EuclideanSpace ℝ (Fin d) :=
  let Xprev := mathL2OIterate M Y β W_curr X₀ (T - 1)
  let PZ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i : Fin d ↦
    twoSigmoid ((W_next.output * mathL2OInnerOutput M Y β W_curr X₀ (L - 1) T) 0 i))
  Xprev - (1 / β : ℝ) • hadamard PZ (leastSquaresGrad M Y Xprev)

theorem hybridTargetStep_def {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ}
    (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ)
    (T : ℕ) (X₀ : EuclideanSpace ℝ (Fin d))
    (W_next W_curr : MathL2OWeights hiddenWidth L) :
    hybridTargetStep M Y β T X₀ W_next W_curr =
      mathL2OIterate M Y β W_curr X₀ (T - 1) -
        (1 / β : ℝ) • hadamard
          (WithLp.toLp 2 (fun i : Fin d ↦
            twoSigmoid ((W_next.output * mathL2OInnerOutput M Y β W_curr X₀ (L - 1) T) 0 i)))
          (leastSquaresGrad M Y (mathL2OIterate M Y β W_curr X₀ (T - 1))) := by rfl

theorem mathL2OIterate_eq_step_of_pos {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ}
    (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ)
    (W : MathL2OWeights hiddenWidth L) (X₀ : EuclideanSpace ℝ (Fin d))
    {T : ℕ} (hT : 1 ≤ T) :
    mathL2OIterate M Y β W X₀ T =
      mathL2OStep M Y β W (mathL2OIterate M Y β W X₀ (T - 1)) := by
  rcases Nat.exists_eq_add_of_le' hT with ⟨t, rfl⟩
  rw [Nat.add_sub_cancel, mathL2OIterate_succ]

private theorem hybridTargetStep_self_of_pos {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ}
    (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ)
    {T : ℕ} (hT : 1 ≤ T) (X₀ : EuclideanSpace ℝ (Fin d))
    (W : MathL2OWeights hiddenWidth L) :
    hybridTargetStep M Y β T X₀ W W = mathL2OIterate M Y β W X₀ T := by
  rw [hybridTargetStep_def, mathL2OIterate_eq_step_of_pos M Y β W X₀ hT, mathL2OStep_def]
  rfl

private theorem hybridTargetStep_eq_stepContraction {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ}
    (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ)
    (T : ℕ) (X₀ : EuclideanSpace ℝ (Fin d))
    (W_next W_curr : MathL2OWeights hiddenWidth L) :
    let Xprev := mathL2OIterate M Y β W_curr X₀ (T - 1)
    let PZ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i : Fin d ↦
      twoSigmoid ((W_next.output * mathL2OInnerOutput M Y β W_curr X₀ (L - 1) T) 0 i))
    hybridTargetStep M Y β T X₀ W_next W_curr =
      Matrix.toEuclideanLin (stepContractionMatrix M β PZ) Xprev +
        (1 / β : ℝ) • Matrix.toEuclideanLin (diagMatrix PZ * M.transpose) Y := by
  dsimp only
  rw [hybridTargetStep_def, ← toEuclideanLin_diagMatrix_eq_hadamard, leastSquaresGrad_def,
    map_sub, map_sub, smul_sub]
  simp only [stepContractionMatrix_def, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, toEuclideanLin_one_apply, toEuclideanLin_mul_apply]
  abel

/-! ### Section 2: Bounding Targets 1 and 2 (Appendix A.5) -/

/-- Weighted difference sum over hidden layers $1 \le \ell \le L - 1$. -/
@[expose] noncomputable def hiddenWeightDiffWeightedSum {hiddenWidth : ℕ → ℕ}
    (L : ℕ) (lambdaBar : ℕ → ℝ) (W_a W_b : MathL2OWeights hiddenWidth L) : ℝ :=
  ∑ m ∈ Finset.range (L - 1),
    (lambdaBar (m + 1))⁻¹ * spectralNorm (W_a.hidden m - W_b.hidden m)

theorem hiddenWeightDiffWeightedSum_def {hiddenWidth : ℕ → ℕ}
    (L : ℕ) (lambdaBar : ℕ → ℝ) (W_a W_b : MathL2OWeights hiddenWidth L) :
    hiddenWeightDiffWeightedSum L lambdaBar W_a W_b =
      ∑ m ∈ Finset.range (L - 1),
        (lambdaBar (m + 1))⁻¹ * spectralNorm (W_a.hidden m - W_b.hidden m) := by rfl

theorem hiddenWeightDiffWeightedSum_nonneg {hiddenWidth : ℕ → ℕ}
    {L : ℕ} {lambdaBar : ℕ → ℝ} (hlb : ∀ ℓ ∈ Finset.Icc 1 L, 0 < lambdaBar ℓ)
    (W_a W_b : MathL2OWeights hiddenWidth L) :
    0 ≤ hiddenWeightDiffWeightedSum L lambdaBar W_a W_b := by
  rw [hiddenWeightDiffWeightedSum_def]
  refine Finset.sum_nonneg (fun m hm ↦ ?_)
  exact mul_nonneg (inv_nonneg.mpr (hlb (m + 1) (Finset.mem_Icc.mpr
    ⟨by omega, by have := Finset.mem_range.mp hm; omega⟩)).le) (spectralNorm_nonneg _)

theorem weightDiffWeightedSum_eq_hidden_add {hiddenWidth : ℕ → ℕ}
    {L : ℕ} (hL : 1 ≤ L) (lambdaBar : ℕ → ℝ) (W_a W_b : MathL2OWeights hiddenWidth L) :
    weightDiffWeightedSum L lambdaBar W_a W_b =
      hiddenWeightDiffWeightedSum L lambdaBar W_a W_b +
        (lambdaBar L)⁻¹ * spectralNorm (W_a.output - W_b.output) := by
  rw [weightDiffWeightedSum_def, hiddenWeightDiffWeightedSum_def,
    ite_eq_left_iff.mpr (fun h ↦ absurd hL h)]

theorem hiddenWeightDiffWeightedSum_trainStep_le {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ}
    {M : Matrix (Fin b) (Fin d) ℝ} (Y : EuclideanSpace ℝ (Fin b)) {β : ℝ} (hβ : IsBetaSmooth M β)
    (W : MathL2OWeights hiddenWidth L) (X₀ : EuclideanSpace ℝ (Fin d))
    (lambdaBar : ℕ → ℝ) (T : ℕ) {η : ℝ} (hη : 0 ≤ η)
    (hlb : ∀ ℓ ∈ Finset.Icc 1 L, 0 < lambdaBar ℓ)
    (hW : (∀ m < L - 1, spectralNorm (W.hidden m) ≤ lambdaBar (m + 1)) ∧
      spectralNorm W.output ≤ lambdaBar L) :
    hiddenWeightDiffWeightedSum L lambdaBar (mathL2OTrainStep M Y β T X₀ η W) W ≤
      (η * Real.sqrt β * thetaProd lambdaBar L * repSumLambda M Y β X₀ T *
        sumInvLambdaSqPred lambdaBar L / 2) *
        ‖Matrix.toEuclideanLin M (mathL2OIterate M Y β W X₀ T) - Y‖ := by
  rw [hiddenWeightDiffWeightedSum_def]
  set resNorm := ‖Matrix.toEuclideanLin M (mathL2OIterate M Y β W X₀ T) - Y‖
  have hterm : ∀ m ∈ Finset.range (L - 1),
      (lambdaBar (m + 1))⁻¹ *
          spectralNorm ((mathL2OTrainStep M Y β T X₀ η W).hidden m - W.hidden m) ≤
        (η * Real.sqrt β * thetaProd lambdaBar L * repSumLambda M Y β X₀ T * resNorm / 2) *
          (lambdaBar (m + 1))⁻¹ ^ 2 := by
    intro m hm
    have hm_lt : m < L - 1 := Finset.mem_range.mp hm
    have hm_pos : 0 < lambdaBar (m + 1) := hlb (m + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [mathL2OTrainStep_hidden, sub_sub_cancel_left, spectralNorm_neg, spectralNorm_smul,
      abs_of_nonneg hη]
    have hg := spectralNorm_innerLayerGrad_le Y hβ W X₀ lambdaBar T m hm_lt hlb hW
    calc (lambdaBar (m + 1))⁻¹ * (η * spectralNorm (innerLayerGrad M Y β T X₀ W m))
        ≤ (lambdaBar (m + 1))⁻¹ * (η * ((Real.sqrt β * thetaProd lambdaBar L *
            repSumLambda M Y β X₀ T / (2 * lambdaBar (m + 1))) * resNorm)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg hη) (inv_nonneg.mpr hm_pos.le)
      _ = _ := by ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum, sum_range_eq_Icc (L - 1) (fun ℓ ↦ (lambdaBar ℓ)⁻¹ ^ 2),
    ← sumInvLambdaSqPred_def]
  exact le_of_eq (by ring)

theorem weightDiffWeightedSum_trainStep_le {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ}
    (hL : 1 ≤ L) {M : Matrix (Fin b) (Fin d) ℝ} (Y : EuclideanSpace ℝ (Fin b))
    {β : ℝ} (hβ : IsBetaSmooth M β) (W : MathL2OWeights hiddenWidth L)
    (X₀ : EuclideanSpace ℝ (Fin d)) (lambdaBar : ℕ → ℝ) (T : ℕ) {η : ℝ} (hη : 0 ≤ η)
    (hlb : ∀ ℓ ∈ Finset.Icc 1 L, 0 < lambdaBar ℓ)
    (hW : (∀ m < L - 1, spectralNorm (W.hidden m) ≤ lambdaBar (m + 1)) ∧
      spectralNorm W.output ≤ lambdaBar L) :
    weightDiffWeightedSum L lambdaBar (mathL2OTrainStep M Y β T X₀ η W) W ≤
      (η * Real.sqrt β * thetaProd lambdaBar L * repSumLambda M Y β X₀ T *
        sumInvLambdaSq lambdaBar L / 2) *
        ‖Matrix.toEuclideanLin M (mathL2OIterate M Y β W X₀ T) - Y‖ := by
  rw [weightDiffWeightedSum_eq_hidden_add hL]
  set resNorm := ‖Matrix.toEuclideanLin M (mathL2OIterate M Y β W X₀ T) - Y‖
  have h1 := hiddenWeightDiffWeightedSum_trainStep_le Y hβ W X₀ lambdaBar T hη hlb hW
  have hL_pos : 0 < lambdaBar L := hlb L (Finset.mem_Icc.mpr ⟨hL, le_rfl⟩)
  have h2 : (lambdaBar L)⁻¹ *
      spectralNorm ((mathL2OTrainStep M Y β T X₀ η W).output - W.output) ≤
      (η * Real.sqrt β * thetaProd lambdaBar L * repSumLambda M Y β X₀ T * resNorm / 2) *
        (lambdaBar L)⁻¹ ^ 2 := by
    rw [mathL2OTrainStep_output, sub_sub_cancel_left, spectralNorm_neg, spectralNorm_smul,
      abs_of_nonneg hη]
    have hg := spectralNorm_lastLayerGrad_le hL Y hβ W X₀ lambdaBar T hlb hW.1
    calc (lambdaBar L)⁻¹ * (η * spectralNorm (lastLayerGrad M Y β T X₀ W))
        ≤ (lambdaBar L)⁻¹ * (η * ((Real.sqrt β * thetaProd lambdaBar L *
            repSumLambda M Y β X₀ T / (2 * lambdaBar L)) * resNorm)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg hη) (inv_nonneg.mpr hL_pos.le)
      _ = _ := by ring
  refine (add_le_add h1 h2).trans_eq ?_
  rw [sumInvLambdaSq_eq_add hL]; ring

/-- Repaired first bounding target (`lemma:bounding_target1`). -/
theorem half_norm_sub_trainStep_sq_le {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ} (hL : 1 ≤ L)
    {M : Matrix (Fin b) (Fin d) ℝ} (Y : EuclideanSpace ℝ (Fin b)) {β : ℝ} (hβ : IsBetaSmooth M β)
    (W : MathL2OWeights hiddenWidth L) (X₀ : EuclideanSpace ℝ (Fin d))
    (lambdaBar : ℕ → ℝ) (T : ℕ) {η : ℝ} (hη : 0 ≤ η)
    (hlb : ∀ ℓ ∈ Finset.Icc 1 L, 0 < lambdaBar ℓ)
    (hW : (∀ m < L - 1, spectralNorm (W.hidden m) ≤ lambdaBar (m + 1)) ∧
      spectralNorm W.output ≤ lambdaBar L)
    (hW' : (∀ m < L - 1, spectralNorm ((mathL2OTrainStep M Y β T X₀ η W).hidden m) ≤
        lambdaBar (m + 1)) ∧
      spectralNorm (mathL2OTrainStep M Y β T X₀ η W).output ≤ lambdaBar L) :
    (1 / 2 : ℝ) * ‖Matrix.toEuclideanLin M (mathL2OIterate M Y β
        (mathL2OTrainStep M Y β T X₀ η W) X₀ T) -
        Matrix.toEuclideanLin M (mathL2OIterate M Y β W X₀ T)‖ ^ 2 ≤
      (β ^ 2 * η ^ 2 / 16) * (repDelta1 M Y β X₀ lambdaBar L T) ^ 2 *
        (repSumLambda M Y β X₀ T) ^ 2 *
        (thetaProd lambdaBar L ^ 2 * sumInvLambdaSq lambdaBar L) ^ 2 *
        mathL2OTrainingLoss M Y β T X₀ W := by
  set W' := mathL2OTrainStep M Y β T X₀ η W
  set X' := mathL2OIterate M Y β W' X₀ T
  set X := mathL2OIterate M Y β W X₀ T
  set resNorm := ‖Matrix.toEuclideanLin M X - Y‖
  have hM : ‖Matrix.toEuclideanLin M X' - Matrix.toEuclideanLin M X‖ ≤ Real.sqrt β * ‖X' - X‖ := by
    rw [← map_sub]
    exact (norm_toEuclideanLin_le M (X' - X)).trans
      (mul_le_mul_of_nonneg_right hβ.spectralNorm_le_sqrt (norm_nonneg _))
  have hX := norm_mathL2OIterate_sub_le hL Y hβ W' W X₀ lambdaBar T hlb
    ⟨fun m hm ↦ max_le (hW'.1 m hm) (hW.1 m hm), hW'.2⟩
  have hWdiff := weightDiffWeightedSum_trainStep_le hL Y hβ W X₀ lambdaBar T hη hlb hW
  have hdl := repDelta1_nonneg M Y hβ.beta_pos X₀ (fun ℓ hℓ ↦ (hlb ℓ hℓ).le) T
  have hth := thetaProd_nonneg (fun ℓ hℓ ↦ (hlb ℓ hℓ).le)
  have hX2 : ‖X' - X‖ ≤ (η * Real.sqrt β / 4) * repDelta1 M Y β X₀ lambdaBar L T *
      repSumLambda M Y β X₀ T * (thetaProd lambdaBar L ^ 2 * sumInvLambdaSq lambdaBar L) *
      resNorm := (hX.trans (mul_le_mul_of_nonneg_left hWdiff (by positivity))).trans_eq (by ring)
  have hsq : Real.sqrt β * Real.sqrt β = β := Real.mul_self_sqrt hβ.beta_pos.le
  have hM2 : ‖Matrix.toEuclideanLin M X' - Matrix.toEuclideanLin M X‖ ≤
      (η * β / 4) * repDelta1 M Y β X₀ lambdaBar L T * repSumLambda M Y β X₀ T *
        (thetaProd lambdaBar L ^ 2 * sumInvLambdaSq lambdaBar L) * resNorm := by
    refine (hM.trans (mul_le_mul_of_nonneg_left hX2 (Real.sqrt_nonneg β))).trans_eq ?_
    calc Real.sqrt β * ((η * Real.sqrt β / 4) * repDelta1 M Y β X₀ lambdaBar L T *
          repSumLambda M Y β X₀ T * (thetaProd lambdaBar L ^ 2 * sumInvLambdaSq lambdaBar L) *
          resNorm) = (η * (Real.sqrt β * Real.sqrt β) / 4) * repDelta1 M Y β X₀ lambdaBar L T *
          repSumLambda M Y β X₀ T * (thetaProd lambdaBar L ^ 2 * sumInvLambdaSq lambdaBar L) *
          resNorm := by ring
      _ = _ := by rw [hsq]
  have hpow := pow_le_pow_left₀ (norm_nonneg _) hM2 2
  rw [mathL2OTrainingLoss_def, leastSquaresObj_def]
  calc (1 / 2 : ℝ) * ‖Matrix.toEuclideanLin M X' - Matrix.toEuclideanLin M X‖ ^ 2
      ≤ (1 / 2 : ℝ) * ((η * β / 4) * repDelta1 M Y β X₀ lambdaBar L T *
          repSumLambda M Y β X₀ T * (thetaProd lambdaBar L ^ 2 * sumInvLambdaSq lambdaBar L) *
          resNorm) ^ 2 := mul_le_mul_of_nonneg_left hpow (by norm_num)
    _ = _ := by ring

/-- Repaired first split of the second bounding target
(`lemma:bounding_target2_splited1_wponly`). -/
theorem inner_trainStep_sub_hybridTargetStep_le {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L T : ℕ}
    (hL : 1 ≤ L) (hT : 1 ≤ T) {M : Matrix (Fin b) (Fin d) ℝ} (Y : EuclideanSpace ℝ (Fin b))
    {β : ℝ} (hβ : IsBetaSmooth M β) (W : MathL2OWeights hiddenWidth L)
    (X₀ : EuclideanSpace ℝ (Fin d)) (lambdaBar : ℕ → ℝ) {η : ℝ} (hη : 0 ≤ η)
    (hlb : ∀ ℓ ∈ Finset.Icc 1 L, 0 < lambdaBar ℓ)
    (hW : (∀ m < L - 1, spectralNorm (W.hidden m) ≤ lambdaBar (m + 1)) ∧
      spectralNorm W.output ≤ lambdaBar L)
    (hW' : (∀ m < L - 1, spectralNorm ((mathL2OTrainStep M Y β T X₀ η W).hidden m) ≤
        lambdaBar (m + 1)) ∧
      spectralNorm (mathL2OTrainStep M Y β T X₀ η W).output ≤ lambdaBar L) :
    inner ℝ (Matrix.toEuclideanLin M
        (mathL2OIterate M Y β (mathL2OTrainStep M Y β T X₀ η W) X₀ T) -
        Matrix.toEuclideanLin M (hybridTargetStep M Y β T X₀
          (mathL2OTrainStep M Y β T X₀ η W) W))
        (Matrix.toEuclideanLin M (mathL2OIterate M Y β W X₀ T) - Y) ≤
      (β * η / 2) *
        (repDelta2 M Y β X₀ lambdaBar L T *
            (thetaProd lambdaBar L ^ 2 * sumInvLambdaSq lambdaBar L) +
          repLambdaStep M Y β X₀ T *
            (thetaProd lambdaBar L ^ 2 * sumInvLambdaSqPred lambdaBar L)) *
        repSumLambda M Y β X₀ T * mathL2OTrainingLoss M Y β T X₀ W := by
  set W' := mathL2OTrainStep M Y β T X₀ η W
  set X' := mathL2OIterate M Y β W' X₀ T
  set Z := hybridTargetStep M Y β T X₀ W' W
  set X := mathL2OIterate M Y β W X₀ T
  set resNorm := ‖Matrix.toEuclideanLin M X - Y‖
  have hinner : inner ℝ (Matrix.toEuclideanLin M X' - Matrix.toEuclideanLin M Z)
      (Matrix.toEuclideanLin M X - Y) ≤ ‖X' - Z‖ * (Real.sqrt β * resNorm) := by
    rw [← map_sub, inner_toEuclideanLin_left]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      ((norm_toEuclideanLin_le M.transpose _).trans
        (mul_le_mul_of_nonneg_right hβ.spectralNorm_transpose_le_sqrt (norm_nonneg _)))
      (norm_nonneg _))
  set Xprev' := mathL2OIterate M Y β W' X₀ (T - 1)
  set Xprev := mathL2OIterate M Y β W X₀ (T - 1)
  set P' := mathL2OStepSize M Y β W' X₀ T
  let W_hyb : MathL2OWeights hiddenWidth L := ⟨W.hidden, W'.output⟩
  set PZ := nnStepSizeVec W_hyb Xprev (leastSquaresGrad M Y Xprev)
  have hPZ_eq : WithLp.toLp 2 (fun i : Fin d ↦
      twoSigmoid ((W'.output * mathL2OInnerOutput M Y β W X₀ (L - 1) T) 0 i)) = PZ := by
    ext i; rw [WithLp.ofLp_toLp, nnStepSizeVec_ofLp_apply, mathL2OInnerOutput_def]
  have hX'_eq : X' = Matrix.toEuclideanLin (stepContractionMatrix M β P') Xprev' +
      (1 / β : ℝ) • Matrix.toEuclideanLin (diagMatrix P' * M.transpose) Y := by
    have ht : T = (T - 1) + 1 := (Nat.sub_add_cancel hT).symm
    have hstep := mathL2OIterate_succ_eq_stepContraction M Y β W' X₀ (T - 1)
    rwa [← ht] at hstep
  have hZ_eq : Z = Matrix.toEuclideanLin (stepContractionMatrix M β PZ) Xprev +
      (1 / β : ℝ) • Matrix.toEuclideanLin (diagMatrix PZ * M.transpose) Y := by
    have h := hybridTargetStep_eq_stepContraction M Y β T X₀ W' W
    dsimp only at h; rwa [hPZ_eq] at h
  have hsplit : X' - Z =
      Matrix.toEuclideanLin (stepContractionMatrix M β P') (Xprev' - Xprev) -
        (1 / β : ℝ) • Matrix.toEuclideanLin (diagMatrix P' - diagMatrix PZ)
          (Matrix.toEuclideanLin (M.transpose * M) Xprev -
            Matrix.toEuclideanLin M.transpose Y) := by
    rw [hX'_eq, hZ_eq]
    simp only [stepContractionMatrix_def, map_sub, map_smul, LinearMap.sub_apply,
      LinearMap.smul_apply, toEuclideanLin_one_apply, toEuclideanLin_mul_apply]
    module
  have hP'_norm : spectralNorm (stepContractionMatrix M β P') ≤ Real.sqrt 2 := by
    refine spectralNorm_stepContractionMatrix_le_sqrt_two hβ P' (fun i ↦ ?_)
    rw [show P' = mathL2OStepSize M Y β W' X₀ T from rfl, mathL2OStepSize_def,
      nnStepSizeVec_ofLp_apply]
    exact ⟨(twoSigmoid_pos _).le, (twoSigmoid_lt_two _).le⟩
  have hgradXprev : (1 / β : ℝ) * ‖Matrix.toEuclideanLin (M.transpose * M) Xprev -
        Matrix.toEuclideanLin M.transpose Y‖ ≤ repPhiStep M Y β X₀ T := by
    have htri : ‖Matrix.toEuclideanLin (M.transpose * M) Xprev -
          Matrix.toEuclideanLin M.transpose Y‖ ≤
        β * repXBound M Y β X₀ (T - 1) + ‖Matrix.toEuclideanLin M.transpose Y‖ := by
      have h1 := norm_sub_le (Matrix.toEuclideanLin (M.transpose * M) Xprev)
        (Matrix.toEuclideanLin M.transpose Y)
      have h2 := (norm_toEuclideanLin_le (M.transpose * M) Xprev).trans
        (mul_le_mul hβ.spectralNorm_transpose_mul_self_le
          (norm_mathL2OIterate_le Y hβ W X₀ (T - 1)) (norm_nonneg _) hβ.beta_pos.le)
      linarith
    rw [repPhiStep_def]
    have hβ_pos := hβ.beta_pos
    calc (1 / β) * ‖Matrix.toEuclideanLin (M.transpose * M) Xprev -
            Matrix.toEuclideanLin M.transpose Y‖
        ≤ (1 / β) * (β * repXBound M Y β X₀ (T - 1) + ‖Matrix.toEuclideanLin M.transpose Y‖) :=
          mul_le_mul_of_nonneg_left htri (one_div_nonneg.mpr hβ_pos.le)
      _ = repXBound M Y β X₀ (T - 1) + (1 / β) * ‖Matrix.toEuclideanLin M.transpose Y‖ := by
          field_simp
  have hterm2 : ‖(1 / β : ℝ) • Matrix.toEuclideanLin (diagMatrix P' - diagMatrix PZ)
        (Matrix.toEuclideanLin (M.transpose * M) Xprev - Matrix.toEuclideanLin M.transpose Y)‖ ≤
      repPhiStep M Y β X₀ T * spectralNorm (diagMatrix P' - diagMatrix PZ) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hβ.beta_pos)]
    calc (1 / β) * ‖Matrix.toEuclideanLin (diagMatrix P' - diagMatrix PZ) _‖
        ≤ ((1 / β) * ‖Matrix.toEuclideanLin (M.transpose * M) Xprev -
            Matrix.toEuclideanLin M.transpose Y‖) * spectralNorm (diagMatrix P' - diagMatrix PZ) :=
          (mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le _ _)
            (one_div_nonneg.mpr hβ.beta_pos.le)).trans_eq (by ring)
      _ ≤ repPhiStep M Y β X₀ T * spectralNorm (diagMatrix P' - diagMatrix PZ) :=
          mul_le_mul_of_nonneg_right hgradXprev (spectralNorm_nonneg _)
  have hPdiff : spectralNorm (diagMatrix P' - diagMatrix PZ) ≤
      (1 / 2 : ℝ) * (1 + β) * thetaProd lambdaBar L * ‖Xprev' - Xprev‖ +
        (1 / 2 : ℝ) * repGradBound M Y β X₀ T * thetaProd lambdaBar L *
          hiddenWeightDiffWeightedSum L lambdaBar W' W := by
    rw [show P' = nnStepSizeVec W' Xprev' (leastSquaresGrad M Y Xprev') from by
      rw [show P' = mathL2OStepSize M Y β W' X₀ T from rfl, mathL2OStepSize_def]]
    have hp := spectralNorm_diagMatrix_nnStepSizeVec_sub_le hL Y hβ W' W_hyb Xprev' Xprev
      lambdaBar hlb ⟨fun m hm ↦ max_le (hW'.1 m hm) (hW.1 m hm), hW'.2⟩
    have hwd : weightDiffWeightedSum L lambdaBar W' W_hyb =
        hiddenWeightDiffWeightedSum L lambdaBar W' W := by
      rw [weightDiffWeightedSum_eq_hidden_add hL]
      simp [W_hyb, hiddenWeightDiffWeightedSum_def]
    have hXprev : ‖Xprev‖ + ‖leastSquaresGrad M Y Xprev‖ ≤ repGradBound M Y β X₀ T := by
      rw [repGradBound_def]
      have h1 := norm_mathL2OIterate_le Y hβ W X₀ (T - 1)
      have h2 := hβ.norm_grad_le Y Xprev
      have hbp : 0 ≤ 1 + β := by linarith [hβ.beta_pos]
      nlinarith
    have hth := thetaProd_nonneg (fun ℓ hℓ ↦ (hlb ℓ hℓ).le)
    have hhd := hiddenWeightDiffWeightedSum_nonneg hlb W' W
    rw [hwd] at hp
    exact hp.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hXprev (by norm_num)) hth) hhd))
  have hXprev_diff := norm_mathL2OIterate_sub_le hL Y hβ W' W X₀ lambdaBar (T - 1) hlb
    ⟨fun m hm ↦ max_le (hW'.1 m hm) (hW.1 m hm), hW'.2⟩
  have hphi := repPhiStep_nonneg M Y hβ.beta_pos X₀ T
  have hth := thetaProd_nonneg (fun ℓ hℓ ↦ (hlb ℓ hℓ).le)
  have hbp : 0 ≤ 1 + β := by linarith [hβ.beta_pos]
  have hcoeff_nn : 0 ≤ Real.sqrt 2 + (1 + β) / 2 * thetaProd lambdaBar L *
      repPhiStep M Y β X₀ T := by positivity
  have hXZ : ‖X' - Z‖ ≤ (1 / 2 : ℝ) * thetaProd lambdaBar L *
      (repDelta2 M Y β X₀ lambdaBar L T * weightDiffWeightedSum L lambdaBar W' W +
        repLambdaStep M Y β X₀ T * hiddenWeightDiffWeightedSum L lambdaBar W' W) := by
    calc ‖X' - Z‖ ≤ ‖Matrix.toEuclideanLin (stepContractionMatrix M β P') (Xprev' - Xprev)‖ +
            ‖(1 / β : ℝ) • Matrix.toEuclideanLin (diagMatrix P' - diagMatrix PZ) _‖ := by
          rw [hsplit]; exact norm_sub_le _ _
      _ ≤ Real.sqrt 2 * ‖Xprev' - Xprev‖ +
            repPhiStep M Y β X₀ T * spectralNorm (diagMatrix P' - diagMatrix PZ) :=
          add_le_add ((norm_toEuclideanLin_le _ _).trans
            (mul_le_mul_of_nonneg_right hP'_norm (norm_nonneg _))) hterm2
      _ ≤ (Real.sqrt 2 + (1 + β) / 2 * thetaProd lambdaBar L * repPhiStep M Y β X₀ T) *
            ‖Xprev' - Xprev‖ + (1 / 2 : ℝ) * thetaProd lambdaBar L *
            repLambdaStep M Y β X₀ T * hiddenWeightDiffWeightedSum L lambdaBar W' W := by
          have := mul_le_mul_of_nonneg_left hPdiff hphi
          rw [repLambdaStep_def]; linarith
      _ ≤ (Real.sqrt 2 + (1 + β) / 2 * thetaProd lambdaBar L * repPhiStep M Y β X₀ T) *
            ((1 / 2 : ℝ) * repDelta1 M Y β X₀ lambdaBar L (T - 1) * thetaProd lambdaBar L *
              weightDiffWeightedSum L lambdaBar W' W) + (1 / 2 : ℝ) * thetaProd lambdaBar L *
            repLambdaStep M Y β X₀ T * hiddenWeightDiffWeightedSum L lambdaBar W' W :=
          add_le_add (mul_le_mul_of_nonneg_left hXprev_diff hcoeff_nn) le_rfl
      _ = _ := by rw [repDelta2_eq_mul_repDelta1_pred M Y β X₀ lambdaBar L hT]; ring
  have hW_tot := weightDiffWeightedSum_trainStep_le hL Y hβ W X₀ lambdaBar T hη hlb hW
  have hW_hid := hiddenWeightDiffWeightedSum_trainStep_le Y hβ W X₀ lambdaBar T hη hlb hW
  have hd2 := repDelta2_nonneg M Y hβ.beta_pos X₀ (fun ℓ hℓ ↦ (hlb ℓ hℓ).le) T
  have hlam := repLambdaStep_nonneg M Y hβ.beta_pos X₀ T
  have hXZ2 : ‖X' - Z‖ ≤ (η * Real.sqrt β / 4) *
      (repDelta2 M Y β X₀ lambdaBar L T *
          (thetaProd lambdaBar L ^ 2 * sumInvLambdaSq lambdaBar L) +
        repLambdaStep M Y β X₀ T *
          (thetaProd lambdaBar L ^ 2 * sumInvLambdaSqPred lambdaBar L)) *
      repSumLambda M Y β X₀ T * resNorm :=
    (hXZ.trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hW_tot hd2)
      (mul_le_mul_of_nonneg_left hW_hid hlam)) (by positivity))).trans_eq (by ring)
  have hsq_b : Real.sqrt β * Real.sqrt β = β := Real.mul_self_sqrt hβ.beta_pos.le
  refine hinner.trans ((mul_le_mul_of_nonneg_right hXZ2 (by positivity)).trans_eq ?_)
  rw [mathL2OTrainingLoss_def, leastSquaresObj_def]
  ring_nf
  rw [Real.sq_sqrt hβ.beta_pos.le]
  ring

/-- Entrywise bound $|(W_a.\mathrm{output} \cdot G_{L-1,t}(W_b))_{0,i}| \le
\mathrm{repGradBound}(t)\,\Theta_L$ (repaired `lemma:lb_gradient_input_vk2` and `vk3`). -/
theorem abs_output_mul_innerOutput_le {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ} (hL : 1 ≤ L)
    {M : Matrix (Fin b) (Fin d) ℝ} (Y : EuclideanSpace ℝ (Fin b)) {β : ℝ} (hβ : IsBetaSmooth M β)
    (W_out W_in : MathL2OWeights hiddenWidth L) (X₀ : EuclideanSpace ℝ (Fin d))
    (lambdaBar : ℕ → ℝ) (t : ℕ)
    (hlb : ∀ ℓ ∈ Finset.Icc 1 L, 0 ≤ lambdaBar ℓ)
    (hOut : spectralNorm W_out.output ≤ lambdaBar L)
    (hIn : ∀ m < L - 1, spectralNorm (W_in.hidden m) ≤ lambdaBar (m + 1)) (i : Fin d) :
    |(W_out.output * mathL2OInnerOutput M Y β W_in X₀ (L - 1) t) 0 i| ≤
      repGradBound M Y β X₀ t * thetaProd lambdaBar L := by
  have hG := frobeniusNorm_mathL2OInnerOutput_le Y hβ W_in X₀ lambdaBar (L - 1) t
    (fun s hs ↦ ⟨hlb (s + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), hIn s hs⟩)
  have hprod := prod_range_pred_mul_last_eq_thetaProd hL lambdaBar
  have hL_nn : 0 ≤ lambdaBar L := hlb L (Finset.mem_Icc.mpr ⟨hL, le_rfl⟩)
  calc |(W_out.output * mathL2OInnerOutput M Y β W_in X₀ (L - 1) t) 0 i|
      ≤ frobeniusNorm (W_out.output * mathL2OInnerOutput M Y β W_in X₀ (L - 1) t) :=
        abs_entry_le_frobeniusNorm _ 0 i
    _ ≤ spectralNorm W_out.output * frobeniusNorm (mathL2OInnerOutput M Y β W_in X₀ (L - 1) t) :=
        frobeniusNorm_mul_le _ _
    _ ≤ lambdaBar L * (repGradBound M Y β X₀ t *
          ∏ s ∈ Finset.range (L - 1), lambdaBar (s + 1)) :=
        mul_le_mul hOut hG (frobeniusNorm_nonneg _) hL_nn
    _ = repGradBound M Y β X₀ t * thetaProd lambdaBar L := by rw [← hprod]; ring

/-- Lower bound $2\delta_{4,\mathrm{rep}} \le 2\sigma(c)(1-\sigma(c))$ on $[-\delta_3 \Theta_L,
\delta_3 \Theta_L]$. -/
theorem twoSigmoidDeriv_mvt_lower_bound {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ) (X₀ : EuclideanSpace ℝ (Fin d))
    (lambdaBar : ℕ → ℝ) (L T : ℕ) {c : ℝ}
    (hc : |c| ≤ repGradBound M Y β X₀ T * thetaProd lambdaBar L) :
    2 * repDelta4 M Y β X₀ lambdaBar L T ≤ 2 * Real.sigmoid c * (1 - Real.sigmoid c) := by
  set B := repGradBound M Y β X₀ T * thetaProd lambdaBar L
  have hbc := abs_le.mp hc
  have hmin := twoSigmoidDeriv_min_on_Icc hbc.1 hbc.2
  have hsymm : 2 * Real.sigmoid (-B) * (1 - Real.sigmoid (-B)) =
      2 * Real.sigmoid B * (1 - Real.sigmoid B) := by
    rw [Real.sigmoid_neg]; ring
  rw [hsymm, min_self] at hmin
  rw [repDelta4_def]; linarith

/-- Repaired symmetric kernel lower bound (`coro:over_para_lower_bound`). -/
theorem coro_over_para_lower_bound {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L T : ℕ}
    {M : Matrix (Fin b) (Fin d) ℝ} {Y : EuclideanSpace ℝ (Fin b)} {β β₀ : ℝ}
    (hRank : HasFullRowRank M β₀) (X₀ : EuclideanSpace ℝ (Fin d))
    (W : MathL2OWeights hiddenWidth L) (lambdaBar : ℕ → ℝ)
    (G : Matrix (Fin (layerWidth hiddenWidth (L - 1))) (Fin d) ℝ)
    (d_b g_prev : EuclideanSpace ℝ (Fin d))
    {α γ : ℝ} (hα_nn : 0 ≤ α) (hα : α ≤ G.minSingularValue)
    (hγ_nn : 0 ≤ γ) (hγ : γ ≤ minCoordAbs g_prev)
    (hdb : ∀ i : Fin d, 2 * repDelta4 M Y β X₀ lambdaBar L T ≤ d_b.ofLp i) :
    8 * (β₀ / β ^ 2) * (repDelta4 M Y β X₀ lambdaBar L T) ^ 2 * α ^ 2 * γ ^ 2 *
        mathL2OTrainingLoss M Y β T X₀ W ≤
      (1 / β ^ 2) * ‖Matrix.toEuclideanLin G (hadamard d_b (hadamard g_prev
        (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ T))))‖ ^ 2 := by
  set g_T := leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ T)
  set u := hadamard g_prev g_T
  set D := repDelta4 M Y β X₀ lambdaBar L T
  have hD_nn : 0 ≤ D := (repDelta4_pos M Y β X₀ lambdaBar L T).le
  have hG : α ^ 2 * ‖hadamard d_b u‖ ^ 2 ≤ ‖Matrix.toEuclideanLin G (hadamard d_b u)‖ ^ 2 := by
    have h2 : α * ‖hadamard d_b u‖ ≤ ‖Matrix.toEuclideanLin G (hadamard d_b u)‖ :=
      (mul_le_mul_of_nonneg_right hα (norm_nonneg _)).trans
        (Matrix.minSingularValue_mul_norm_le G (hadamard d_b u))
    simpa [mul_pow] using pow_le_pow_left₀ (mul_nonneg hα_nn (norm_nonneg _)) h2 2
  have hdb_sq : (2 * D) ^ 2 * ‖u‖ ^ 2 ≤ ‖hadamard d_b u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ ↦ ?_)
    simp only [hadamard_ofLp_apply, Real.norm_eq_abs, sq_abs, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (hdb i) 2
  have hu_sq : γ ^ 2 * ‖g_T‖ ^ 2 ≤ ‖u‖ ^ 2 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hγ_nn hγ 2) (sq_nonneg _)).trans
      (by simpa [u, hadamard_def] using minCoordAbs_mul_norm_sq_le g_prev g_T)
  have hgT_sq : 2 * β₀ * mathL2OTrainingLoss M Y β T X₀ W ≤ ‖g_T‖ ^ 2 := by
    rw [mathL2OTrainingLoss_def, leastSquaresObj_def]
    have hg_eq : g_T = Matrix.toEuclideanLin M.transpose
        (Matrix.toEuclideanLin M (mathL2OIterate M Y β W X₀ T) - Y) :=
      leastSquaresGrad_def _ _ _
    rw [hg_eq]
    linarith [hRank.2 (Matrix.toEuclideanLin M (mathL2OIterate M Y β W X₀ T) - Y)]
  have hcomb : 8 * β₀ * D ^ 2 * α ^ 2 * γ ^ 2 * mathL2OTrainingLoss M Y β T X₀ W ≤
      ‖Matrix.toEuclideanLin G (hadamard d_b u)‖ ^ 2 := by
    have h1 : γ ^ 2 * (2 * β₀ * mathL2OTrainingLoss M Y β T X₀ W) ≤ ‖u‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left hgT_sq (sq_nonneg _)).trans hu_sq
    have h2 : (2 * D) ^ 2 * (γ ^ 2 * (2 * β₀ * mathL2OTrainingLoss M Y β T X₀ W)) ≤
        ‖hadamard d_b u‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)).trans hdb_sq
    have h3 : α ^ 2 * ((2 * D) ^ 2 * (γ ^ 2 * (2 * β₀ * mathL2OTrainingLoss M Y β T X₀ W))) ≤
        ‖Matrix.toEuclideanLin G (hadamard d_b u)‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans hG
    linarith
  calc 8 * (β₀ / β ^ 2) * D ^ 2 * α ^ 2 * γ ^ 2 * mathL2OTrainingLoss M Y β T X₀ W
      = (1 / β ^ 2) * (8 * β₀ * D ^ 2 * α ^ 2 * γ ^ 2 * mathL2OTrainingLoss M Y β T X₀ W) := by
        ring
    _ ≤ (1 / β ^ 2) * ‖Matrix.toEuclideanLin G (hadamard d_b u)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hcomb (one_div_nonneg.mpr (sq_nonneg β))

/-- Asymmetry error coefficient $K_{\mathrm{asym}}$ in the $t = T$ MVT mismatch bound. -/
@[expose] noncomputable def asymErrorCoeff {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ) (X₀ : EuclideanSpace ℝ (Fin d))
    (lambdaBar : ℕ → ℝ) (L T : ℕ) : ℝ :=
  (1 / 4 : ℝ) * β * Real.sqrt β * (thetaProd lambdaBar (L - 1)) ^ 4 *
    (repLambdaStep M Y β X₀ T) ^ 2 * repGradBound M Y β X₀ T * repSumLambda M Y β X₀ T

theorem asymErrorCoeff_def {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ) (X₀ : EuclideanSpace ℝ (Fin d))
    (lambdaBar : ℕ → ℝ) (L T : ℕ) :
    asymErrorCoeff M Y β X₀ lambdaBar L T =
      (1 / 4 : ℝ) * β * Real.sqrt β * (thetaProd lambdaBar (L - 1)) ^ 4 *
        (repLambdaStep M Y β X₀ T) ^ 2 * repGradBound M Y β X₀ T *
        repSumLambda M Y β X₀ T := by rfl

theorem asymErrorCoeff_nonneg {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) {β : ℝ} (hβ : 0 < β) (X₀ : EuclideanSpace ℝ (Fin d))
    {lambdaBar : ℕ → ℝ} {L : ℕ} (hlb : ∀ ℓ ∈ Finset.Icc 1 L, 0 ≤ lambdaBar ℓ) (T : ℕ) :
    0 ≤ asymErrorCoeff M Y β X₀ lambdaBar L T := by
  rw [asymErrorCoeff_def]
  have hth := thetaProd_pred_nonneg hlb
  have hl := repLambdaStep_nonneg M Y hβ X₀ T
  have hg := repGradBound_nonneg M Y hβ X₀ T
  have hs := repSumLambda_nonneg M Y hβ X₀ T
  positivity

private theorem inner_row_mul_inner_eq {m d : ℕ}
    (v : EuclideanSpace ℝ (Fin d)) (A : Matrix (Fin d) (Fin d) ℝ)
    (G₁ G₂ : Matrix (Fin m) (Fin d) ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin d, w.ofLp i * ((rowMatrix v * A * G₁.transpose * G₂) 0 i) =
      inner ℝ (Matrix.toEuclideanLin G₂ w)
        (Matrix.toEuclideanLin G₁ (Matrix.toEuclideanLin A.transpose v)) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Matrix.mul_apply, rowMatrix_apply, Matrix.transpose_apply]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_congr rfl (fun _ _ ↦
    Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_congr rfl (fun _ _ ↦ by ring))))

private theorem inner_hybridTargetStep_sub_eq_sum {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L T : ℕ}
    (hT : 1 ≤ T) {M : Matrix (Fin b) (Fin d) ℝ} (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ)
    (X₀ : EuclideanSpace ℝ (Fin d)) (W : MathL2OWeights hiddenWidth L) (η : ℝ) :
    ∃ c : Fin d → ℝ,
      (∀ i : Fin d, c i ∈ Set.Icc
        (min (((mathL2OTrainStep M Y β T X₀ η W).output *
            mathL2OInnerOutput M Y β W X₀ (L - 1) T) 0 i)
          ((W.output * mathL2OInnerOutput M Y β W X₀ (L - 1) T) 0 i))
        (max (((mathL2OTrainStep M Y β T X₀ η W).output *
            mathL2OInnerOutput M Y β W X₀ (L - 1) T) 0 i)
          ((W.output * mathL2OInnerOutput M Y β W X₀ (L - 1) T) 0 i))) ∧
      inner ℝ (Matrix.toEuclideanLin M
          (hybridTargetStep M Y β T X₀ (mathL2OTrainStep M Y β T X₀ η W) W) -
          Matrix.toEuclideanLin M (mathL2OIterate M Y β W X₀ T))
          (Matrix.toEuclideanLin M (mathL2OIterate M Y β W X₀ T) - Y) =
        -(η / β ^ 2) * ∑ t ∈ Finset.Icc 1 T,
          inner ℝ (Matrix.toEuclideanLin (mathL2OInnerOutput M Y β W X₀ (L - 1) T)
              (hadamard (WithLp.toLp 2 (fun i : Fin d ↦
                2 * Real.sigmoid (c i) * (1 - Real.sigmoid (c i))))
                (hadamard (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ (T - 1)))
                  (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ T)))))
            (Matrix.toEuclideanLin (mathL2OInnerOutput M Y β W X₀ (L - 1) t)
              (Matrix.toEuclideanLin
                (diagMatrix (sigmoidDerivVec (mathL2OStepSize M Y β W X₀ t)) *
                  diagMatrix (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ (t - 1))) *
                  (stepTransitionProd M Y β W X₀ t T).transpose)
                (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ T)))) := by
  classical
  set W' := mathL2OTrainStep M Y β T X₀ η W
  set X_T := mathL2OIterate M Y β W X₀ T
  set Xprev := mathL2OIterate M Y β W X₀ (T - 1)
  set g_T := leastSquaresGrad M Y X_T
  set g_prev := leastSquaresGrad M Y Xprev
  set G_T := mathL2OInnerOutput M Y β W X₀ (L - 1) T
  have hmvt : ∀ i : Fin d, ∃ ci ∈ Set.Icc
      (min ((W'.output * G_T) 0 i) ((W.output * G_T) 0 i))
      (max ((W'.output * G_T) 0 i) ((W.output * G_T) 0 i)),
      twoSigmoid ((W'.output * G_T) 0 i) - twoSigmoid ((W.output * G_T) 0 i) =
        (2 * Real.sigmoid ci * (1 - Real.sigmoid ci)) *
          ((W'.output * G_T) 0 i - (W.output * G_T) 0 i) :=
    fun i ↦ exists_twoSigmoid_sub_eq_deriv_mul _ _
  choose c hc_mem hc_eq using hmvt
  refine ⟨c, hc_mem, ?_⟩
  set db : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (fun i : Fin d ↦ 2 * Real.sigmoid (c i) * (1 - Real.sigmoid (c i)))
  set u := hadamard g_prev g_T
  rw [← map_sub, inner_toEuclideanLin_left]
  change inner ℝ (hybridTargetStep M Y β T X₀ W' W - X_T) g_T = _
  rw [show X_T = mathL2OIterate M Y β W X₀ T from rfl,
    ← hybridTargetStep_self_of_pos M Y β hT X₀ W, hybridTargetStep_def, hybridTargetStep_def]
  have hdiff : (Xprev - (1 / β : ℝ) • hadamard (WithLp.toLp 2 (fun i ↦
        twoSigmoid ((W'.output * G_T) 0 i))) g_prev) -
      (Xprev - (1 / β : ℝ) • hadamard (WithLp.toLp 2 (fun i ↦
        twoSigmoid ((W.output * G_T) 0 i))) g_prev) =
      -(1 / β : ℝ) • hadamard (WithLp.toLp 2 (fun i ↦
        twoSigmoid ((W'.output * G_T) 0 i) - twoSigmoid ((W.output * G_T) 0 i))) g_prev := by
    ext i; simp [hadamard_ofLp_apply]; ring
  rw [hdiff, inner_smul_left, conj_trivial]
  have hWG : ∀ i : Fin d, (W'.output * G_T) 0 i - (W.output * G_T) 0 i =
      (η / β) * ∑ t ∈ Finset.Icc 1 T,
        ((rowMatrix g_T * stepTransitionProd M Y β W X₀ t T *
          diagMatrix (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ (t - 1))) *
          diagMatrix (sigmoidDerivVec (mathL2OStepSize M Y β W X₀ t)) *
          (mathL2OInnerOutput M Y β W X₀ (L - 1) t).transpose * G_T) 0 i) := by
    intro i
    have hw : W'.output - W.output = (η / β) • ∑ t ∈ Finset.Icc 1 T,
        rowMatrix g_T * stepTransitionProd M Y β W X₀ t T *
          diagMatrix (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ (t - 1))) *
          diagMatrix (sigmoidDerivVec (mathL2OStepSize M Y β W X₀ t)) *
          (mathL2OInnerOutput M Y β W X₀ (L - 1) t).transpose := by
      rw [show W' = mathL2OTrainStep M Y β T X₀ η W from rfl, mathL2OTrainStep_output,
        sub_sub_cancel_left, lastLayerGrad_def, neg_smul, smul_neg, neg_neg, smul_smul,
        mul_one_div]
    rw [← Matrix.sub_apply, ← Matrix.sub_mul, hw, Matrix.smul_mul, Matrix.sum_mul,
      Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  have hin_eq : inner ℝ (hadamard (WithLp.toLp 2 (fun i ↦
        twoSigmoid ((W'.output * G_T) 0 i) - twoSigmoid ((W.output * G_T) 0 i))) g_prev) g_T =
      (η / β) * ∑ t ∈ Finset.Icc 1 T,
        inner ℝ (Matrix.toEuclideanLin G_T (hadamard db u))
          (Matrix.toEuclideanLin (mathL2OInnerOutput M Y β W X₀ (L - 1) t)
            (Matrix.toEuclideanLin
              (diagMatrix (sigmoidDerivVec (mathL2OStepSize M Y β W X₀ t)) *
                diagMatrix (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ (t - 1))) *
                (stepTransitionProd M Y β W X₀ t T).transpose) g_T)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [star_trivial, hadamard_ofLp_apply]
    calc ∑ i : Fin d, g_T.ofLp i * ((twoSigmoid ((W'.output * G_T) 0 i) -
            twoSigmoid ((W.output * G_T) 0 i)) * g_prev.ofLp i)
        = ∑ i : Fin d, (db.ofLp i * g_prev.ofLp i * g_T.ofLp i) *
            ((η / β) * ∑ t ∈ Finset.Icc 1 T,
              ((rowMatrix g_T * stepTransitionProd M Y β W X₀ t T *
                diagMatrix (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ (t - 1))) *
                diagMatrix (sigmoidDerivVec (mathL2OStepSize M Y β W X₀ t)) *
                (mathL2OInnerOutput M Y β W X₀ (L - 1) t).transpose * G_T) 0 i)) := by
          refine Finset.sum_congr rfl (fun i _ ↦ ?_)
          rw [hc_eq i, hWG i]; dsimp only [db]; ring
      _ = ∑ i : Fin d, ∑ t ∈ Finset.Icc 1 T,
            (db.ofLp i * g_prev.ofLp i * g_T.ofLp i) * ((η / β) *
              ((rowMatrix g_T * stepTransitionProd M Y β W X₀ t T *
                diagMatrix (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ (t - 1))) *
                diagMatrix (sigmoidDerivVec (mathL2OStepSize M Y β W X₀ t)) *
                (mathL2OInnerOutput M Y β W X₀ (L - 1) t).transpose * G_T) 0 i)) := by
          refine Finset.sum_congr rfl (fun i _ ↦ ?_)
          rw [Finset.mul_sum, Finset.mul_sum]
      _ = ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d,
            (db.ofLp i * g_prev.ofLp i * g_T.ofLp i) * ((η / β) *
              ((rowMatrix g_T * stepTransitionProd M Y β W X₀ t T *
                diagMatrix (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ (t - 1))) *
                diagMatrix (sigmoidDerivVec (mathL2OStepSize M Y β W X₀ t)) *
                (mathL2OInnerOutput M Y β W X₀ (L - 1) t).transpose * G_T) 0 i)) :=
          Finset.sum_comm
      _ = (η / β) * ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d, (hadamard db u).ofLp i *
            ((rowMatrix g_T * (stepTransitionProd M Y β W X₀ t T *
              diagMatrix (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ (t - 1))) *
              diagMatrix (sigmoidDerivVec (mathL2OStepSize M Y β W X₀ t))) *
              (mathL2OInnerOutput M Y β W X₀ (L - 1) t).transpose * G_T) 0 i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun t _ ↦ ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ ↦ ?_)
          simp only [u, hadamard_ofLp_apply, Matrix.mul_assoc]; ring
      _ = _ := by
          congr 1; refine Finset.sum_congr rfl (fun t _ ↦ ?_)
          have htrans : (stepTransitionProd M Y β W X₀ t T *
              diagMatrix (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ (t - 1))) *
              diagMatrix (sigmoidDerivVec (mathL2OStepSize M Y β W X₀ t))).transpose =
              diagMatrix (sigmoidDerivVec (mathL2OStepSize M Y β W X₀ t)) *
                diagMatrix (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ (t - 1))) *
                (stepTransitionProd M Y β W X₀ t T).transpose := by
            simp only [Matrix.transpose_mul, diagMatrix_transpose, Matrix.mul_assoc]
          rw [inner_row_mul_inner_eq, htrans]
  rw [hin_eq]; ring

private theorem inner_hybridTargetStep_asym_le {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L T : ℕ}
    (hL : 1 ≤ L) {M : Matrix (Fin b) (Fin d) ℝ} (Y : EuclideanSpace ℝ (Fin b))
    {β : ℝ} (hβ : IsBetaSmooth M β) (X₀ : EuclideanSpace ℝ (Fin d))
    (W : MathL2OWeights hiddenWidth L) (lambdaBar : ℕ → ℝ)
    (hlb : ∀ ℓ ∈ Finset.Icc 1 L, 0 < lambdaBar ℓ) {η resBound : ℝ} (hη : 0 ≤ η)
    (hW : ∀ m < L - 1, spectralNorm (W.hidden m) ≤ lambdaBar (m + 1))
    {c : Fin d → ℝ}
    (hc_mem : ∀ i : Fin d, c i ∈ Set.Icc
      (min (((mathL2OTrainStep M Y β T X₀ η W).output *
          mathL2OInnerOutput M Y β W X₀ (L - 1) T) 0 i)
        ((W.output * mathL2OInnerOutput M Y β W X₀ (L - 1) T) 0 i))
      (max (((mathL2OTrainStep M Y β T X₀ η W).output *
          mathL2OInnerOutput M Y β W X₀ (L - 1) T) 0 i)
        ((W.output * mathL2OInnerOutput M Y β W X₀ (L - 1) T) 0 i)))
    (hres : ‖Matrix.toEuclideanLin M (mathL2OIterate M Y β W X₀ T) - Y‖ ≤ resBound) :
    -(η / β ^ 2) * inner ℝ
        (Matrix.toEuclideanLin (mathL2OInnerOutput M Y β W X₀ (L - 1) T)
          (hadamard (WithLp.toLp 2 (fun i : Fin d ↦
              2 * Real.sigmoid (c i) * (1 - Real.sigmoid (c i))))
            (hadamard (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ (T - 1)))
              (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ T)))))
        (Matrix.toEuclideanLin (mathL2OInnerOutput M Y β W X₀ (L - 1) T)
          (hadamard (sigmoidDerivVec (mathL2OStepSize M Y β W X₀ T) -
              WithLp.toLp 2 (fun i : Fin d ↦
                2 * Real.sigmoid (c i) * (1 - Real.sigmoid (c i))))
            (hadamard (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ (T - 1)))
              (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ T))))) ≤
      asymErrorCoeff M Y β X₀ lambdaBar L T * resBound * η ^ 2 *
        mathL2OTrainingLoss M Y β T X₀ W := by
  set W' := mathL2OTrainStep M Y β T X₀ η W
  set X_T := mathL2OIterate M Y β W X₀ T
  set g_T := leastSquaresGrad M Y X_T
  set g_prev := leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ (T - 1))
  set G_T := mathL2OInnerOutput M Y β W X₀ (L - 1) T
  set resNorm := ‖Matrix.toEuclideanLin M X_T - Y‖
  set db : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (fun i : Fin d ↦ 2 * Real.sigmoid (c i) * (1 - Real.sigmoid (c i)))
  set da : EuclideanSpace ℝ (Fin d) := sigmoidDerivVec (mathL2OStepSize M Y β W X₀ T)
  set u := hadamard g_prev g_T
  have hlb_nn : ∀ ℓ ∈ Finset.Icc 1 L, 0 ≤ lambdaBar ℓ := fun ℓ hℓ ↦ (hlb ℓ hℓ).le
  have hth := thetaProd_pred_nonneg hlb_nn
  have hprod_pred := prod_range_eq_Icc (L - 1) lambdaBar
  have hGT_f : frobeniusNorm G_T ≤ repGradBound M Y β X₀ T * thetaProd lambdaBar (L - 1) := by
    rw [thetaProd_def, ← hprod_pred]
    exact frobeniusNorm_mathL2OInnerOutput_le Y hβ W X₀ lambdaBar (L - 1) T
      (fun s hs ↦ ⟨hlb_nn (s + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), hW s hs⟩)
  have hGT_s : spectralNorm G_T ≤ repGradBound M Y β X₀ T * thetaProd lambdaBar (L - 1) :=
    (spectralNorm_le_frobeniusNorm G_T).trans hGT_f
  have hdb_u : ‖Matrix.toEuclideanLin G_T (hadamard db u)‖ ≤
      (repGradBound M Y β X₀ T * thetaProd lambdaBar (L - 1)) * ((1 / 2 : ℝ) * ‖u‖) := by
    refine (norm_toEuclideanLin_le G_T _).trans (mul_le_mul hGT_s
      (norm_hadamard_le_of_abs_le db u (by norm_num) (fun i ↦ ?_)) (norm_nonneg _)
      (mul_nonneg (repGradBound_nonneg M Y hβ.beta_pos X₀ T) hth))
    change |2 * Real.sigmoid (c i) * (1 - Real.sigmoid (c i))| ≤ 1 / 2
    rw [abs_of_pos (by linarith [sigmoid_mul_one_sub_pos (c i)])]
    linarith [sigmoid_mul_one_sub_le_quarter (c i)]
  set K_d : ℝ := (1 / 4 : ℝ) * η * Real.sqrt β * (thetaProd lambdaBar (L - 1)) ^ 2 *
    repGradBound M Y β X₀ T * repSumLambda M Y β X₀ T * resBound
  have hgb := repGradBound_nonneg M Y hβ.beta_pos X₀ T
  have hsl := repSumLambda_nonneg M Y hβ.beta_pos X₀ T
  have hres_nn : 0 ≤ resBound := (norm_nonneg _).trans hres
  have hbp := hβ.beta_pos
  have hKd_nn : 0 ≤ K_d := by positivity
  have hdab_le : ∀ i : Fin d, |(da - db).ofLp i| ≤ K_d := by
    intro i
    have hda_eq : da.ofLp i = 2 * Real.sigmoid ((W.output * G_T) 0 i) *
        (1 - Real.sigmoid ((W.output * G_T) 0 i)) := by
      change (sigmoidDerivVec (mathL2OStepSize M Y β W X₀ T)).ofLp i = _
      rw [sigmoidDerivVec_ofLp_apply, mathL2OStepSize_def, nnStepSizeVec_ofLp_apply,
        ← mathL2OInnerOutput_def, twoSigmoid_mul_one_sub_half_eq]
    have hdiff_ab : |(da - db).ofLp i| ≤ (1 / 2 : ℝ) * |(W.output * G_T) 0 i - c i| := by
      change |da.ofLp i - db.ofLp i| ≤ _; rw [hda_eq]; exact abs_twoSigmoidDeriv_sub_le _ _
    have hcm : |(W.output * G_T) 0 i - c i| ≤
        |(W'.output * G_T) 0 i - (W.output * G_T) 0 i| := by
      have hm := hc_mem i; rw [Set.mem_Icc] at hm
      rcases le_total ((W'.output * G_T) 0 i) ((W.output * G_T) 0 i) with hle | hle
      · rw [min_eq_left hle, max_eq_right hle] at hm
        rw [abs_of_nonneg (sub_nonneg.mpr hm.2), abs_of_nonpos (sub_nonpos.mpr hle)]
        linarith
      · rw [min_eq_right hle, max_eq_left hle] at hm
        rw [abs_of_nonpos (sub_nonpos.mpr hm.1), abs_of_nonneg (sub_nonneg.mpr hle)]
        linarith
    have hWsub : spectralNorm (W'.output - W.output) ≤
        η * (Real.sqrt β * thetaProd lambdaBar (L - 1) * repSumLambda M Y β X₀ T / 2) *
          resBound := by
      rw [show W' = mathL2OTrainStep M Y β T X₀ η W from rfl, mathL2OTrainStep_output,
        sub_sub_cancel_left, spectralNorm_neg, spectralNorm_smul, abs_of_nonneg hη]
      have hg := spectralNorm_lastLayerGrad_le hL Y hβ W X₀ lambdaBar T hlb hW
      have hL_ne : lambdaBar L ≠ 0 := (hlb L (Finset.mem_Icc.mpr ⟨hL, le_rfl⟩)).ne'
      have hth_eq : Real.sqrt β * thetaProd lambdaBar L * repSumLambda M Y β X₀ T /
          (2 * lambdaBar L) =
          Real.sqrt β * thetaProd lambdaBar (L - 1) * repSumLambda M Y β X₀ T / 2 := by
        rw [thetaProd_eq_mul_last hL]; field_simp
      rw [hth_eq] at hg
      exact (mul_le_mul_of_nonneg_left (hg.trans (mul_le_mul_of_nonneg_left hres
        (by positivity))) hη).trans_eq (by ring)
    have hWG_le : |(W'.output * G_T) 0 i - (W.output * G_T) 0 i| ≤
        (1 / 2 : ℝ) * η * Real.sqrt β * (thetaProd lambdaBar (L - 1)) ^ 2 *
          repGradBound M Y β X₀ T * repSumLambda M Y β X₀ T * resBound := by
      rw [← Matrix.sub_apply, ← Matrix.sub_mul]
      exact ((abs_entry_le_frobeniusNorm _ 0 i).trans (frobeniusNorm_mul_le _ _)).trans
        ((mul_le_mul hWsub hGT_f (frobeniusNorm_nonneg _) (by positivity)).trans_eq (by ring))
    exact hdiff_ab.trans ((mul_le_mul_of_nonneg_left (hcm.trans hWG_le) (by norm_num)).trans_eq
      (by simp only [K_d]; ring))
  have hdab_u : ‖Matrix.toEuclideanLin G_T (hadamard (da - db) u)‖ ≤
      (repGradBound M Y β X₀ T * thetaProd lambdaBar (L - 1)) * (K_d * ‖u‖) :=
    (norm_toEuclideanLin_le G_T _).trans (mul_le_mul hGT_s
      (norm_hadamard_le_of_abs_le (da - db) u hKd_nn hdab_le) (norm_nonneg _) (by positivity))
  have hg_prev : ‖g_prev‖ ≤ β * repPhiStep M Y β X₀ T := by
    have hβ_ne := hβ.beta_pos.ne'
    calc ‖g_prev‖ ≤ β * ‖mathL2OIterate M Y β W X₀ (T - 1)‖ +
          ‖Matrix.toEuclideanLin M.transpose Y‖ := hβ.norm_grad_le Y _
      _ ≤ β * repXBound M Y β X₀ (T - 1) + ‖Matrix.toEuclideanLin M.transpose Y‖ :=
          add_le_add (mul_le_mul_of_nonneg_left (norm_mathL2OIterate_le Y hβ W X₀ (T - 1))
            hβ.beta_pos.le) le_rfl
      _ = β * repPhiStep M Y β X₀ T := by rw [repPhiStep_def]; field_simp
  have hgT_le : ‖g_T‖ ≤ Real.sqrt β * resNorm := by
    rw [show g_T = leastSquaresGrad M Y X_T from rfl, leastSquaresGrad_def]
    exact (norm_toEuclideanLin_le _ _).trans
      (mul_le_mul_of_nonneg_right hβ.spectralNorm_transpose_le_sqrt (norm_nonneg _))
  have hu_le : ‖u‖ ≤ (β * repPhiStep M Y β X₀ T) * (Real.sqrt β * resNorm) :=
    (norm_hadamard_le_of_abs_le g_prev g_T (mul_nonneg hβ.beta_pos.le
      (repPhiStep_nonneg M Y hβ.beta_pos X₀ T)) (fun i ↦ (abs_ofLp_le_norm g_prev i).trans
      hg_prev)).trans (mul_le_mul_of_nonneg_left hgT_le (mul_nonneg hβ.beta_pos.le
      (repPhiStep_nonneg M Y hβ.beta_pos X₀ T)))
  have hu_sq_bd : ‖u‖ ^ 2 ≤ 2 * β ^ 3 * (repPhiStep M Y β X₀ T) ^ 2 *
      mathL2OTrainingLoss M Y β T X₀ W := by
    refine (pow_le_pow_left₀ (norm_nonneg u) hu_le 2).trans_eq ?_
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hβ.beta_pos.le, mathL2OTrainingLoss_def,
      leastSquaresObj_def]
    ring
  have hin_cs : -(η / β ^ 2) * inner ℝ (Matrix.toEuclideanLin G_T (hadamard db u))
        (Matrix.toEuclideanLin G_T (hadamard (da - db) u)) ≤
      (η / β ^ 2) * (‖Matrix.toEuclideanLin G_T (hadamard db u)‖ *
        ‖Matrix.toEuclideanLin G_T (hadamard (da - db) u)‖) := by
    have h1 := neg_le_abs (inner ℝ (Matrix.toEuclideanLin G_T (hadamard db u))
      (Matrix.toEuclideanLin G_T (hadamard (da - db) u)))
    have h2 := abs_real_inner_le_norm (Matrix.toEuclideanLin G_T (hadamard db u))
      (Matrix.toEuclideanLin G_T (hadamard (da - db) u))
    have h3 : 0 ≤ η / β ^ 2 := div_nonneg hη (sq_nonneg β)
    nlinarith
  have hβ_ne : β ≠ 0 := hβ.beta_pos.ne'
  refine hin_cs.trans ?_
  calc (η / β ^ 2) * (‖Matrix.toEuclideanLin G_T (hadamard db u)‖ *
        ‖Matrix.toEuclideanLin G_T (hadamard (da - db) u)‖)
      ≤ (η / β ^ 2) * (1 / 2 : ℝ) * (repGradBound M Y β X₀ T * thetaProd lambdaBar (L - 1)) ^ 2 *
          K_d * ‖u‖ ^ 2 :=
        (mul_le_mul_of_nonneg_left (mul_le_mul hdb_u hdab_u (norm_nonneg _) (by positivity))
          (div_nonneg hη (sq_nonneg β))).trans_eq (by ring)
    _ ≤ (η / β ^ 2) * (1 / 2 : ℝ) * (repGradBound M Y β X₀ T * thetaProd lambdaBar (L - 1)) ^ 2 *
          K_d * (2 * β ^ 3 * (repPhiStep M Y β X₀ T) ^ 2 * mathL2OTrainingLoss M Y β T X₀ W) :=
        mul_le_mul_of_nonneg_left hu_sq_bd (by positivity)
    _ = _ := by dsimp only [K_d]; rw [asymErrorCoeff_def, repLambdaStep_def]; field_simp

private theorem inner_hybridTargetStep_lt_T_le {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L T : ℕ}
    {M : Matrix (Fin b) (Fin d) ℝ} (Y : EuclideanSpace ℝ (Fin b)) {β : ℝ} (hβ : IsBetaSmooth M β)
    (X₀ : EuclideanSpace ℝ (Fin d)) (W : MathL2OWeights hiddenWidth L) (lambdaBar : ℕ → ℝ)
    (hlb : ∀ ℓ ∈ Finset.Icc 1 L, 0 < lambdaBar ℓ) {η : ℝ} (hη : 0 ≤ η)
    (hW : ∀ m < L - 1, spectralNorm (W.hidden m) ≤ lambdaBar (m + 1)) {c : Fin d → ℝ} :
    -(η / β ^ 2) * ∑ t ∈ Finset.Icc 1 (T - 1),
        inner ℝ (Matrix.toEuclideanLin (mathL2OInnerOutput M Y β W X₀ (L - 1) T)
            (hadamard (WithLp.toLp 2 (fun i : Fin d ↦
                2 * Real.sigmoid (c i) * (1 - Real.sigmoid (c i))))
              (hadamard (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ (T - 1)))
                (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ T)))))
          (Matrix.toEuclideanLin (mathL2OInnerOutput M Y β W X₀ (L - 1) t)
            (Matrix.toEuclideanLin
              (diagMatrix (sigmoidDerivVec (mathL2OStepSize M Y β W X₀ t)) *
                diagMatrix (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ (t - 1))) *
                (stepTransitionProd M Y β W X₀ t T).transpose)
              (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ T)))) ≤
      ((β / 2) * (thetaProd lambdaBar (L - 1)) ^ 2 * repLambdaStep M Y β X₀ T *
        repSumLambdaPred M Y β X₀ T * η) * mathL2OTrainingLoss M Y β T X₀ W := by
  set X_T := mathL2OIterate M Y β W X₀ T
  set g_T := leastSquaresGrad M Y X_T
  set g_prev := leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ (T - 1))
  set G_T := mathL2OInnerOutput M Y β W X₀ (L - 1) T
  set resNorm := ‖Matrix.toEuclideanLin M X_T - Y‖
  set db : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (fun i : Fin d ↦ 2 * Real.sigmoid (c i) * (1 - Real.sigmoid (c i)))
  set u := hadamard g_prev g_T
  have hlb_nn : ∀ ℓ ∈ Finset.Icc 1 L, 0 ≤ lambdaBar ℓ := fun ℓ hℓ ↦ (hlb ℓ hℓ).le
  have hth := thetaProd_pred_nonneg hlb_nn
  have hprod_pred := prod_range_eq_Icc (L - 1) lambdaBar
  have hG_bound : ∀ t : ℕ, spectralNorm (mathL2OInnerOutput M Y β W X₀ (L - 1) t) ≤
      repGradBound M Y β X₀ t * thetaProd lambdaBar (L - 1) := fun t ↦
    (spectralNorm_le_frobeniusNorm _).trans (by
      rw [thetaProd_def, ← hprod_pred]
      exact frobeniusNorm_mathL2OInnerOutput_le Y hβ W X₀ lambdaBar (L - 1) t
        (fun s hs ↦ ⟨hlb_nn (s + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), hW s hs⟩))
  have hgrad_le : ∀ t : ℕ,
      ‖leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ (t - 1))‖ ≤
        β * repPhiStep M Y β X₀ t := fun t ↦ by
    have hβ_ne := hβ.beta_pos.ne'
    calc _ ≤ β * ‖mathL2OIterate M Y β W X₀ (t - 1)‖ + ‖Matrix.toEuclideanLin M.transpose Y‖ :=
          hβ.norm_grad_le Y _
      _ ≤ β * repXBound M Y β X₀ (t - 1) + ‖Matrix.toEuclideanLin M.transpose Y‖ :=
          add_le_add (mul_le_mul_of_nonneg_left (norm_mathL2OIterate_le Y hβ W X₀ (t - 1))
            hβ.beta_pos.le) le_rfl
      _ = β * repPhiStep M Y β X₀ t := by rw [repPhiStep_def]; field_simp
  have hgT_le : ‖g_T‖ ≤ Real.sqrt β * resNorm := by
    rw [show g_T = leastSquaresGrad M Y X_T from rfl, leastSquaresGrad_def]
    exact (norm_toEuclideanLin_le _ _).trans
      (mul_le_mul_of_nonneg_right hβ.spectralNorm_transpose_le_sqrt (norm_nonneg _))
  have hu_le : ‖u‖ ≤ (β * repPhiStep M Y β X₀ T) * (Real.sqrt β * resNorm) :=
    (norm_hadamard_le_of_abs_le g_prev g_T (mul_nonneg hβ.beta_pos.le
      (repPhiStep_nonneg M Y hβ.beta_pos X₀ T)) (fun i ↦ (abs_ofLp_le_norm g_prev i).trans
      (hgrad_le T))).trans (mul_le_mul_of_nonneg_left hgT_le (mul_nonneg hβ.beta_pos.le
      (repPhiStep_nonneg M Y hβ.beta_pos X₀ T)))
  have hleft : ‖Matrix.toEuclideanLin G_T (hadamard db u)‖ ≤
      (1 / 2 : ℝ) * β * Real.sqrt β * thetaProd lambdaBar (L - 1) *
        repLambdaStep M Y β X₀ T * resNorm := by
    have h1 : ‖Matrix.toEuclideanLin G_T (hadamard db u)‖ ≤
        (repGradBound M Y β X₀ T * thetaProd lambdaBar (L - 1)) * ((1 / 2 : ℝ) * ‖u‖) :=
      (norm_toEuclideanLin_le G_T _).trans (mul_le_mul (hG_bound T)
        (norm_hadamard_le_of_abs_le db u (by norm_num) (fun i ↦ by
          change |2 * Real.sigmoid (c i) * (1 - Real.sigmoid (c i))| ≤ 1 / 2
          rw [abs_of_pos (by linarith [sigmoid_mul_one_sub_pos (c i)])]
          linarith [sigmoid_mul_one_sub_le_quarter (c i)]))
        (norm_nonneg _) (mul_nonneg (repGradBound_nonneg M Y hβ.beta_pos X₀ T) hth))
    have hgb := repGradBound_nonneg M Y hβ.beta_pos X₀ T
    refine (h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_le (by norm_num))
      (by positivity))).trans_eq ?_
    rw [repLambdaStep_def]; ring
  have hterm : ∀ t ∈ Finset.Icc 1 (T - 1),
      |inner ℝ (Matrix.toEuclideanLin G_T (hadamard db u))
          (Matrix.toEuclideanLin (mathL2OInnerOutput M Y β W X₀ (L - 1) t)
            (Matrix.toEuclideanLin
              (diagMatrix (sigmoidDerivVec (mathL2OStepSize M Y β W X₀ t)) *
                diagMatrix (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ (t - 1))) *
                (stepTransitionProd M Y β W X₀ t T).transpose) g_T))| ≤
        (β ^ 3 / 4) * (thetaProd lambdaBar (L - 1)) ^ 2 * repLambdaStep M Y β X₀ T *
          ((Real.sqrt 2) ^ (T - t) * repLambdaStep M Y β X₀ t) * resNorm ^ 2 := by
    intro t _
    have hsig : spectralNorm (diagMatrix (sigmoidDerivVec (mathL2OStepSize M Y β W X₀ t))) ≤
        1 / 2 := by
      refine spectralNorm_diagMatrix_le _ (by norm_num) (fun i ↦ ?_)
      rw [sigmoidDerivVec_ofLp_apply, mathL2OStepSize_def, nnStepSizeVec_ofLp_apply]
      exact twoSigmoid_mul_one_sub_half_le_half _
    have hgt_diag : spectralNorm (diagMatrix
        (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ (t - 1)))) ≤
        β * repPhiStep M Y β X₀ t :=
      spectralNorm_diagMatrix_le _
        (mul_nonneg hβ.beta_pos.le (repPhiStep_nonneg M Y hβ.beta_pos X₀ t))
        (fun i ↦ (abs_ofLp_le_norm _ i).trans (hgrad_le t))
    have htr : spectralNorm (stepTransitionProd M Y β W X₀ t T).transpose ≤
        (Real.sqrt 2) ^ (T - t) := by
      rw [spectralNorm_transpose]; exact spectralNorm_stepTransitionProd_le M Y hβ W X₀ t T
    have hβ_pos := hβ.beta_pos
    have hphi_t := repPhiStep_nonneg M Y hβ.beta_pos X₀ t
    have hvt : ‖Matrix.toEuclideanLin (diagMatrix (sigmoidDerivVec (mathL2OStepSize M Y β W X₀ t)) *
          diagMatrix (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ (t - 1))) *
          (stepTransitionProd M Y β W X₀ t T).transpose) g_T‖ ≤
        (1 / 2 : ℝ) * (β * repPhiStep M Y β X₀ t) * (Real.sqrt 2) ^ (T - t) *
          (Real.sqrt β * resNorm) :=
      (norm_toEuclideanLin_le _ g_T).trans (mul_le_mul ((spectralNorm_mul_le _ _).trans
        (mul_le_mul ((spectralNorm_mul_le _ _).trans (mul_le_mul hsig hgt_diag
          (spectralNorm_nonneg _) (by norm_num))) htr (spectralNorm_nonneg _) (by positivity)))
        hgT_le (norm_nonneg _) (by positivity))
    have hgb_t := repGradBound_nonneg M Y hβ.beta_pos X₀ t
    have hright : ‖Matrix.toEuclideanLin (mathL2OInnerOutput M Y β W X₀ (L - 1) t) _‖ ≤
        (1 / 2 : ℝ) * β * Real.sqrt β * thetaProd lambdaBar (L - 1) *
          ((Real.sqrt 2) ^ (T - t) * repLambdaStep M Y β X₀ t) * resNorm :=
      ((norm_toEuclideanLin_le _ _).trans (mul_le_mul (hG_bound t) hvt (norm_nonneg _)
        (by positivity))).trans_eq (by rw [repLambdaStep_def]; ring)
    have hlT := repLambdaStep_nonneg M Y hβ.beta_pos X₀ T
    have hlt := repLambdaStep_nonneg M Y hβ.beta_pos X₀ t
    have hsq_b : Real.sqrt β * Real.sqrt β = β := Real.mul_self_sqrt hβ.beta_pos.le
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc _ ≤ ((1 / 2 : ℝ) * β * Real.sqrt β * thetaProd lambdaBar (L - 1) *
            repLambdaStep M Y β X₀ T * resNorm) * ((1 / 2 : ℝ) * β * Real.sqrt β *
            thetaProd lambdaBar (L - 1) * ((Real.sqrt 2) ^ (T - t) * repLambdaStep M Y β X₀ t) *
            resNorm) := mul_le_mul hleft hright (norm_nonneg _) (by positivity)
      _ = (β ^ 2 * (Real.sqrt β * Real.sqrt β) / 4) * (thetaProd lambdaBar (L - 1)) ^ 2 *
            repLambdaStep M Y β X₀ T * ((Real.sqrt 2) ^ (T - t) * repLambdaStep M Y β X₀ t) *
            resNorm ^ 2 := by ring
      _ ≤ _ := by rw [hsq_b]; ring_nf; exact le_rfl
  have hsum_le : -(∑ t ∈ Finset.Icc 1 (T - 1), _) ≤
      ∑ t ∈ Finset.Icc 1 (T - 1), ((β ^ 3 / 4) * (thetaProd lambdaBar (L - 1)) ^ 2 *
        repLambdaStep M Y β X₀ T * ((Real.sqrt 2) ^ (T - t) * repLambdaStep M Y β X₀ t) *
        resNorm ^ 2) :=
    (neg_le_abs _).trans ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm))
  have hβ_ne : β ≠ 0 := hβ.beta_pos.ne'
  refine ((mul_le_mul_of_nonneg_left hsum_le (div_nonneg hη (sq_nonneg β))).trans_eq'
    (by ring)).trans_eq ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← repSumLambdaPred_def, mathL2OTrainingLoss_def,
    leastSquaresObj_def]
  field_simp; ring

/-- Repaired second split of the second bounding target (`lemma:bounding_target2_splited2_wponly`).
-/
theorem inner_hybridTargetStep_sub_le {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L T : ℕ}
    (hL : 1 ≤ L) (hT : 1 ≤ T) {M : Matrix (Fin b) (Fin d) ℝ} (Y : EuclideanSpace ℝ (Fin b))
    {β β₀ : ℝ} (hβ : IsBetaSmooth M β) (hRank : HasFullRowRank M β₀)
    (X₀ : EuclideanSpace ℝ (Fin d)) (W : MathL2OWeights hiddenWidth L)
    (lambdaBar : ℕ → ℝ) (hlb : ∀ ℓ ∈ Finset.Icc 1 L, 0 < lambdaBar ℓ)
    {η α_k γ_k resBound : ℝ} (hη : 0 ≤ η)
    (hW : (∀ m < L - 1, spectralNorm (W.hidden m) ≤ lambdaBar (m + 1)) ∧
      spectralNorm W.output ≤ lambdaBar L)
    (hW' : spectralNorm (mathL2OTrainStep M Y β T X₀ η W).output ≤ lambdaBar L)
    (hα_nn : 0 ≤ α_k)
    (hα : α_k ≤ (mathL2OInnerOutput M Y β W X₀ (L - 1) T).minSingularValue)
    (hγ_nn : 0 ≤ γ_k)
    (hγ : γ_k ≤ minCoordAbs (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ (T - 1))))
    (hres : ‖Matrix.toEuclideanLin M (mathL2OIterate M Y β W X₀ T) - Y‖ ≤ resBound) :
    inner ℝ (Matrix.toEuclideanLin M
        (hybridTargetStep M Y β T X₀ (mathL2OTrainStep M Y β T X₀ η W) W) -
        Matrix.toEuclideanLin M (mathL2OIterate M Y β W X₀ T))
        (Matrix.toEuclideanLin M (mathL2OIterate M Y β W X₀ T) - Y) ≤
      (-8 * (β₀ / β ^ 2) * (repDelta4 M Y β X₀ lambdaBar L T) ^ 2 * α_k ^ 2 * γ_k ^ 2 * η +
        asymErrorCoeff M Y β X₀ lambdaBar L T * resBound * η ^ 2 +
        (β / 2) * (thetaProd lambdaBar (L - 1)) ^ 2 * repLambdaStep M Y β X₀ T *
          repSumLambdaPred M Y β X₀ T * η) *
        mathL2OTrainingLoss M Y β T X₀ W := by
  set W' := mathL2OTrainStep M Y β T X₀ η W
  set g_T := leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ T)
  set g_prev := leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ (T - 1))
  set G_T := mathL2OInnerOutput M Y β W X₀ (L - 1) T
  obtain ⟨c, hc_mem, heq⟩ := inner_hybridTargetStep_sub_eq_sum hT Y β X₀ W η
  rw [heq]
  set db : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (fun i : Fin d ↦ 2 * Real.sigmoid (c i) * (1 - Real.sigmoid (c i)))
  set da : EuclideanSpace ℝ (Fin d) := sigmoidDerivVec (mathL2OStepSize M Y β W X₀ T)
  set u := hadamard g_prev g_T
  have hlb_nn : ∀ ℓ ∈ Finset.Icc 1 L, 0 ≤ lambdaBar ℓ := fun ℓ hℓ ↦ (hlb ℓ hℓ).le
  have hdb_ge : ∀ i : Fin d, 2 * repDelta4 M Y β X₀ lambdaBar L T ≤ db.ofLp i := by
    intro i
    refine twoSigmoidDeriv_mvt_lower_bound M Y β X₀ lambdaBar L T ?_
    have hc1 := abs_output_mul_innerOutput_le hL Y hβ W' W X₀ lambdaBar T hlb_nn hW' hW.1 i
    have hc2 := abs_output_mul_innerOutput_le hL Y hβ W W X₀ lambdaBar T hlb_nn hW.2 hW.1 i
    have hm := hc_mem i; rw [Set.mem_Icc] at hm
    rcases le_total ((W'.output * G_T) 0 i) ((W.output * G_T) 0 i) with hle | hle
    · rw [min_eq_left hle, max_eq_right hle] at hm
      exact abs_le.mpr ⟨by linarith [(abs_le.mp hc1).1], by linarith [(abs_le.mp hc2).2]⟩
    · rw [min_eq_right hle, max_eq_left hle] at hm
      exact abs_le.mpr ⟨by linarith [(abs_le.mp hc2).1], by linarith [(abs_le.mp hc1).2]⟩
  let term : ℕ → ℝ := fun s ↦
    inner ℝ (Matrix.toEuclideanLin G_T (hadamard db u))
      (Matrix.toEuclideanLin (mathL2OInnerOutput M Y β W X₀ (L - 1) s)
        (Matrix.toEuclideanLin
          (diagMatrix (sigmoidDerivVec (mathL2OStepSize M Y β W X₀ s)) *
            diagMatrix (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ (s - 1))) *
            (stepTransitionProd M Y β W X₀ s T).transpose) g_T))
  have hsum_split : ∑ s ∈ Finset.Icc 1 T, term s =
      (∑ s ∈ Finset.Icc 1 (T - 1), term s) +
        inner ℝ (Matrix.toEuclideanLin G_T (hadamard db u))
          (Matrix.toEuclideanLin G_T (hadamard da u)) := by
    rcases Nat.exists_eq_add_of_le' hT with ⟨t, ht⟩
    have hsplit_sum := Finset.sum_Icc_succ_top (by omega : 1 ≤ t + 1) (f := term)
    rw [← ht] at hsplit_sum
    have hteq : t = T - 1 := by omega
    rw [hsplit_sum, hteq]
    congr 1
    dsimp only [term]
    rw [stepTransitionProd_self, Matrix.transpose_one, Matrix.mul_one, toEuclideanLin_mul_apply,
      toEuclideanLin_diagMatrix_eq_hadamard, toEuclideanLin_diagMatrix_eq_hadamard]
  have hda_split : hadamard da u = hadamard db u + hadamard (da - db) u := by
    ext i; simp [hadamard_ofLp_apply]; ring
  have hT_split : -(η / β ^ 2) * inner ℝ (Matrix.toEuclideanLin G_T (hadamard db u))
      (Matrix.toEuclideanLin G_T (hadamard da u)) =
      -(η / β ^ 2) * ‖Matrix.toEuclideanLin G_T (hadamard db u)‖ ^ 2 -
        (η / β ^ 2) * inner ℝ (Matrix.toEuclideanLin G_T (hadamard db u))
          (Matrix.toEuclideanLin G_T (hadamard (da - db) u)) := by
    rw [hda_split, map_add, inner_add_right, real_inner_self_eq_norm_sq]; ring
  have hsymm_bd : -(η / β ^ 2) * ‖Matrix.toEuclideanLin G_T (hadamard db u)‖ ^ 2 ≤
      (-8 * (β₀ / β ^ 2) * (repDelta4 M Y β X₀ lambdaBar L T) ^ 2 * α_k ^ 2 * γ_k ^ 2 * η) *
        mathL2OTrainingLoss M Y β T X₀ W := by
    have hcor := coro_over_para_lower_bound hRank X₀ W lambdaBar G_T db g_prev hα_nn hα hγ_nn hγ
      hdb_ge
    change _ ≤ (1 / β ^ 2) * ‖Matrix.toEuclideanLin G_T (hadamard db u)‖ ^ 2 at hcor
    have hmul := mul_le_mul_of_nonneg_left hcor hη
    calc -(η / β ^ 2) * ‖Matrix.toEuclideanLin G_T (hadamard db u)‖ ^ 2
        = -(η * (1 / β ^ 2 * ‖Matrix.toEuclideanLin G_T (hadamard db u)‖ ^ 2)) := by ring
      _ ≤ -(η * (8 * (β₀ / β ^ 2) * (repDelta4 M Y β X₀ lambdaBar L T) ^ 2 *
            α_k ^ 2 * γ_k ^ 2 * mathL2OTrainingLoss M Y β T X₀ W)) := neg_le_neg hmul
      _ = _ := by ring
  have hasym_bd := inner_hybridTargetStep_asym_le hL Y hβ X₀ W lambdaBar hlb hη hW.1 hc_mem hres
  have hlt_bd := inner_hybridTargetStep_lt_T_le (T := T) Y hβ X₀ W lambdaBar hlb hη hW.1 (c := c)
  change -(η / β ^ 2) * inner ℝ (Matrix.toEuclideanLin G_T (hadamard db u))
    (Matrix.toEuclideanLin G_T (hadamard (da - db) u)) ≤ _ at hasym_bd
  change -(η / β ^ 2) * ∑ s ∈ Finset.Icc 1 (T - 1), term s ≤ _ at hlt_bd
  change -(η / β ^ 2) * ∑ s ∈ Finset.Icc 1 T, term s ≤ _
  rw [hsum_split, mul_add]
  calc -(η / β ^ 2) * ∑ s ∈ Finset.Icc 1 (T - 1), term s +
        -(η / β ^ 2) * inner ℝ (Matrix.toEuclideanLin G_T (hadamard db u))
          (Matrix.toEuclideanLin G_T (hadamard da u))
      = -(η / β ^ 2) * ∑ s ∈ Finset.Icc 1 (T - 1), term s +
        (-(η / β ^ 2) * ‖Matrix.toEuclideanLin G_T (hadamard db u)‖ ^ 2 +
          -(η / β ^ 2) * inner ℝ (Matrix.toEuclideanLin G_T (hadamard db u))
            (Matrix.toEuclideanLin G_T (hadamard (da - db) u))) := by
          rw [hT_split]; ring
    _ ≤ _ := (add_le_add hlt_bd (add_le_add hsymm_bd hasym_bd)).trans_eq (by ring)

end Papers.arxiv_2501_18092
