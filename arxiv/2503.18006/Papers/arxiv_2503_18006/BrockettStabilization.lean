module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Zuyev, Victoria Grushkovskaya,
   "On classical solutions in the stabilization problem for nonholonomic control systems with
   time-varying feedback laws", arXiv:2503.18006 (v1), https://arxiv.org/abs/2503.18006, DOI:
   https://doi.org/10.1109/CDC57313.2025.11312233. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_18006.BrockettWeighted
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FinCases

/-!
# Unconditional Asymptotic Stabilization of the 10-State Brockett Integrator at `p = 3`

Applies the weighted Chen–Fliess expansion `closedLoop_chenFliess_eps_equiv` with diagonal scaling
`T_λ` (`λ = G(x⁰)^{1/4}`) to prove Theorem 1's remainder dominance condition `iii)` (`hrem`)
unconditionally for `brockettWeightedLyapunov` on `D' = Metric.closedBall 0 (1 / 2)`, and combines
this with `exists_global_classicalSolution_closedLoop` (`PicardLindelof.lean`) to prove
`brockett_p3_stabilization_of_gain` and the unconditional Section 3 stabilization corollary
`brockett_stabilization_corollary`.
-/

@[expose] public section

open Set Filter Topology

namespace Papers.arxiv_2503_18006

/-! ### 1. Diagonal Scaling Equivalence `T_λ` and Weighted Directional Derivative Bounds -/

private def IsWeightedBounded (μ K : ℝ) (v : EuclideanSpace ℝ (Fin 10)) : Prop :=
  (∀ j : Fin 10, j.1 < 4 → |v j| ≤ K * μ) ∧
  (∀ r : Fin 10, 4 ≤ r.1 → |v r| ≤ K * μ ^ 2)

private noncomputable def scaleCLM (c₁ c₂ : ℝ) :
    EuclideanSpace ℝ (Fin 10) →L[ℝ] EuclideanSpace ℝ (Fin 10) :=
  ∑ i : Fin 10,
    ((if i.1 < 4 then c₁ else c₂) •
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 10) →L[ℝ] ℝ)).smulRight
      (EuclideanSpace.single i 1)

private lemma scaleCLM_apply (c₁ c₂ : ℝ) (v : EuclideanSpace ℝ (Fin 10)) (j : Fin 10) :
    scaleCLM c₁ c₂ v j = (if j.1 < 4 then c₁ else c₂) * v j := by
  fin_cases j <;> simp [scaleCLM, sum_fin10]

private noncomputable def weightedScaleEquiv {lam : ℝ} (hlam : 0 < lam) :
    EuclideanSpace ℝ (Fin 10) ≃L[ℝ] EuclideanSpace ℝ (Fin 10) :=
  { toLinearEquiv :=
      { toFun := scaleCLM lam⁻¹ (lam ^ 2)⁻¹
        map_add' := (scaleCLM _ _).map_add
        map_smul' := (scaleCLM _ _).map_smul
        invFun := scaleCLM lam (lam ^ 2)
        left_inv := fun v ↦ by
          ext j; rw [scaleCLM_apply, scaleCLM_apply]
          split_ifs <;> field_simp [hlam.ne']
        right_inv := fun v ↦ by
          ext j; rw [scaleCLM_apply, scaleCLM_apply]
          split_ifs <;> field_simp [hlam.ne'] }
    continuous_toFun := (scaleCLM _ _).continuous
    continuous_invFun := (scaleCLM _ _).continuous }

private lemma weightedScaleEquiv_apply {lam : ℝ} (hlam : 0 < lam)
    (v : EuclideanSpace ℝ (Fin 10)) (j : Fin 10) :
    weightedScaleEquiv hlam v j = (if j.1 < 4 then lam⁻¹ else (lam ^ 2)⁻¹) * v j :=
  scaleCLM_apply _ _ v j

private lemma norm_weightedScaleEquiv_le {lam μ M K : ℝ} (hlam : 0 < lam) (hμ_nn : 0 ≤ μ)
    (hM : 1 ≤ M) (hK : 0 ≤ K) (hμ : μ ≤ M * lam) {v : EuclideanSpace ℝ (Fin 10)}
    (hv : IsWeightedBounded μ K v) :
    ‖weightedScaleEquiv hlam v‖ ≤ 10 * (K * M ^ 2) := by
  have hcoord : ∀ j : Fin 10, |weightedScaleEquiv hlam v j| ≤ K * M ^ 2 := fun j ↦ by
    rw [weightedScaleEquiv_apply hlam, abs_mul]
    by_cases hj : j.1 < 4
    · simp only [hj, ↓reduceIte, abs_of_pos (inv_pos.mpr hlam)]
      calc lam⁻¹ * |v j| ≤ lam⁻¹ * (K * (M * lam)) :=
            mul_le_mul_of_nonneg_left ((hv.1 j hj).trans (mul_le_mul_of_nonneg_left hμ hK))
              (inv_pos.mpr hlam).le
        _ = K * M := by field_simp [hlam.ne']
        _ ≤ K * M ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hK
    · have hr : 4 ≤ j.1 := Nat.le_of_not_lt hj
      have hlam2 : 0 < lam ^ 2 := sq_pos_of_pos hlam
      simp only [hj, ↓reduceIte, abs_of_pos (inv_pos.mpr hlam2)]
      have hμ2 : μ ^ 2 ≤ M ^ 2 * lam ^ 2 :=
        (pow_le_pow_left₀ hμ_nn hμ 2).trans_eq (mul_pow M lam 2)
      calc (lam ^ 2)⁻¹ * |v j| ≤ (lam ^ 2)⁻¹ * (K * (M ^ 2 * lam ^ 2)) :=
            mul_le_mul_of_nonneg_left ((hv.2 j hr).trans (mul_le_mul_of_nonneg_left hμ2 hK))
              (inv_pos.mpr hlam2).le
        _ = K * M ^ 2 := by field_simp [hlam2.ne']
  rw [EuclideanSpace.norm_eq]
  have hsq : ∑ i : Fin 10, ‖weightedScaleEquiv hlam v i‖ ^ 2 ≤ (10 * (K * M ^ 2)) ^ 2 := by
    rw [sum_fin10]
    have hcsq : ∀ i : Fin 10, ‖weightedScaleEquiv hlam v i‖ ^ 2 ≤ (K * M ^ 2) ^ 2 := fun i ↦ by
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
    have := hcsq 0; have := hcsq 1; have := hcsq 2; have := hcsq 3; have := hcsq 4
    have := hcsq 5; have := hcsq 6; have := hcsq 7; have := hcsq 8; have := hcsq 9
    nlinarith [sq_nonneg (K * M ^ 2)]
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))

private lemma isWeightedBounded_of_norm_weightedScaleEquiv_le {lam C : ℝ} (hlam : 0 < lam)
    {R : EuclideanSpace ℝ (Fin 10)} (hR : ‖weightedScaleEquiv hlam R‖ ≤ C) :
    IsWeightedBounded lam C R := by
  refine ⟨fun j hj ↦ ?_, fun r hr ↦ ?_⟩
  · have hc := (PiLp.norm_apply_le (weightedScaleEquiv hlam R) j).trans hR
    simp only [weightedScaleEquiv_apply hlam, hj, ↓reduceIte, Real.norm_eq_abs, abs_mul,
      abs_of_pos (inv_pos.mpr hlam)] at hc
    exact ((inv_mul_le_iff₀ hlam).mp hc).trans_eq (mul_comm _ _)
  · have hc := (PiLp.norm_apply_le (weightedScaleEquiv hlam R) r).trans hR
    have hnot : ¬ r.1 < 4 := Nat.not_lt.mpr hr
    have hlam2 : 0 < lam ^ 2 := sq_pos_of_pos hlam
    simp only [weightedScaleEquiv_apply hlam, hnot, ↓reduceIte, Real.norm_eq_abs, abs_mul,
      abs_of_pos (inv_pos.mpr hlam2)] at hc
    exact ((inv_mul_le_iff₀ hlam2).mp hc).trans_eq (mul_comm _ _)

private def IsScalarAmp (φ φ' φ'' : ℝ → ℝ) : Prop :=
  (∀ t, HasDerivAt φ (φ' t) t) ∧
  (∀ t, HasDerivAt φ' (φ'' t) t) ∧
  (∀ t, |φ t| ≤ |t| ^ (5 / 2 : ℝ)) ∧
  (∀ t, |t| ≤ 1 → |φ' t| ≤ 5 / 2) ∧
  (∀ t, |t| ≤ 1 → |φ'' t| ≤ 15 / 4)

private lemma exists_scalarAmp_of_brockettVI {I : Fin 4 × Fin 4} (hI : I ∈ brockettPairs)
    (k : Fin 4) : ∃ φ φ' φ'' : ℝ → ℝ,
      brockettVI 3 I k = (fun y ↦ φ (y (brockettTargetIdx I))) ∧ IsScalarAmp φ φ' φ'' := by
  have hrt2 : 1 / Real.sqrt 2 ≤ 1 := by
    rw [div_le_one (Real.sqrt_pos.mpr zero_lt_two), ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt one_le_two
  have hsign : ∀ u : ℝ, |Real.sign u| ≤ 1 := fun u ↦ by
    rcases lt_trichotomy u 0 with h | rfl | h <;> simp [Real.sign_of_neg, Real.sign_of_pos, *]
  by_cases hk1 : k = I.1
  · subst hk1
    refine ⟨fun t ↦ (1 / Real.sqrt 2) * |t| ^ (5 / 2 : ℝ),
      fun t ↦ (1 / Real.sqrt 2) * ((5 / 2 : ℝ) * Real.sign t * |t| ^ (3 / 2 : ℝ)),
      fun t ↦ (1 / Real.sqrt 2) * ((15 / 4 : ℝ) * Real.sqrt |t|),
      brockettVI_p3_fst hI,
      fun t ↦ (hasDerivAt_abs_rpow_five_halves t).const_mul _,
      fun t ↦ (hasDerivAt_deriv_abs_rpow_five_halves t).const_mul _, ?_, ?_, ?_⟩
    · intro t
      rw [abs_mul, abs_of_pos (by positivity), abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact (mul_le_mul_of_nonneg_right hrt2 (by positivity)).trans_eq (one_mul _)
    · intro t ht
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity),
        abs_of_pos (by norm_num : (0 : ℝ) < 5 / 2),
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      have hrp : |t| ^ (3 / 2 : ℝ) ≤ 1 :=
        (Real.rpow_le_rpow (abs_nonneg _) ht (by norm_num)).trans_eq (Real.one_rpow _)
      have hsr : |Real.sign t| * |t| ^ (3 / 2 : ℝ) ≤ 1 :=
        (mul_le_mul (hsign t) hrp (by positivity) zero_le_one).trans_eq (one_mul 1)
      have hsr_nn : 0 ≤ |Real.sign t| * |t| ^ (3 / 2 : ℝ) := by positivity
      calc 1 / Real.sqrt 2 * (5 / 2 * |Real.sign t| * |t| ^ (3 / 2 : ℝ))
          = (1 / Real.sqrt 2) * ((5 / 2) * (|Real.sign t| * |t| ^ (3 / 2 : ℝ))) := by ring
        _ ≤ 1 * ((5 / 2) * 1) :=
            mul_le_mul hrt2 (mul_le_mul_of_nonneg_left hsr (by norm_num))
              (by positivity) zero_le_one
        _ = 5 / 2 := by ring
    · intro t ht
      rw [abs_mul, abs_mul, abs_of_pos (by positivity),
        abs_of_pos (by norm_num : (0 : ℝ) < 15 / 4), abs_of_nonneg (Real.sqrt_nonneg _)]
      have hsq : Real.sqrt |t| ≤ 1 := (Real.sqrt_le_sqrt ht).trans_eq Real.sqrt_one
      exact (mul_le_mul hrt2 (mul_le_mul_of_nonneg_left hsq (by norm_num))
        (by positivity) zero_le_one).trans_eq (by ring)
  · by_cases hk2 : k = I.2
    · subst hk2
      refine ⟨fun t ↦ -(1 / Real.sqrt 2) * (Real.sign t * |t| ^ (5 / 2 : ℝ)),
        fun t ↦ -(1 / Real.sqrt 2) * ((5 / 2 : ℝ) * |t| ^ (3 / 2 : ℝ)),
        fun t ↦ -(1 / Real.sqrt 2) * ((15 / 4 : ℝ) * Real.sign t * Real.sqrt |t|),
        brockettVI_p3_snd hI,
        fun t ↦ (hasDerivAt_sign_abs_rpow_five_halves t).const_mul _,
        fun t ↦ (hasDerivAt_deriv_sign_abs_rpow_five_halves t).const_mul _, ?_, ?_, ?_⟩
      · intro t
        rw [abs_mul, abs_neg, abs_of_pos (by positivity), abs_mul,
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        have hs : |Real.sign t| * |t| ^ (5 / 2 : ℝ) ≤ |t| ^ (5 / 2 : ℝ) :=
          (mul_le_mul_of_nonneg_right (hsign t)
            (Real.rpow_nonneg (abs_nonneg t) (5 / 2 : ℝ))).trans_eq (one_mul _)
        exact (mul_le_mul hrt2 hs (by positivity) zero_le_one).trans_eq (one_mul _)
      · intro t ht
        rw [abs_mul, abs_neg, abs_of_pos (by positivity), abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 5 / 2),
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        have hrp : |t| ^ (3 / 2 : ℝ) ≤ 1 :=
          (Real.rpow_le_rpow (abs_nonneg _) ht (by norm_num)).trans_eq (Real.one_rpow _)
        exact (mul_le_mul hrt2 (mul_le_mul_of_nonneg_left hrp (by norm_num))
          (by positivity) zero_le_one).trans_eq (by ring)
      · intro t ht
        rw [abs_mul, abs_neg, abs_of_pos (by positivity), abs_mul, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 15 / 4), abs_of_nonneg (Real.sqrt_nonneg _)]
        have hsq : Real.sqrt |t| ≤ 1 := (Real.sqrt_le_sqrt ht).trans_eq Real.sqrt_one
        have hsr : |Real.sign t| * Real.sqrt |t| ≤ 1 :=
          (mul_le_mul (hsign t) hsq (Real.sqrt_nonneg _) zero_le_one).trans_eq (one_mul 1)
        calc 1 / Real.sqrt 2 * (15 / 4 * |Real.sign t| * Real.sqrt |t|)
            = (1 / Real.sqrt 2) * ((15 / 4) * (|Real.sign t| * Real.sqrt |t|)) := by ring
          _ ≤ 1 * ((15 / 4) * 1) :=
              mul_le_mul hrt2 (mul_le_mul_of_nonneg_left hsr (by norm_num))
                (by positivity) zero_le_one
          _ = 15 / 4 := by ring
    · refine ⟨0, 0, 0, ?_, fun t ↦ hasDerivAt_const t 0, fun t ↦ hasDerivAt_const t 0,
        fun t ↦ by simp [Real.rpow_nonneg (abs_nonneg t)],
        fun _ _ ↦ by simp; norm_num, fun _ _ ↦ by simp; norm_num⟩
      ext y; simp [brockettVI_def, hI, hk1, hk2]

private noncomputable def brockettG0CLM :
    EuclideanSpace ℝ (Fin 10) →L[ℝ] EuclideanSpace ℝ (Fin 10) :=
  scaleCLM (-1) 0

private lemma brockettG0_eq_clm : (brockettG0 : _ → _) = brockettG0CLM := by
  ext y j; fin_cases j <;> simp [brockettG0_eq, brockettG0CLM, scaleCLM_apply]

private lemma fderiv_brockettFields_eq_zero (k : Fin 4) (y : EuclideanSpace ℝ (Fin 10)) :
    fderiv ℝ (brockettFields k) y = fderiv ℝ (brockettFields k) 0 := by
  ext v j; rw [brockettFields_fderiv, brockettFields_fderiv]

private lemma hasFDerivAt_brockettFields_zero (k : Fin 4) (y : EuclideanSpace ℝ (Fin 10)) :
    HasFDerivAt (brockettFields k) (fderiv ℝ (brockettFields k) 0) y := by
  rw [← fderiv_brockettFields_eq_zero k y]
  exact ((brockettFields_contDiff k).differentiable (by simp) y).hasFDerivAt

private lemma fderiv_brockettFields_planar_zero (k : Fin 4) (v : EuclideanSpace ℝ (Fin 10))
    {j : Fin 10} (hj : j.1 < 4) : fderiv ℝ (brockettFields k) 0 v j = 0 := by
  rw [brockettFields_fderiv]
  rcases fin10_lt_four_cases hj with rfl | rfl | rfl | rfl <;> fin_cases k <;> simp

private lemma abs_fderiv_brockettFields_le {μ K : ℝ} (hμ : 0 ≤ μ) (hK : 0 ≤ K) (k : Fin 4)
    {v : EuclideanSpace ℝ (Fin 10)} (hv : IsWeightedBounded μ K v) (r : Fin 10) :
    |fderiv ℝ (brockettFields k) 0 v r| ≤ K * μ := by
  rw [brockettFields_fderiv]
  have h0 := hv.1 0 (by decide); have h1 := hv.1 1 (by decide)
  have h2 := hv.1 2 (by decide); have h3 := hv.1 3 (by decide)
  have hnn : 0 ≤ K * μ := mul_nonneg hK hμ
  rcases fin10_cases r with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    fin_cases k <;> simp [h0, h1, h2, h3, hnn]

private lemma abs_brockettFields_planar_le (k : Fin 4) (y : EuclideanSpace ℝ (Fin 10))
    {j : Fin 10} (hj : j.1 < 4) : |brockettFields k y j| ≤ 1 := by
  rcases fin10_lt_four_cases hj with rfl | rfl | rfl | rfl <;> fin_cases k <;>
    simp [brockettFields_def]

private lemma abs_brockettFields_bracket_le_homogMu (k : Fin 4) (y : EuclideanSpace ℝ (Fin 10))
    {r : Fin 10} (hr : 4 ≤ r.1) : |brockettFields k y r| ≤ homogMu y := by
  have h0 := abs_planar_le_homogMu y (j := 0) (by decide)
  have h1 := abs_planar_le_homogMu y (j := 1) (by decide)
  have h2 := abs_planar_le_homogMu y (j := 2) (by decide)
  have h3 := abs_planar_le_homogMu y (j := 3) (by decide)
  have hnn := homogMu_nonneg y
  rcases fin10_ge_four_cases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · fin_cases k <;> simp [brockettFields_def, h0, h1, hnn]
  · fin_cases k <;> simp [brockettFields_def, h0, h2, hnn]
  · fin_cases k <;> simp [brockettFields_def, h0, h3, hnn]
  · fin_cases k <;> simp [brockettFields_def, h1, h2, hnn]
  · fin_cases k <;> simp [brockettFields_def, h1, h3, hnn]
  · fin_cases k <;> simp [brockettFields_def, h2, h3, hnn]

private lemma abs_brockettG0_planar_eq (v : EuclideanSpace ℝ (Fin 10)) {j : Fin 10}
    (hj : j.1 < 4) : |brockettG0 v j| = |v j| := by
  rcases fin10_lt_four_cases hj with rfl | rfl | rfl | rfl <;> simp [brockettG0_eq]

private lemma brockettG0_bracket_zero (v : EuclideanSpace ℝ (Fin 10)) {r : Fin 10}
    (hr : 4 ≤ r.1) : brockettG0 v r = 0 := by
  rcases fin10_ge_four_cases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [brockettG0_eq]

private def IsGenField (h : EuclideanSpace ℝ (Fin 10) → EuclideanSpace ℝ (Fin 10)) : Prop :=
  h = brockettG0 ∨ ∃ I ∈ brockettPairs, ∃ k : Fin 4, h = brockettGI 3 I k

private lemma differentiableAt_of_isGenField
    {h : EuclideanSpace ℝ (Fin 10) → EuclideanSpace ℝ (Fin 10)} (hh : IsGenField h)
    (y : EuclideanSpace ℝ (Fin 10)) : DifferentiableAt ℝ h y := by
  rcases hh with rfl | ⟨I, hI, k, rfl⟩
  · exact (brockettG0_contDiff.differentiable (by simp)) y
  · exact ((brockettGI_p3_contDiff hI k).differentiable two_ne_zero) y

private lemma isWeightedBounded_genField
    {h : EuclideanSpace ℝ (Fin 10) → EuclideanSpace ℝ (Fin 10)} (hh : IsGenField h)
    (y : EuclideanSpace ℝ (Fin 10)) :
    IsWeightedBounded (homogMu y) 1 (h y) := by
  rcases hh with rfl | ⟨I, hI, k, rfl⟩
  · refine ⟨fun j hj ↦ ?_, fun r hr ↦ ?_⟩
    · rw [abs_brockettG0_planar_eq y hj, one_mul]; exact abs_planar_le_homogMu y hj
    · rw [brockettG0_bracket_zero y hr, abs_zero]; positivity
  · obtain ⟨φ, φ', φ'', hv_eq, hφ⟩ := exists_scalarAmp_of_brockettVI hI k
    have hrI : 4 ≤ (brockettTargetIdx I).1 := by
      simp only [brockettPairs_def, Finset.mem_insert, Finset.mem_singleton] at hI
      rcases hI with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hφ_le : |φ (y (brockettTargetIdx I))| ≤ homogMu y :=
      (hφ.2.2.1 _).trans (abs_rpow_five_halves_le_homogMu y hrI)
    refine ⟨fun j hj ↦ ?_, fun r hr ↦ ?_⟩
    · simp only [brockettGI_def, closedLoopOscField_def, hv_eq, PiLp.smul_apply, smul_eq_mul,
        abs_mul]
      calc |φ (y (brockettTargetIdx I))| * |brockettFields k y j|
          ≤ homogMu y * 1 := mul_le_mul hφ_le (abs_brockettFields_planar_le k y hj)
              (abs_nonneg _) (homogMu_nonneg y)
        _ = 1 * homogMu y := by ring
    · simp only [brockettGI_def, closedLoopOscField_def, hv_eq, PiLp.smul_apply, smul_eq_mul,
        abs_mul]
      calc |φ (y (brockettTargetIdx I))| * |brockettFields k y r|
          ≤ homogMu y * homogMu y := mul_le_mul hφ_le (abs_brockettFields_bracket_le_homogMu k y hr)
              (abs_nonneg _) (homogMu_nonneg y)
        _ = 1 * homogMu y ^ 2 := by ring

private lemma vecFieldDeriv_scalarAmp_eq {φ φ' : ℝ → ℝ} (hφ1 : ∀ t, HasDerivAt φ (φ' t) t)
    (r : Fin 10) (k : Fin 4) (h₂ : EuclideanSpace ℝ (Fin 10) → EuclideanSpace ℝ (Fin 10)) :
    vecFieldDeriv h₂ (fun y ↦ φ (y r) • brockettFields k y) = fun y ↦
      (φ' (y r) * h₂ y r) • brockettFields k y +
        φ (y r) • fderiv ℝ (brockettFields k) 0 (h₂ y) := by
  funext y
  have hproj : ∀ (v : EuclideanSpace ℝ (Fin 10)),
      (EuclideanSpace.proj r : EuclideanSpace ℝ (Fin 10) →L[ℝ] ℝ) v = v r := fun _ ↦ rfl
  have hd_φ : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 10) ↦ φ (z r))
      (φ' (y r) • (EuclideanSpace.proj r : EuclideanSpace ℝ (Fin 10) →L[ℝ] ℝ)) y :=
    (hφ1 (y r)).comp_hasFDerivAt y
      (EuclideanSpace.proj r : EuclideanSpace ℝ (Fin 10) →L[ℝ] ℝ).hasFDerivAt
  have hd : HasFDerivAt (fun z ↦ φ (z r) • brockettFields k z) _ y :=
    hd_φ.smul (hasFDerivAt_brockettFields_zero k y)
  rw [vecFieldDeriv_def, hd.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hproj, smul_eq_mul]
  exact add_comm _ _

private lemma isWeightedBounded_vecFieldDeriv_genField
    {h₁ h₂ : EuclideanSpace ℝ (Fin 10) → EuclideanSpace ℝ (Fin 10)}
    (hh₁ : IsGenField h₁) (hh₂ : IsGenField h₂)
    {y : EuclideanSpace ℝ (Fin 10)}
    (hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 10)) 1) :
    IsWeightedBounded (homogMu y) 6 (vecFieldDeriv h₂ h₁ y) := by
  have hb₂ := isWeightedBounded_genField hh₂ y
  have hμ_nn := homogMu_nonneg y
  have hμ_le2 := homogMu_le_two_of_mem_closedBall hy
  rcases hh₁ with rfl | ⟨I, hI, k, rfl⟩
  · have heq : vecFieldDeriv h₂ brockettG0 y = brockettG0 (h₂ y) := by
      rw [vecFieldDeriv_def, brockettG0_eq_clm, brockettG0CLM.fderiv]
    rw [heq]
    exact ⟨fun j hj ↦ by rw [abs_brockettG0_planar_eq _ hj]; linarith [hb₂.1 j hj],
      fun r hr ↦ by rw [brockettG0_bracket_zero _ hr, abs_zero]; positivity⟩
  · obtain ⟨φ, φ', φ'', hv_eq, hφ⟩ := exists_scalarAmp_of_brockettVI hI k
    set rI := brockettTargetIdx I
    have hrI : 4 ≤ rI.1 := by
      have hImem := hI
      simp only [brockettPairs_def, Finset.mem_insert, Finset.mem_singleton] at hImem
      rcases hImem with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hy_rI : |y rI| ≤ 1 := (PiLp.norm_apply_le y rI).trans
      (by simpa [Metric.mem_closedBall] using hy)
    have hφ_le : |φ (y rI)| ≤ homogMu y :=
      (hφ.2.2.1 _).trans (abs_rpow_five_halves_le_homogMu y hrI)
    have hφ'_le : |φ' (y rI)| ≤ 5 / 2 := hφ.2.2.2.1 _ hy_rI
    have hgI_eq : brockettGI 3 I k = fun z ↦ φ (z rI) • brockettFields k z := by
      ext z i; simp [brockettGI_def, closedLoopOscField_def, hv_eq, rI]
    rw [hgI_eq, vecFieldDeriv_scalarAmp_eq hφ.1 rI k h₂]
    have hc_prod : |φ' (y rI) * h₂ y rI| ≤ (5 / 2) * homogMu y ^ 2 := by
      rw [abs_mul]
      exact (mul_le_mul hφ'_le (hb₂.2 rI hrI) (abs_nonneg _) (by norm_num)).trans_eq (by ring)
    refine ⟨fun j hj ↦ ?_, fun s hs ↦ ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        fderiv_brockettFields_planar_zero k (h₂ y) hj, mul_zero, add_zero]
      rw [abs_mul]
      have hm := mul_le_mul hc_prod (abs_brockettFields_planar_le k y hj)
        (abs_nonneg _) (by positivity)
      nlinarith
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      refine (abs_add_le _ _).trans ?_
      have hfk := (abs_brockettFields_bracket_le_homogMu k y hs).trans hμ_le2
      have hA := abs_fderiv_brockettFields_le hμ_nn zero_le_one k hb₂ s
      have hm1 := (abs_mul (φ' (y rI) * h₂ y rI) (brockettFields k y s)).trans_le
        (mul_le_mul hc_prod hfk (abs_nonneg _) (by positivity))
      have hm2 := (abs_mul (φ (y rI)) (fderiv ℝ (brockettFields k) 0 (h₂ y) s)).trans_le
        (mul_le_mul hφ_le hA (abs_nonneg _) hμ_nn)
      linarith

private lemma isWeightedBounded_second_vecFieldDeriv_genField
    {h₁ h₂ h₃ : EuclideanSpace ℝ (Fin 10) → EuclideanSpace ℝ (Fin 10)}
    (hh₁ : IsGenField h₁) (hh₂ : IsGenField h₂) (hh₃ : IsGenField h₃)
    {y : EuclideanSpace ℝ (Fin 10)}
    (hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 10)) 1) :
    IsWeightedBounded (homogMu y) 120 (vecFieldDeriv h₃ (vecFieldDeriv h₂ h₁) y) := by
  have hb₂ := isWeightedBounded_genField hh₂ y
  have hb₃ := isWeightedBounded_genField hh₃ y
  have hbu := isWeightedBounded_vecFieldDeriv_genField hh₂ hh₃ hy
  have hdiff₂ := differentiableAt_of_isGenField hh₂ y
  have hμ_nn := homogMu_nonneg y
  have hμ_le2 := homogMu_le_two_of_mem_closedBall hy
  rcases hh₁ with rfl | ⟨I, hI, k, rfl⟩
  · have heq1 : vecFieldDeriv h₂ brockettG0 = fun z ↦ brockettG0CLM (h₂ z) := by
      ext z j; simp [vecFieldDeriv_def, brockettG0_eq_clm]
    have hd_comp : HasFDerivAt (fun z ↦ brockettG0CLM (h₂ z))
        (brockettG0CLM.comp (fderiv ℝ h₂ y)) y :=
      brockettG0CLM.hasFDerivAt.comp y hdiff₂.hasFDerivAt
    rw [heq1, vecFieldDeriv_def, hd_comp.fderiv, ContinuousLinearMap.comp_apply,
      ← vecFieldDeriv_def, ← brockettG0_eq_clm]
    exact ⟨fun j hj ↦ by rw [abs_brockettG0_planar_eq _ hj]; linarith [hbu.1 j hj],
      fun r hr ↦ by rw [brockettG0_bracket_zero _ hr, abs_zero]; positivity⟩
  · obtain ⟨φ, φ', φ'', hv_eq, hφ⟩ := exists_scalarAmp_of_brockettVI hI k
    set rI := brockettTargetIdx I
    have hrI : 4 ≤ rI.1 := by
      have hImem := hI
      simp only [brockettPairs_def, Finset.mem_insert, Finset.mem_singleton] at hImem
      rcases hImem with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hy_rI : |y rI| ≤ 1 := (PiLp.norm_apply_le y rI).trans
      (by simpa [Metric.mem_closedBall] using hy)
    have hφ_le : |φ (y rI)| ≤ homogMu y :=
      (hφ.2.2.1 _).trans (abs_rpow_five_halves_le_homogMu y hrI)
    have hφ'_le : |φ' (y rI)| ≤ 5 / 2 := hφ.2.2.2.1 _ hy_rI
    have hφ''_le : |φ'' (y rI)| ≤ 15 / 4 := hφ.2.2.2.2 _ hy_rI
    have hgI_eq : brockettGI 3 I k = fun z ↦ φ (z rI) • brockettFields k z := by
      ext z i; simp [brockettGI_def, closedLoopOscField_def, hv_eq, rI]
    rw [hgI_eq, vecFieldDeriv_scalarAmp_eq hφ.1 rI k h₂]
    set A := fderiv ℝ (brockettFields k) 0
    let proj_rI : EuclideanSpace ℝ (Fin 10) →L[ℝ] ℝ := EuclideanSpace.proj rI
    have hd_φ : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 10) ↦ φ (z rI))
        (φ' (y rI) • proj_rI) y :=
      (hφ.1 (y rI)).comp_hasFDerivAt y proj_rI.hasFDerivAt
    have hd_φ' : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 10) ↦ φ' (z rI))
        (φ'' (y rI) • proj_rI) y :=
      (hφ.2.1 (y rI)).comp_hasFDerivAt y proj_rI.hasFDerivAt
    have hd_h2r : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 10) ↦ h₂ z rI)
        (proj_rI.comp (fderiv ℝ h₂ y)) y :=
      proj_rI.hasFDerivAt.comp y hdiff₂.hasFDerivAt
    have hd_Ah2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 10) ↦ A (h₂ z))
        (A.comp (fderiv ℝ h₂ y)) y := A.hasFDerivAt.comp y hdiff₂.hasFDerivAt
    have hd_all : HasFDerivAt
        (fun z ↦ (φ' (z rI) * h₂ z rI) • brockettFields k z + φ (z rI) • A (h₂ z)) _ y :=
      ((hd_φ'.mul hd_h2r).smul (hasFDerivAt_brockettFields_zero k y)).add (hd_φ.smul hd_Ah2)
    have h2nd_eq : vecFieldDeriv h₃
        (fun z ↦ (φ' (z rI) * h₂ z rI) • brockettFields k z + φ (z rI) • A (h₂ z)) y =
        ((φ'' (y rI) * h₃ y rI) * h₂ y rI + φ' (y rI) * (vecFieldDeriv h₃ h₂ y rI)) •
          brockettFields k y +
        (φ' (y rI) * h₂ y rI) • A (h₃ y) +
        (φ' (y rI) * h₃ y rI) • A (h₂ y) +
        φ (y rI) • A (vecFieldDeriv h₃ h₂ y) := by
      have hproj : ∀ (v : EuclideanSpace ℝ (Fin 10)),
          (EuclideanSpace.proj rI : EuclideanSpace ℝ (Fin 10) →L[ℝ] ℝ) v = v rI := fun _ ↦ rfl
      rw [vecFieldDeriv_def, hd_all.fderiv]
      dsimp only [proj_rI, Pi.mul_apply]
      simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.comp_apply, hproj, smul_eq_mul, ← vecFieldDeriv_def]
      module
    rw [h2nd_eq]
    set c1 := (φ'' (y rI) * h₃ y rI) * h₂ y rI + φ' (y rI) * (vecFieldDeriv h₃ h₂ y rI)
    have hc1_le : |c1| ≤ 30 * homogMu y ^ 2 := by
      have ht1 : |(φ'' (y rI) * h₃ y rI) * h₂ y rI| ≤ (15 / 4) * homogMu y ^ 4 := by
        rw [abs_mul, abs_mul]
        have hm1 := mul_le_mul hφ''_le (hb₃.2 rI hrI) (abs_nonneg _) (by norm_num)
        exact (mul_le_mul hm1 (hb₂.2 rI hrI) (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have ht2 : |φ' (y rI) * vecFieldDeriv h₃ h₂ y rI| ≤ 15 * homogMu y ^ 2 := by
        rw [abs_mul]
        exact (mul_le_mul hφ'_le (hbu.2 rI hrI) (abs_nonneg _) (by norm_num)).trans_eq (by ring)
      have hμ4 : homogMu y ^ 4 ≤ 4 * homogMu y ^ 2 := by
        have hsq : homogMu y ^ 2 ≤ 4 := (pow_le_pow_left₀ hμ_nn hμ_le2 2).trans_eq (by norm_num)
        nlinarith [sq_nonneg (homogMu y)]
      have htri := abs_add_le ((φ'' (y rI) * h₃ y rI) * h₂ y rI)
        (φ' (y rI) * vecFieldDeriv h₃ h₂ y rI)
      dsimp only [c1]; linarith
    refine ⟨fun j hj ↦ ?_, fun s hs ↦ ?_⟩
    · simp only [A, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        fderiv_brockettFields_planar_zero k _ hj, mul_zero, add_zero]
      rw [abs_mul]
      have hm := mul_le_mul hc1_le (abs_brockettFields_planar_le k y hj)
        (abs_nonneg _) (by positivity)
      nlinarith
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have htri4 : ∀ p q r t : ℝ, |p + q + r + t| ≤ |p| + |q| + |r| + |t| := fun p q r t ↦ by
        linarith [abs_add_le (p + q + r) t, abs_add_le (p + q) r, abs_add_le p q]
      refine (htri4 _ _ _ _).trans ?_
      have hfk := (abs_brockettFields_bracket_le_homogMu k y hs).trans hμ_le2
      have hb1 := (abs_mul c1 (brockettFields k y s)).trans_le
        (mul_le_mul hc1_le hfk (abs_nonneg _) (by positivity))
      have hp2 : |φ' (y rI) * h₂ y rI| ≤ (5 / 2) * homogMu y ^ 2 := by
        rw [abs_mul]
        exact (mul_le_mul hφ'_le (hb₂.2 rI hrI) (abs_nonneg _) (by norm_num)).trans_eq (by ring)
      have hp3 : |φ' (y rI) * h₃ y rI| ≤ (5 / 2) * homogMu y ^ 2 := by
        rw [abs_mul]
        exact (mul_le_mul hφ'_le (hb₃.2 rI hrI) (abs_nonneg _) (by norm_num)).trans_eq (by ring)
      have hA3 := abs_fderiv_brockettFields_le hμ_nn zero_le_one k hb₃ s
      have hA2 := abs_fderiv_brockettFields_le hμ_nn zero_le_one k hb₂ s
      have hAu := abs_fderiv_brockettFields_le hμ_nn (by norm_num) k hbu s
      have hb2_term := (abs_mul (φ' (y rI) * h₂ y rI) (A (h₃ y) s)).trans_le
        (mul_le_mul hp2 hA3 (abs_nonneg _) (by positivity))
      have hb3_term := (abs_mul (φ' (y rI) * h₃ y rI) (A (h₂ y) s)).trans_le
        (mul_le_mul hp3 hA2 (abs_nonneg _) (by positivity))
      have hb4_term : |φ (y rI) * A (vecFieldDeriv h₃ h₂ y) s| ≤ 6 * homogMu y ^ 2 :=
        ((abs_mul (φ (y rI)) (A (vecFieldDeriv h₃ h₂ y) s)).trans_le
          (mul_le_mul hφ_le hAu (abs_nonneg _) hμ_nn)).trans_eq (by ring)
      have h5 : (5 / 2) * homogMu y ^ 2 * (1 * homogMu y) ≤ 5 * homogMu y ^ 2 := by
        nlinarith [sq_nonneg (homogMu y)]
      linarith [sq_nonneg (homogMu y)]

/-! ### 2. Proof of `hrem` for `brockettWeightedLyapunov` and Unconditional Section 3 Corollary -/

private lemma isWeightedBounded_add {μ K₁ K₂ : ℝ} {u v : EuclideanSpace ℝ (Fin 10)}
    (hu : IsWeightedBounded μ K₁ u) (hv : IsWeightedBounded μ K₂ v) :
    IsWeightedBounded μ (K₁ + K₂) (u + v) :=
  ⟨fun j hj ↦ (abs_add_le (u j) (v j)).trans ((add_le_add (hu.1 j hj) (hv.1 j hj)).trans_eq
      (by ring)),
   fun r hr ↦ (abs_add_le (u r) (v r)).trans ((add_le_add (hu.2 r hr) (hv.2 r hr)).trans_eq
      (by ring))⟩

private lemma isWeightedBounded_sub {μ K₁ K₂ : ℝ} {u v : EuclideanSpace ℝ (Fin 10)}
    (hu : IsWeightedBounded μ K₁ u) (hv : IsWeightedBounded μ K₂ v) :
    IsWeightedBounded μ (K₁ + K₂) (u - v) :=
  ⟨fun j hj ↦ (abs_sub (u j) (v j)).trans ((add_le_add (hu.1 j hj) (hv.1 j hj)).trans_eq (by ring)),
   fun r hr ↦ (abs_sub (u r) (v r)).trans ((add_le_add (hu.2 r hr) (hv.2 r hr)).trans_eq (by ring))⟩

private lemma isWeightedBounded_smul {μ K : ℝ} (c : ℝ) {v : EuclideanSpace ℝ (Fin 10)}
    (hv : IsWeightedBounded μ K v) :
    IsWeightedBounded μ (|c| * K) (c • v) :=
  ⟨fun j hj ↦ by
      rw [PiLp.smul_apply, smul_eq_mul, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hv.1 j hj) (abs_nonneg c),
   fun r hr ↦ by
      rw [PiLp.smul_apply, smul_eq_mul, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hv.2 r hr) (abs_nonneg c)⟩

private lemma pow4_taylor_rem_le {a d lam C : ℝ} (hlam : 0 ≤ lam) (hC : 0 ≤ C) {ε : ℝ}
    (_hε_nn : 0 ≤ ε) (hε_le1 : ε ≤ 1) (ha : |a| ≤ lam) (hd : |d| ≤ ε * C * lam) :
    |(1 / 4) * (a + d) ^ 4 - (1 / 4) * a ^ 4 - a ^ 3 * d| ≤
      C ^ 2 * (3 / 2 + C + (1 / 4) * C ^ 2) * ε ^ 2 * lam ^ 4 := by
  have hid : (1 / 4) * (a + d) ^ 4 - (1 / 4) * a ^ 4 - a ^ 3 * d =
      d ^ 2 * ((3 / 2) * a ^ 2 + a * d + (1 / 4) * d ^ 2) := by ring
  rw [hid, abs_mul, abs_of_nonneg (sq_nonneg d)]
  have hd_le_Clam : |d| ≤ C * lam :=
    hd.trans ((mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hC hε_le1) hlam))
  have ha2 : a ^ 2 ≤ lam ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
  have hd2_eps : d ^ 2 ≤ C ^ 2 * ε ^ 2 * lam ^ 2 := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) hd 2).trans_eq (by ring)
  have hd2_noeps : d ^ 2 ≤ C ^ 2 * lam ^ 2 := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) hd_le_Clam 2).trans_eq (by ring)
  have had : |a * d| ≤ C * lam ^ 2 := by
    rw [abs_mul]
    exact (mul_le_mul ha hd_le_Clam (abs_nonneg _) hlam).trans_eq (by ring)
  have hbr : |(3 / 2) * a ^ 2 + a * d + (1 / 4) * d ^ 2| ≤
      (3 / 2 + C + (1 / 4) * C ^ 2) * lam ^ 2 := by
    have ht := (abs_add_le ((3 / 2) * a ^ 2 + a * d) ((1 / 4) * d ^ 2)).trans
      (add_le_add (abs_add_le _ _) le_rfl)
    rw [abs_of_nonneg (by positivity : 0 ≤ (3 / 2 : ℝ) * a ^ 2),
      abs_of_nonneg (by positivity : 0 ≤ (1 / 4 : ℝ) * d ^ 2)] at ht
    linarith
  exact (mul_le_mul hd2_eps hbr (abs_nonneg _) (by positivity)).trans_eq (by ring)

private lemma pow6_taylor_rem_le {a d lam C : ℝ} (_hlam : 0 ≤ lam) (_hC : 0 ≤ C) {ε : ℝ}
    (_hε_nn : 0 ≤ ε) (ha1 : |a| ≤ 1) (hd2 : |d| ≤ 2) (hd : |d| ≤ ε * C * lam ^ 2) :
    |(1 / 6) * (a + d) ^ 6 - (1 / 6) * a ^ 6 - a ^ 5 * d| ≤
      30 * C ^ 2 * ε ^ 2 * lam ^ 4 := by
  have hid : (1 / 6) * (a + d) ^ 6 - (1 / 6) * a ^ 6 - a ^ 5 * d =
      d ^ 2 * ((5 / 2) * a ^ 4 + (10 / 3) * a ^ 3 * d + (5 / 2) * a ^ 2 * d ^ 2 +
        a * d ^ 3 + (1 / 6) * d ^ 4) := by ring
  rw [hid, abs_mul, abs_of_nonneg (sq_nonneg d)]
  have ha_pow : ∀ k : ℕ, |a| ^ k ≤ 1 := fun k ↦
    (pow_le_pow_left₀ (abs_nonneg _) ha1 k).trans_eq (one_pow k)
  have hd_pow : ∀ k : ℕ, |d| ^ k ≤ 2 ^ k := fun k ↦ pow_le_pow_left₀ (abs_nonneg _) hd2 k
  have hbr : |(5 / 2) * a ^ 4 + (10 / 3) * a ^ 3 * d + (5 / 2) * a ^ 2 * d ^ 2 +
      a * d ^ 3 + (1 / 6) * d ^ 4| ≤ 30 := by
    have htri5 : ∀ p q r s t : ℝ, |p + q + r + s + t| ≤ |p| + |q| + |r| + |s| + |t| :=
      fun p q r s t ↦ by
        linarith [abs_add_le (p + q + r + s) t, abs_add_le (p + q + r) s,
          abs_add_le (p + q) r, abs_add_le p q]
    refine (htri5 _ _ _ _ _).trans ?_
    have t1 : |(5 / 2) * a ^ 4| ≤ 5 / 2 := by
      rw [abs_mul, abs_of_pos (by norm_num), abs_pow]; linarith [ha_pow 4]
    have t2 : |(10 / 3) * a ^ 3 * d| ≤ 20 / 3 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num), abs_pow]
      have := mul_le_mul (ha_pow 3) hd2 (abs_nonneg _) zero_le_one; linarith
    have t3 : |(5 / 2) * a ^ 2 * d ^ 2| ≤ 10 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num), abs_pow, abs_pow]
      have := mul_le_mul (ha_pow 2) (hd_pow 2) (by positivity) zero_le_one; linarith
    have t4 : |a * d ^ 3| ≤ 8 := by
      rw [abs_mul, abs_pow]
      have := mul_le_mul ha1 (hd_pow 3) (by positivity) zero_le_one; linarith
    have t5 : |(1 / 6) * d ^ 4| ≤ 8 / 3 := by
      rw [abs_mul, abs_of_pos (by norm_num), abs_pow]; have := hd_pow 4; linarith
    linarith
  have hd_sq : d ^ 2 ≤ C ^ 2 * ε ^ 2 * lam ^ 4 := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) hd 2).trans_eq (by ring)
  exact (mul_le_mul hd_sq hbr (abs_nonneg _) (by positivity)).trans_eq (by ring)

private lemma weighted_increment_quotient_le {γ ε C_R : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1)
    (hCR_nn : 0 ≤ C_R) {x0 x_eps R_eps : EuclideanSpace ℝ (Fin 10)}
    (hx0_ball : x0 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 10)) 1)
    (hxeps_ball : x_eps ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 10)) 1)
    (hR_wb : IsWeightedBounded (homogMu x0) C_R R_eps)
    (hx_eps : x_eps = x0 +
      ε • (brockettG0 x0 +
        γ ^ 2 • ∑ I ∈ brockettPairs, VectorField.lieBracket ℝ (brockettGI 3 I I.1)
          (brockettGI 3 I I.2) x0) +
      (ε ^ ((3 : ℝ) / 2)) • R_eps) :
    let C_Δ : ℝ := 1 + 72 * γ ^ 2 + C_R
    let C_rem : ℝ := 4 * (C_Δ ^ 2 * (3 / 2 + C_Δ + (1 / 4) * C_Δ ^ 2)) + 180 * C_Δ ^ 2
    |((brockettWeightedLyapunov x_eps - brockettWeightedLyapunov x0) / ε -
        lyapunovMainPart brockettPairs brockettG0 (brockettGI 3)
          brockettWeightedLyapunov γ x0) / Real.sqrt ε| ≤
      (10 * C_R + C_rem) * homogGauge4 x0 := by
  intro C_Δ C_rem
  set lam := homogMu x0
  have hlam_nn : 0 ≤ lam := homogMu_nonneg x0
  have hCΔ_nn : 0 ≤ C_Δ := by dsimp only [C_Δ]; positivity
  set v_main := brockettG0 x0 +
    γ ^ 2 • ∑ I ∈ brockettPairs, VectorField.lieBracket ℝ (brockettGI 3 I I.1)
      (brockettGI 3 I I.2) x0
  have hv_wb : IsWeightedBounded lam (1 + 72 * γ ^ 2) v_main := by
    have hbr_wb : ∀ I ∈ brockettPairs,
        IsWeightedBounded lam 12
          (VectorField.lieBracket ℝ (brockettGI 3 I I.1) (brockettGI 3 I I.2) x0) := fun I hI ↦ by
      rw [← vecFieldDeriv_sub_symm]
      exact (by norm_num : (6 : ℝ) + 6 = 12) ▸ isWeightedBounded_sub
        (isWeightedBounded_vecFieldDeriv_genField (Or.inr ⟨I, hI, I.2, rfl⟩)
          (Or.inr ⟨I, hI, I.1, rfl⟩) hx0_ball)
        (isWeightedBounded_vecFieldDeriv_genField (Or.inr ⟨I, hI, I.1, rfl⟩)
          (Or.inr ⟨I, hI, I.2, rfl⟩) hx0_ball)
    have hsum_wb : IsWeightedBounded lam 72
        (∑ I ∈ brockettPairs, VectorField.lieBracket ℝ (brockettGI 3 I I.1)
          (brockettGI 3 I I.2) x0) := by
      dsimp only [brockettPairs_def]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      exact (by norm_num : (12 : ℝ) + (12 + (12 + (12 + (12 + 12)))) = 72) ▸
        isWeightedBounded_add (hbr_wb (0, 1) (by decide))
          (isWeightedBounded_add (hbr_wb (0, 2) (by decide))
            (isWeightedBounded_add (hbr_wb (0, 3) (by decide))
              (isWeightedBounded_add (hbr_wb (1, 2) (by decide))
                (isWeightedBounded_add (hbr_wb (1, 3) (by decide))
                  (hbr_wb (2, 3) (by decide))))))
    have hsmul := isWeightedBounded_smul (γ ^ 2) hsum_wb
    rw [abs_of_nonneg (sq_nonneg γ), mul_comm (γ ^ 2) 72] at hsmul
    exact isWeightedBounded_add (isWeightedBounded_genField (Or.inl rfl) x0) hsmul
  set Δ := x_eps - x0
  have hε32 : ε ^ ((3 : ℝ) / 2) = ε * Real.sqrt ε := by
    rw [show (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add hε, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hΔ_eq : Δ = ε • v_main + (ε * Real.sqrt ε) • R_eps := by
    dsimp only [Δ]; rw [hx_eps, hε32]; abel
  have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hsqrt_le1 : Real.sqrt ε ≤ 1 := (Real.sqrt_le_sqrt hε_le).trans_eq Real.sqrt_one
  have hΔ_wb : IsWeightedBounded lam (ε * C_Δ) Δ := by
    rw [hΔ_eq]
    have h1 := isWeightedBounded_smul ε hv_wb
    have h2 := isWeightedBounded_smul (ε * Real.sqrt ε) hR_wb
    rw [abs_of_pos hε] at h1
    rw [abs_of_pos (mul_pos hε hsqrt_pos)] at h2
    have h12 := isWeightedBounded_add h1 h2
    have hle : ε * (1 + 72 * γ ^ 2) + ε * Real.sqrt ε * C_R ≤ ε * C_Δ := by
      have hm : (ε * C_R) * Real.sqrt ε ≤ (ε * C_R) * 1 :=
        mul_le_mul_of_nonneg_left hsqrt_le1 (by positivity)
      dsimp only [C_Δ]; linarith
    exact ⟨fun j hj ↦ (h12.1 j hj).trans (mul_le_mul_of_nonneg_right hle hlam_nn),
      fun r hr ↦ (h12.2 r hr).trans (mul_le_mul_of_nonneg_right hle (by positivity))⟩
  have hc_x0 : ∀ i : Fin 10, |x0 i| ≤ 1 := fun i ↦
    (PiLp.norm_apply_le x0 i).trans (by simpa [Metric.mem_closedBall] using hx0_ball)
  have hc_Δ2 : ∀ i : Fin 10, |Δ i| ≤ 2 := fun i ↦ by
    have hc_xeps : |x_eps i| ≤ 1 := (PiLp.norm_apply_le x_eps i).trans
      (by simpa [Metric.mem_closedBall] using hxeps_ball)
    dsimp only [Δ]; rw [PiLp.sub_apply]
    exact (abs_sub _ _).trans (by linarith [hc_x0 i])
  set rem := brockettWeightedLyapunov x_eps - brockettWeightedLyapunov x0 -
    fderiv ℝ brockettWeightedLyapunov x0 Δ
  have htri10 : ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : ℝ,
      |a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9| ≤
        |a0| + |a1| + |a2| + |a3| + |a4| + |a5| + |a6| + |a7| + |a8| + |a9| :=
    fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 ↦ by
      linarith [abs_add_le (a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8) a9,
        abs_add_le (a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7) a8,
        abs_add_le (a0 + a1 + a2 + a3 + a4 + a5 + a6) a7,
        abs_add_le (a0 + a1 + a2 + a3 + a4 + a5) a6,
        abs_add_le (a0 + a1 + a2 + a3 + a4) a5,
        abs_add_le (a0 + a1 + a2 + a3) a4, abs_add_le (a0 + a1 + a2) a3,
        abs_add_le (a0 + a1) a2, abs_add_le a0 a1]
  have hrem_abs : |rem| ≤ C_rem * ε ^ 2 * lam ^ 4 := by
    have hx_add : ∀ i : Fin 10, x_eps i = x0 i + Δ i := fun i ↦ by dsimp only [Δ]; simp
    have hrem_decomp : rem =
        ((1 / 4) * (x0 0 + Δ 0) ^ 4 - (1 / 4) * x0 0 ^ 4 - x0 0 ^ 3 * Δ 0) +
        ((1 / 4) * (x0 1 + Δ 1) ^ 4 - (1 / 4) * x0 1 ^ 4 - x0 1 ^ 3 * Δ 1) +
        ((1 / 4) * (x0 2 + Δ 2) ^ 4 - (1 / 4) * x0 2 ^ 4 - x0 2 ^ 3 * Δ 2) +
        ((1 / 4) * (x0 3 + Δ 3) ^ 4 - (1 / 4) * x0 3 ^ 4 - x0 3 ^ 3 * Δ 3) +
        ((1 / 6) * (x0 4 + Δ 4) ^ 6 - (1 / 6) * x0 4 ^ 6 - x0 4 ^ 5 * Δ 4) +
        ((1 / 6) * (x0 5 + Δ 5) ^ 6 - (1 / 6) * x0 5 ^ 6 - x0 5 ^ 5 * Δ 5) +
        ((1 / 6) * (x0 6 + Δ 6) ^ 6 - (1 / 6) * x0 6 ^ 6 - x0 6 ^ 5 * Δ 6) +
        ((1 / 6) * (x0 7 + Δ 7) ^ 6 - (1 / 6) * x0 7 ^ 6 - x0 7 ^ 5 * Δ 7) +
        ((1 / 6) * (x0 8 + Δ 8) ^ 6 - (1 / 6) * x0 8 ^ 6 - x0 8 ^ 5 * Δ 8) +
        ((1 / 6) * (x0 9 + Δ 9) ^ 6 - (1 / 6) * x0 9 ^ 6 - x0 9 ^ 5 * Δ 9) := by
      dsimp only [rem, brockettWeightedLyapunov_def]
      rw [fderiv_brockettWeightedLyapunov]
      simp only [hx_add]; ring
    rw [hrem_decomp]
    have p0 := pow4_taylor_rem_le hlam_nn hCΔ_nn hε.le hε_le
      (abs_planar_le_homogMu x0 (j := 0) (by decide)) (hΔ_wb.1 0 (by decide))
    have p1 := pow4_taylor_rem_le hlam_nn hCΔ_nn hε.le hε_le
      (abs_planar_le_homogMu x0 (j := 1) (by decide)) (hΔ_wb.1 1 (by decide))
    have p2 := pow4_taylor_rem_le hlam_nn hCΔ_nn hε.le hε_le
      (abs_planar_le_homogMu x0 (j := 2) (by decide)) (hΔ_wb.1 2 (by decide))
    have p3 := pow4_taylor_rem_le hlam_nn hCΔ_nn hε.le hε_le
      (abs_planar_le_homogMu x0 (j := 3) (by decide)) (hΔ_wb.1 3 (by decide))
    have p4 := pow6_taylor_rem_le hlam_nn hCΔ_nn hε.le (hc_x0 4) (hc_Δ2 4) (hΔ_wb.2 4 (by decide))
    have p5 := pow6_taylor_rem_le hlam_nn hCΔ_nn hε.le (hc_x0 5) (hc_Δ2 5) (hΔ_wb.2 5 (by decide))
    have p6 := pow6_taylor_rem_le hlam_nn hCΔ_nn hε.le (hc_x0 6) (hc_Δ2 6) (hΔ_wb.2 6 (by decide))
    have p7 := pow6_taylor_rem_le hlam_nn hCΔ_nn hε.le (hc_x0 7) (hc_Δ2 7) (hΔ_wb.2 7 (by decide))
    have p8 := pow6_taylor_rem_le hlam_nn hCΔ_nn hε.le (hc_x0 8) (hc_Δ2 8) (hΔ_wb.2 8 (by decide))
    have p9 := pow6_taylor_rem_le hlam_nn hCΔ_nn hε.le (hc_x0 9) (hc_Δ2 9) (hΔ_wb.2 9 (by decide))
    refine (htri10 _ _ _ _ _ _ _ _ _ _).trans ?_
    dsimp only [C_rem]; linarith
  have hDV_R : |fderiv ℝ brockettWeightedLyapunov x0 R_eps| ≤ 10 * C_R * lam ^ 4 := by
    rw [fderiv_brockettWeightedLyapunov]
    have hp_plan : ∀ j : Fin 10, j.1 < 4 → |x0 j ^ 3 * R_eps j| ≤ C_R * lam ^ 4 := fun j hj ↦ by
      rw [abs_mul, abs_pow]
      have hx3 : |x0 j| ^ 3 ≤ lam ^ 3 :=
        pow_le_pow_left₀ (abs_nonneg _) (abs_planar_le_homogMu x0 hj) 3
      exact (mul_le_mul hx3 (hR_wb.1 j hj) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hp_br : ∀ r : Fin 10, 4 ≤ r.1 → |x0 r ^ 5 * R_eps r| ≤ C_R * lam ^ 4 := fun r hr ↦ by
      rw [abs_mul]
      exact (mul_le_mul (abs_pow5_le_homogMu_sq x0 hr) (hR_wb.2 r hr)
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have q0 := hp_plan 0 (by decide); have q1 := hp_plan 1 (by decide)
    have q2 := hp_plan 2 (by decide); have q3 := hp_plan 3 (by decide)
    have q4 := hp_br 4 (by decide); have q5 := hp_br 5 (by decide)
    have q6 := hp_br 6 (by decide); have q7 := hp_br 7 (by decide)
    have q8 := hp_br 8 (by decide); have q9 := hp_br 9 (by decide)
    linarith [htri10 (x0 0 ^ 3 * R_eps 0) (x0 1 ^ 3 * R_eps 1) (x0 2 ^ 3 * R_eps 2)
      (x0 3 ^ 3 * R_eps 3) (x0 4 ^ 5 * R_eps 4) (x0 5 ^ 5 * R_eps 5) (x0 6 ^ 5 * R_eps 6)
      (x0 7 ^ 5 * R_eps 7) (x0 8 ^ 5 * R_eps 8) (x0 9 ^ 5 * R_eps 9)]
  have hW_eq : lyapunovMainPart brockettPairs brockettG0 (brockettGI 3)
      brockettWeightedLyapunov γ x0 = fderiv ℝ brockettWeightedLyapunov x0 v_main := by
    simp only [lyapunovMainPart_def, lieDeriv_def, v_main, map_add, map_smul, map_sum, smul_eq_mul]
  have hquot_eq : ((brockettWeightedLyapunov x_eps - brockettWeightedLyapunov x0) / ε -
      lyapunovMainPart brockettPairs brockettG0 (brockettGI 3) brockettWeightedLyapunov γ x0) /
      Real.sqrt ε =
      fderiv ℝ brockettWeightedLyapunov x0 R_eps + rem / (ε * Real.sqrt ε) := by
    have hlin : fderiv ℝ brockettWeightedLyapunov x0 Δ =
        ε * lyapunovMainPart brockettPairs brockettG0 (brockettGI 3)
          brockettWeightedLyapunov γ x0 +
        (ε * Real.sqrt ε) * fderiv ℝ brockettWeightedLyapunov x0 R_eps := by
      rw [hΔ_eq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hW_eq]
    have hV_eq : brockettWeightedLyapunov x_eps - brockettWeightedLyapunov x0 =
        ε * lyapunovMainPart brockettPairs brockettG0 (brockettGI 3)
          brockettWeightedLyapunov γ x0 +
        (ε * Real.sqrt ε) * fderiv ℝ brockettWeightedLyapunov x0 R_eps + rem := by
      dsimp only [rem]; rw [hlin]; ring
    rw [hV_eq]; field_simp [hε.ne', hsqrt_pos.ne']; ring
  have hrem_div : |rem / (ε * Real.sqrt ε)| ≤ C_rem * lam ^ 4 := by
    rw [abs_div, abs_of_pos (mul_pos hε hsqrt_pos), div_le_iff₀ (mul_pos hε hsqrt_pos)]
    have hε2 : ε ^ 2 = Real.sqrt ε * (ε * Real.sqrt ε) := by
      calc ε ^ 2 = (Real.sqrt ε * Real.sqrt ε) * ε := by rw [sq, Real.mul_self_sqrt hε.le]
        _ = Real.sqrt ε * (ε * Real.sqrt ε) := by ring
    calc |rem| ≤ C_rem * ε ^ 2 * lam ^ 4 := hrem_abs
      _ = Real.sqrt ε * (C_rem * lam ^ 4 * (ε * Real.sqrt ε)) := by rw [hε2]; ring
      _ ≤ 1 * (C_rem * lam ^ 4 * (ε * Real.sqrt ε)) :=
          mul_le_mul_of_nonneg_right hsqrt_le1 (by dsimp only [C_rem]; positivity)
      _ = C_rem * lam ^ 4 * (ε * Real.sqrt ε) := one_mul _
  rw [hquot_eq, ← homogMu_pow4 x0]
  exact (abs_add_le _ _).trans ((add_le_add hDV_R hrem_div).trans_eq (by ring))

/-- **Unconditional remainder dominance `hrem` (Theorem 1 condition `iii)`) for
`brockettWeightedLyapunov` on `Metric.closedBall 0 (1 / 2)`** for every `0 < |γ| < 1 / √420`. -/
theorem brockett_weighted_hrem_closedBall {γ : ℝ} (hγ : 0 < |γ|)
    (hγ_lt : |γ| < 1 / Real.sqrt 420) :
    ∃ c_r > 0, ∀ x0 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 10)) (1 / 2),
      ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ x : ℝ → EuclideanSpace ℝ (Fin 10),
        x 0 = x0 →
        IsClassicalSolutionOn
          (closedLoopField brockettPairs brockettKappa brockettG0 (brockettGI 3) γ ε)
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 10)) (1 / 2)) (Icc 0 ε) x →
        |((brockettWeightedLyapunov (x ε) - brockettWeightedLyapunov x0) / ε -
            lyapunovMainPart brockettPairs brockettG0 (brockettGI 3)
              brockettWeightedLyapunov γ x0) / Real.sqrt ε| ≤
          -c_r * lyapunovMainPart brockettPairs brockettG0 (brockettGI 3)
            brockettWeightedLyapunov γ x0 := by
  set D' := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 10)) (1 / 2)
  have hD'_sub1 : D' ⊆ Metric.closedBall 0 1 := Metric.closedBall_subset_closedBall (by norm_num)
  let C_G := Real.exp (4 + 388 * |γ| * oscInputBoundConst brockettPairs brockettKappa)
  have hCG_ge1 : 1 ≤ C_G := Real.one_le_exp (add_nonneg (by norm_num)
    (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) (oscInputBoundConst_nonneg _ _)))
  let M_G := C_G ^ (1 / 4 : ℝ)
  have hMG_ge1 : 1 ≤ M_G := Real.one_le_rpow hCG_ge1 (by norm_num)
  let M₂ : ℝ := 120
  let M₃ : ℝ := 1200 * M_G ^ 2
  have hM₃_nn : 0 ≤ M₃ := by dsimp only [M₃]; positivity
  let B_osc : ℝ := 2 * |γ| * Real.sqrt ((brockettPairs.sup brockettKappa : ℕ) : ℝ) *
    Real.sqrt Real.pi
  let C_R : ℝ := (Real.sqrt 1 / 2) * M₂ +
    (|γ| / Real.sqrt Real.pi) *
      (∑ I ∈ brockettPairs, (1 / Real.sqrt (brockettKappa I : ℝ)) * M₂) +
    ((2 * (brockettPairs.card : ℝ) + 1) * max 1 B_osc) ^ 3 * M₃ *
      (max ((1 : ℝ) ^ ((3 : ℝ) / 2)) 1 / 6)
  have hCR_nn : 0 ≤ C_R := by
    dsimp only [C_R, M₂]
    refine add_nonneg (add_nonneg (by positivity)
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity))) ?_
    exact mul_nonneg (mul_nonneg (pow_nonneg (mul_nonneg (by positivity)
      (le_trans zero_le_one (le_max_left 1 B_osc))) 3) hM₃_nn) (by positivity)
  let C_Δ : ℝ := 1 + 72 * γ ^ 2 + C_R
  let C_rem : ℝ := 4 * (C_Δ ^ 2 * (3 / 2 + C_Δ + (1 / 4) * C_Δ ^ 2)) + 180 * C_Δ ^ 2
  let C_tot : ℝ := 10 * C_R + C_rem
  have hCtot_nn : 0 ≤ C_tot := by dsimp only [C_tot, C_rem]; positivity
  have hcW_pos := gain_const_pos hγ hγ_lt
  set c_W := min (1 - 420 * γ ^ 2) (γ ^ 2 / 2)
  refine ⟨(C_tot + 1) / c_W, div_pos (by linarith) hcW_pos, fun x0 hx0 ε hε x hx_init hsol ↦ ?_⟩
  have hsol1 : IsClassicalSolutionOn
      (closedLoopField brockettPairs brockettKappa brockettG0 (brockettGI 3) γ ε)
      (Metric.closedBall 0 1) (Icc 0 ε) x :=
    fun t ht ↦ ⟨hD'_sub1 (hsol t ht).1, (hsol t ht).2⟩
  have hgron := homogGauge4_gronwall_le hε.1 hε.2 hsol1
  by_cases hx0_zero : x0 = 0
  · subst hx0_zero
    have hg_eps : homogGauge4 (x ε) ≤ 0 := by
      have h := hgron ε ⟨hε.1.le, le_rfl⟩
      rwa [hx_init, homogGauge4_zero, mul_zero] at h
    have hx_eps_zero : x ε = 0 :=
      eq_zero_of_homogGauge4_eq_zero (le_antisymm hg_eps (homogGauge4_nonneg _))
    simp [hx_eps_zero, brockettWeightedLyapunov_def, lyapunovMainPart_weighted_zero]
  · set lam := homogMu x0
    have hlam_pos : 0 < lam := Real.rpow_pos_of_pos (homogGauge4_pos_of_ne_zero hx0_zero) _
    have hsol_univ : IsClassicalSolutionOn
        (closedLoopField brockettPairs brockettKappa brockettG0 (brockettGI 3) γ ε)
        univ (Icc 0 ε) x := fun t ht ↦ ⟨trivial, (hsol t ht).2⟩
    have hM₂_g0 : ‖weightedScaleEquiv hlam_pos (vecFieldDeriv brockettG0 brockettG0 x0)‖ ≤ M₂ := by
      have hb := isWeightedBounded_vecFieldDeriv_genField (Or.inl rfl) (Or.inl rfl) (hD'_sub1 hx0)
      have hn := norm_weightedScaleEquiv_le hlam_pos hlam_pos.le le_rfl (by norm_num)
        (by linarith : lam ≤ 1 * lam) hb
      dsimp only [M₂]; linarith
    have hM₂_gI : ∀ I ∈ brockettPairs,
        ‖weightedScaleEquiv hlam_pos
          (VectorField.lieBracket ℝ brockettG0 (brockettGI 3 I I.2) x0)‖ ≤ M₂ := by
      intro I hI
      rw [← vecFieldDeriv_sub_symm]
      have hb1 := isWeightedBounded_vecFieldDeriv_genField (Or.inl rfl)
        (Or.inr ⟨I, hI, I.2, rfl⟩) (hD'_sub1 hx0)
      have hb2 := isWeightedBounded_vecFieldDeriv_genField (Or.inr ⟨I, hI, I.2, rfl⟩)
        (Or.inl rfl) (hD'_sub1 hx0)
      have hbs := isWeightedBounded_sub hb2 hb1
      have hn := norm_weightedScaleEquiv_le hlam_pos hlam_pos.le le_rfl (by norm_num)
        (by linarith : lam ≤ 1 * lam) hbs
      dsimp only [M₂]; linarith
    have hM₃_bnd : ∀ h₁ h₂ h₃ : EuclideanSpace ℝ (Fin 10) → EuclideanSpace ℝ (Fin 10),
        (h₁ = brockettG0 ∨ ∃ I ∈ brockettPairs, ∃ k : Fin 4, h₁ = brockettGI 3 I k) →
        (h₂ = brockettG0 ∨ ∃ I ∈ brockettPairs, ∃ k : Fin 4, h₂ = brockettGI 3 I k) →
        (h₃ = brockettG0 ∨ ∃ I ∈ brockettPairs, ∃ k : Fin 4, h₃ = brockettGI 3 I k) →
        ∀ s ∈ Icc 0 ε,
          ‖weightedScaleEquiv hlam_pos
            (vecFieldDeriv h₃ (vecFieldDeriv h₂ h₁) (x s))‖ ≤ M₃ := by
      intro h₁ h₂ h₃ hh₁ hh₂ hh₃ s hs
      have hb := isWeightedBounded_second_vecFieldDeriv_genField hh₁ hh₂ hh₃ (hsol1 s hs).1
      have hμ_le : homogMu (x s) ≤ M_G * lam := by
        have hg := hgron s hs
        rw [hx_init] at hg
        have hr := Real.rpow_le_rpow (homogGauge4_nonneg (x s)) hg (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rwa [Real.mul_rpow (by positivity) (homogGauge4_nonneg x0)] at hr
      exact (norm_weightedScaleEquiv_le hlam_pos (homogMu_nonneg (x s)) hMG_ge1 (by norm_num)
        hμ_le hb).trans_eq (by dsimp only [M₃]; ring)
    obtain ⟨R_eps, hx_eps, hR_norm⟩ := closedLoop_chenFliess_eps_equiv (weightedScaleEquiv hlam_pos)
      isOpen_univ (by decide) brockettKappa_isNonresonant
      (brockettG0_contDiff.of_le le_top).contDiffOn
      (fun _ hI k ↦ (brockettGI_p3_contDiff hI k).contDiffOn)
      (fun _ hI _ hk1 hk2 ↦ brockettGI_p3_supp hI hk1 hk2)
      hε.1 hε.2 hM₃_nn hx_init hsol_univ hM₂_g0 hM₂_gI hM₃_bnd
    have hR_wb : IsWeightedBounded lam C_R R_eps :=
      isWeightedBounded_of_norm_weightedScaleEquiv_le hlam_pos hR_norm
    have hlhs := weighted_increment_quotient_le hε.1 hε.2 hCR_nn (hD'_sub1 hx0)
      (hsol1 ε ⟨hε.1.le, le_rfl⟩).1 hR_wb hx_eps
    have hW_lower := homogGauge4_le_neg_lyapunovMainPart hγ hγ_lt hx0
    have hrhs_ge : (C_tot + 1) * homogGauge4 x0 ≤
        -((C_tot + 1) / c_W) * lyapunovMainPart brockettPairs brockettG0 (brockettGI 3)
          brockettWeightedLyapunov γ x0 := by
      calc (C_tot + 1) * homogGauge4 x0
          = ((C_tot + 1) / c_W) * (c_W * homogGauge4 x0) := by field_simp [hcW_pos.ne']
        _ ≤ ((C_tot + 1) / c_W) * (-lyapunovMainPart brockettPairs brockettG0 (brockettGI 3)
              brockettWeightedLyapunov γ x0) :=
            mul_le_mul_of_nonneg_left hW_lower (div_nonneg (by linarith) hcW_pos.le)
        _ = -((C_tot + 1) / c_W) * lyapunovMainPart brockettPairs brockettG0 (brockettGI 3)
              brockettWeightedLyapunov γ x0 := by ring
    dsimp only at hlhs
    dsimp only [C_tot, C_rem, C_Δ] at hrhs_ge ⊢
    exact hlhs.trans ((mul_le_mul_of_nonneg_right (by linarith)
      (homogGauge4_nonneg x0)).trans hrhs_ge)

/-- **Unconditional asymptotic stabilization for the 10-state Brockett closed-loop system `(3.4)`
at `p = 3` for any gain `0 < |γ| < 1 / √420`.**
Applies Theorem 1 (`exists_global_classicalSolution_closedLoop`) to `brockettWeightedLyapunov` on
`D' = Metric.closedBall 0 (1 / 2)` with zero unproved hypotheses. -/
theorem brockett_p3_stabilization_of_gain {γ : ℝ} (hγ : 0 < |γ|)
    (hγ_lt : |γ| < 1 / Real.sqrt 420) :
    ∃ δ > 0, Metric.ball (0 : EuclideanSpace ℝ (Fin 10)) δ ⊆
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 10)) (1 / 2) ∧
      ∃ ε₂ > 0, ∀ ε ∈ Ioo 0 ε₂,
        (∀ x0 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 10)) δ,
          ∃ x : ℝ → EuclideanSpace ℝ (Fin 10),
            x 0 = x0 ∧
            IsClassicalSolutionOn
              (closedLoopField brockettPairs brockettKappa brockettG0 (brockettGI 3) γ ε)
              (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 10)) (1 / 2)) (Ici 0) x ∧
            Tendsto (fun t ↦ ‖x t‖) atTop (𝓝 0)) ∧
        (∀ x : ℝ → EuclideanSpace ℝ (Fin 10),
          x 0 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 10)) δ →
          IsClassicalSolutionOn
            (closedLoopField brockettPairs brockettKappa brockettG0 (brockettGI 3) γ ε)
            univ (Ici 0) x →
          Tendsto (fun t ↦ ‖x t‖) atTop (𝓝 0)) := by
  obtain ⟨c_r, hc_r, hrem⟩ := brockett_weighted_hrem_closedBall hγ hγ_lt
  have h0_int : (0 : EuclideanSpace ℝ (Fin 10)) ∈
      interior (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 10)) (1 / 2)) :=
    mem_interior.mpr ⟨Metric.ball 0 (1 / 2), Metric.ball_subset_closedBall,
      Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩
  have hV_pos : IsPositiveDefiniteOn brockettWeightedLyapunov
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 10)) (1 / 2)) :=
    ⟨brockettWeightedLyapunov_posDef.1,
      fun x _ hx0 ↦ brockettWeightedLyapunov_posDef.2 x trivial hx0⟩
  exact exists_global_classicalSolution_closedLoop isOpen_univ (by decide)
    (brockettWeightedLyapunov_contDiff.of_le le_top).contDiffOn
    (brockettG0_contDiff.of_le le_top).contDiffOn
    (fun _ hI k ↦ (brockettGI_p3_contDiff hI k).contDiffOn)
    (subset_univ _) h0_int hV_pos (brockett_weighted_negDef_closedBall hγ hγ_lt)
    zero_lt_one hc_r hrem brockettG0_zero (fun I _ k ↦ brockettGI_p3_zero I k)

/-- **Section 3 Case Study Stabilization Corollary (`arXiv:2503.18006v1`, Section 3, `p = 3`).**
There exist `γ > 0`, `δ > 0`, and `ε₂ > 0` such that for every `ε ∈ (0, ε₂)`:
1. every initial condition `x⁰ ∈ Metric.ball 0 δ` admits a global classical solution `x` of the
   10-state Brockett closed-loop system `(3.4)` on `[0, +∞)` satisfying `x(0) = x⁰` and
   `‖x(t)‖ → 0` as `t → +∞`;
2. every global classical solution `x` of `(3.4)` on `[0, +∞)` with `x(0) ∈ Metric.ball 0 δ`
   satisfies `‖x(t)‖ → 0` as `t → +∞`. -/
theorem brockett_stabilization_corollary :
    ∃ γ > 0, ∃ δ > 0, ∃ ε₂ > 0, ∀ ε ∈ Ioo 0 ε₂,
      (∀ x0 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 10)) δ,
        ∃ x : ℝ → EuclideanSpace ℝ (Fin 10),
          x 0 = x0 ∧
          IsClassicalSolutionOn
            (closedLoopField brockettPairs brockettKappa brockettG0 (brockettGI 3) γ ε)
            univ (Ici 0) x ∧
          Tendsto (fun t ↦ ‖x t‖) atTop (𝓝 0)) ∧
      (∀ x : ℝ → EuclideanSpace ℝ (Fin 10),
        x 0 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 10)) δ →
        IsClassicalSolutionOn
          (closedLoopField brockettPairs brockettKappa brockettG0 (brockettGI 3) γ ε)
          univ (Ici 0) x →
        Tendsto (fun t ↦ ‖x t‖) atTop (𝓝 0)) := by
  have hγ_lt : |(1 / 25 : ℝ)| < 1 / Real.sqrt 420 := by
    rw [abs_of_pos (by norm_num), div_lt_div_iff₀ (by norm_num) (Real.sqrt_pos.mpr (by norm_num)),
      one_mul, one_mul, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 25)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  obtain ⟨δ, hδ, _, ε₂, hε₂, hstab⟩ :=
    brockett_p3_stabilization_of_gain (γ := 1 / 25) (by norm_num) hγ_lt
  refine ⟨1 / 25, by norm_num, δ, hδ, ε₂, hε₂, fun ε hε ↦ ⟨?_, (hstab ε hε).2⟩⟩
  intro x0 hx0
  obtain ⟨x, hx_init, hsol_cb, hconv⟩ := (hstab ε hε).1 x0 hx0
  exact ⟨x, hx_init, fun t ht ↦ ⟨trivial, (hsol_cb t ht).2⟩, hconv⟩

end Papers.arxiv_2503_18006
