module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg Schildbach, "Robust MPC for
   Large-scale Linear Systems", arXiv:2510.01794, https://arxiv.org/abs/2510.01794. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01794.DiscreteISS

/-!
# Sharpness Counterexamples for Theorem 17 (DRMPC Input-to-State Stability)

This module formalizes two full-standing-hypotheses sharpness counterexamples showing that
Theorem 17 (`RMPCforLSLinear_vs.tex:553`, `arXiv:2510.01794v2`) fails
without uniform continuity of the stage cost on $\mathbb{X} \times \mathbb{U}$ (in particular,
without continuity on compact constraint sets or without boundedness of $\mathbb{X}$ and
$\mathbb{U}$), even when every standing assumption of the paper holds:

1. **Discontinuous stage cost on compact polytopes**
   (`exists_not_isDiscreteISSOn_of_not_continuous`):
   On $n = m = 1$ with $A = B = 1$, $M = 1$, $N = 2$, $K_0 = -1$, compact polytopes
   $\mathbb{X} = [-2, 2]$, $\mathbb{U} = [-3, 3]$, $\mathbb{D} = [-1/2, 1/2]$ satisfying
   $0 \in \mathrm{int}(\mathbb{X}_1)$ and $0 \in \mathrm{int}(\mathbb{U}_1)$, and a discontinuous
   stage cost $\ell$ satisfying Assumption 16 with $\|x\|^2 \le \ell(x, u) \le 10 \|x\|^2$, there
   exists a DRMPC feedback law $\kappa$ such that the closed-loop system is RPI on $\mathcal{X}_2$
   yet not ISS on $\mathcal{X}_2$.
2. **Continuous stage cost on unbounded polyhedra (`exists_not_isDiscreteISSOn_of_unbounded`)**:
   On the same linear system with $\mathbb{X} = \mathbb{R}$, $\mathbb{U} = \mathbb{R}$
   (`TauCeti.IsConvexPolyhedron`), $\mathbb{D} = [-1, 1]$, and a globally continuous stage cost
   $\ell$ satisfying Assumption 16 with $\|x\|^2 \le \ell(x, u) \le 10 \|x\|^2$, there exists a
   DRMPC feedback law $\kappa$ such that the closed-loop system is RPI on $\mathcal{X}_2$ yet not
   ISS on $\mathcal{X}_2$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2510_01794.exists_not_isDiscreteISSOn_of_not_continuous`,
- `Papers.arxiv_2510_01794.exists_not_isDiscreteISSOn_of_unbounded`.
-/

public section

namespace Papers.arxiv_2510_01794

open Filter Metric Set Topology
open scoped Matrix

/-! ### 1. Common 1D system and polyhedral building blocks -/

section Common1DSystem

private def mat1 : Matrix (Fin 1) (Fin 1) ℝ := 1

private def gainK1 : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ -1

private lemma norm_finOne (x : Fin 1 → ℝ) : ‖x‖ = |x 0| := by
  refine le_antisymm ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg (abs_nonneg (x 0))]
    intro i
    fin_cases i
    exact le_rfl
  · simpa [Real.norm_eq_abs] using norm_le_pi_norm x 0

private lemma mat1_reachable1 : Matrix.reachableSubmoduleUpTo mat1 mat1 1 = ⊤ := by
  rw [← surjective_controllabilityBlockMatrix_iff]
  intro y
  refine ⟨fun p ↦ y p.2, ?_⟩
  ext i
  fin_cases i
  simp [controllabilityBlockMatrix_apply, mat1, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]

private lemma mat1_controllable : Matrix.IsControllable mat1 mat1 := by
  rw [Matrix.isControllable_iff_reachableSubmoduleUpTo_card, Fintype.card_fin]
  exact mat1_reachable1

private lemma mat1_deadbeatHorizon : deadbeatHorizon mat1 mat1 mat1_controllable = 1 := by
  refine le_antisymm ?_ ?_
  · apply deadbeatHorizon_le_of_rank_eq_card
    rw [rank_controllabilityBlockMatrix_eq_card_iff]
    exact mat1_reachable1
  · refine Nat.one_le_iff_ne_zero.mpr fun h0 ↦ ?_
    have htop := reachableSubmoduleUpTo_deadbeatHorizon mat1 mat1 mat1_controllable
    rw [h0, Matrix.reachableSubmoduleUpTo_zero] at htop
    have hmem : (1 : Fin 1 → ℝ) ∈ (⊤ : Submodule ℝ (Fin 1 → ℝ)) := trivial
    rw [← htop] at hmem
    simpa using congr_fun hmem 0

private lemma mat1_reachable2 : Matrix.reachableSubmoduleUpTo mat1 mat1 2 = ⊤ :=
  eq_top_iff.mpr (mat1_reachable1 ▸ Matrix.reachableSubmoduleUpTo_mono mat1 mat1 (by omega : 1 ≤ 2))

private lemma gainK1_isDeadbeat : IsDeadbeatGainSeq mat1 mat1 1 gainK1 := by
  rw [isDeadbeatGainSeq_iff]
  ext i j
  fin_cases i; fin_cases j
  simp [mat1, gainK1]

private lemma isPolytope_finOne_ball (r : ℝ) :
    Convex.IsPolytope {x : Fin 1 → ℝ | |x 0| ≤ r} := by
  rw [isPolytope_iff_isConvexPolyhedron_and_isBounded]
  constructor
  · rw [isConvexPolyhedron_iff_exists_matrixPolyhedron]
    refine ⟨2, Matrix.of (fun (i : Fin 2) (_ : Fin 1) ↦ if i.1 = 0 then 1 else -1),
      fun _ ↦ r, ?_⟩
    ext x
    simp only [Set.mem_ofPred_eq, Matrix.mem_matrixPolyhedron_iff, Pi.le_def, Matrix.mulVec,
      dotProduct, Fin.sum_univ_one, Matrix.of_apply, abs_le]
    constructor
    · intro ⟨hlo, hhi⟩ row
      fin_cases row
      · simp [hhi]
      · simp; linarith
    · intro h
      have h0 := h 0
      have h1 := h 1
      simp only [Fin.val_zero, ↓reduceIte, one_mul, Fin.val_one, one_ne_zero,
        neg_mul] at h0 h1
      exact ⟨by linarith, h0⟩
  · rw [Metric.isBounded_iff_subset_closedBall (0 : Fin 1 → ℝ)]
    refine ⟨max r 0, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_finOne]
    exact hx.trans (le_max_left r 0)

private lemma zero_mem_interior_finOne_ball {r : ℝ} (hr : 0 < r) :
    (0 : Fin 1 → ℝ) ∈ interior {x : Fin 1 → ℝ | |x 0| ≤ r} := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨r, hr, fun x hx ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right, norm_finOne] at hx
  exact hx.le

private lemma controlTrajectory_mat1_1 (x₀ : Fin 1 → ℝ) (u : Fin 2 → Fin 1 → ℝ) :
    Matrix.controlTrajectory mat1 mat1 x₀ (extendInputZero u) 1 = x₀ + u 0 := by
  ext i
  fin_cases i
  simp [Matrix.controlTrajectory_succ, mat1]

private lemma controlTrajectory_mat1_2 (x₀ : Fin 1 → ℝ) (u : Fin 2 → Fin 1 → ℝ) :
    Matrix.controlTrajectory mat1 mat1 x₀ (extendInputZero u) 2 = x₀ + u 0 + u 1 := by
  ext i
  fin_cases i
  simp [Matrix.controlTrajectory_succ, mat1]

end Common1DSystem

/-! ### 2. Discontinuous stage cost on compact polytopes -/

section DiscontinuousStageCost

private noncomputable def discCost (x u : Fin 1 → ℝ) : ℝ := by
  classical
  exact if ∃ m : ℕ, 1 ≤ m ∧ x 0 = 1 + (1 / 3 : ℝ) ^ m ∧ u 0 ≠ -(1 / 3 : ℝ) ^ (m + 1)
    then 10 * ‖x‖ ^ 2 else ‖x‖ ^ 2

private lemma discCost_eq_of_not {x u : Fin 1 → ℝ}
    (h : ¬ ∃ m : ℕ, 1 ≤ m ∧ x 0 = 1 + (1 / 3 : ℝ) ^ m ∧ u 0 ≠ -(1 / 3 : ℝ) ^ (m + 1)) :
    discCost x u = ‖x‖ ^ 2 := by
  classical
  dsimp only [discCost]
  exact ite_eq_right_iff.mpr fun h' ↦ absurd h' h

private lemma discCost_eq_of_exists {x u : Fin 1 → ℝ}
    (h : ∃ m : ℕ, 1 ≤ m ∧ x 0 = 1 + (1 / 3 : ℝ) ^ m ∧ u 0 ≠ -(1 / 3 : ℝ) ^ (m + 1)) :
    discCost x u = 10 * ‖x‖ ^ 2 := by
  classical
  dsimp only [discCost]
  exact ite_eq_left_iff.mpr fun h' ↦ absurd h h'

private lemma discCost_bounds (𝕏 𝕌 : Set (Fin 1 → ℝ)) :
    HasStageCostBounds 𝕏 𝕌 discCost (fun r ↦ r ^ 2) (fun r ↦ 10 * r ^ 2) := by
  classical
  refine ⟨ODE.isClassKInf_pow two_ne_zero,
    (ODE.isClassKInf_pow two_ne_zero).const_mul (by norm_num), fun x _ u _ ↦ ?_⟩
  have hx0 : 0 ≤ ‖x‖ ^ 2 := sq_nonneg ‖x‖
  dsimp [discCost]
  split_ifs <;> constructor <;> linarith

private lemma one_third_pow_inj {m k : ℕ} (h : (1 / 3 : ℝ) ^ m = (1 / 3 : ℝ) ^ k) : m = k := by
  have h1 : (1 / 3 : ℝ) ^ m = ((3 : ℝ) ^ m)⁻¹ := by
    rw [one_div, inv_pow]
  have h2 : (1 / 3 : ℝ) ^ k = ((3 : ℝ) ^ k)⁻¹ := by
    rw [one_div, inv_pow]
  rw [h1, h2] at h
  have hpow : (3 : ℝ) ^ m = (3 : ℝ) ^ k := inv_injective h
  have hnat : 3 ^ m = 3 ^ k := by exact_mod_cast hpow
  exact Nat.pow_right_injective (by norm_num : 1 < 3) hnat

private lemma two_mul_one_third_pow_ne (m k : ℕ) :
    2 * (1 / 3 : ℝ) ^ (m + 1) ≠ (1 / 3 : ℝ) ^ k := by
  intro h
  have hmul :
      (2 * (1 / 3 : ℝ) ^ (m + 1)) * ((3 : ℝ) ^ (m + 1) * (3 : ℝ) ^ k) =
        (1 / 3 : ℝ) ^ k * ((3 : ℝ) ^ (m + 1) * (3 : ℝ) ^ k) :=
    congrArg (· * ((3 : ℝ) ^ (m + 1) * (3 : ℝ) ^ k)) h
  have h3m : (1 / 3 : ℝ) ^ (m + 1) * (3 : ℝ) ^ (m + 1) = 1 := by
    rw [← mul_pow]; norm_num
  have h3k : (1 / 3 : ℝ) ^ k * (3 : ℝ) ^ k = 1 := by
    rw [← mul_pow]; norm_num
  have hreal : (2 : ℝ) * (3 : ℝ) ^ k = (3 : ℝ) ^ (m + 1) := by
    calc (2 : ℝ) * (3 : ℝ) ^ k
        = 2 * ((1 / 3 : ℝ) ^ (m + 1) * (3 : ℝ) ^ (m + 1)) * (3 : ℝ) ^ k := by rw [h3m, mul_one]
      _ = (2 * (1 / 3 : ℝ) ^ (m + 1)) * ((3 : ℝ) ^ (m + 1) * (3 : ℝ) ^ k) := by ring
      _ = (1 / 3 : ℝ) ^ k * ((3 : ℝ) ^ (m + 1) * (3 : ℝ) ^ k) := hmul
      _ = ((1 / 3 : ℝ) ^ k * (3 : ℝ) ^ k) * (3 : ℝ) ^ (m + 1) := by ring
      _ = (3 : ℝ) ^ (m + 1) := by rw [h3k, one_mul]
  have hnat : 2 * 3 ^ k = 3 ^ (m + 1) := by exact_mod_cast hreal
  have hdvd : 2 ∣ 3 ^ (m + 1) := ⟨3 ^ k, hnat.symm⟩
  have hdvd3 : 2 ∣ 3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two hdvd
  omega

private lemma one_third_pow_le_third {m : ℕ} (hm : 1 ≤ m) :
    (1 / 3 : ℝ) ^ m ≤ 1 / 3 := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm
  rw [hk, add_comm, pow_succ]
  have hk1 : (1 / 3 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

private lemma discCost_not_continuousOn :
    ¬ ContinuousOn (Function.uncurry discCost)
      ({x : Fin 1 → ℝ | |x 0| ≤ 2} ×ˢ {u : Fin 1 → ℝ | |u 0| ≤ 3}) := by
  intro hcont
  let p₀ : (Fin 1 → ℝ) × (Fin 1 → ℝ) := (fun _ ↦ 1, 0)
  have hp₀_mem : p₀ ∈ ({x : Fin 1 → ℝ | |x 0| ≤ 2} ×ˢ {u : Fin 1 → ℝ | |u 0| ≤ 3}) := by
    refine ⟨?_, ?_⟩ <;> simp [p₀]
  let pseq : ℕ → (Fin 1 → ℝ) × (Fin 1 → ℝ) := fun m ↦ (fun _ ↦ 1 + (1 / 3 : ℝ) ^ (m + 1), 0)
  have hpseq_mem : ∀ m : ℕ,
      pseq m ∈ ({x : Fin 1 → ℝ | |x 0| ≤ 2} ×ˢ {u : Fin 1 → ℝ | |u 0| ≤ 3}) := by
    intro m
    refine ⟨?_, ?_⟩
    · have hpow_le : (1 / 3 : ℝ) ^ (m + 1) ≤ 1 :=
        pow_le_one₀ (by norm_num) (by norm_num)
      have hpow_nn : 0 ≤ (1 / 3 : ℝ) ^ (m + 1) := by positivity
      simp only [Set.mem_ofPred_eq, pseq]
      rw [abs_of_nonneg (by linarith)]
      linarith
    · simp [pseq]
  have htend_pow : Tendsto (fun m : ℕ ↦ (1 / 3 : ℝ) ^ (m + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  have htend_x : Tendsto (fun m : ℕ ↦ (pseq m).1) atTop (𝓝 p₀.1) := by
    rw [tendsto_pi_nhds]
    intro i
    simpa [pseq, p₀] using tendsto_const_nhds.add htend_pow
  have htend_p : Tendsto pseq atTop (𝓝[({x : Fin 1 → ℝ | |x 0| ≤ 2} ×ˢ
      {u : Fin 1 → ℝ | |u 0| ≤ 3})] p₀) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall hpseq_mem)
    rw [nhds_prod_eq]
    exact htend_x.prodMk tendsto_const_nhds
  have htend_val := (hcont p₀ hp₀_mem).tendsto.comp htend_p
  have hp₀_val : discCost p₀.1 p₀.2 = 1 := by
    have hno : ¬ ∃ m : ℕ, 1 ≤ m ∧ p₀.1 0 = 1 + (1 / 3 : ℝ) ^ m ∧
        p₀.2 0 ≠ -(1 / 3 : ℝ) ^ (m + 1) := by
      rintro ⟨m, _, hxm, _⟩
      have hpos : (0 : ℝ) < (1 / 3 : ℝ) ^ m := by positivity
      simp only [p₀] at hxm
      linarith
    rw [discCost_eq_of_not hno, norm_finOne]
    simp [p₀]
  have hpseq_val : ∀ m : ℕ, 10 ≤ discCost (pseq m).1 (pseq m).2 := by
    intro m
    have hyes : ∃ k : ℕ, 1 ≤ k ∧ (pseq m).1 0 = 1 + (1 / 3 : ℝ) ^ k ∧
        (pseq m).2 0 ≠ -(1 / 3 : ℝ) ^ (k + 1) := by
      refine ⟨m + 1, by omega, rfl, ?_⟩
      simp only [pseq, Pi.zero_apply]
      have hpos : (0 : ℝ) < (1 / 3 : ℝ) ^ (m + 2) := by positivity
      linarith
    have hnorm1 : 1 ≤ ‖(pseq m).1‖ := by
      rw [norm_finOne]
      have hpow_nn : 0 ≤ (1 / 3 : ℝ) ^ (m + 1) := by positivity
      simp only [pseq]
      rw [abs_of_nonneg (by linarith)]
      linarith
    have hsq : 1 ≤ ‖(pseq m).1‖ ^ 2 := by nlinarith
    rw [discCost_eq_of_exists hyes]
    linarith
  have hge10 : 10 ≤ discCost p₀.1 p₀.2 :=
    ge_of_tendsto htend_val (Eventually.of_forall hpseq_val)
  linarith

/-- **Sharpness of stage-cost continuity for Theorem 17**:
even on a 1D controllable system with $M = 1$, $N = 2$, compact polytopes $\mathbb{X}, \mathbb{U},
\mathbb{D}$ satisfying $0 \in \mathrm{int}(\mathbb{X}_1)$ and $0 \in \mathrm{int}(\mathbb{U}_1)$,
and a stage cost $\ell$ satisfying Assumption 16 (`HasStageCostBounds`) with
$\varepsilon_1(r) = r^2$ and $\varepsilon_2(r) = 10 r^2$, dropping continuity of $\ell$ allows a
DRMPC feedback law $\kappa$ that is RPI on $\mathcal{X}_2$ yet not input-to-state stable on
$\mathcal{X}_2$. -/
theorem exists_not_isDiscreteISSOn_of_not_continuous :
    ∃ (A B : Matrix (Fin 1) (Fin 1) ℝ) (hctrl : Matrix.IsControllable A B)
      (K : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ)
      (𝕏 𝕌 𝔻 : Set (Fin 1 → ℝ))
      (ℓ : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ) (ε₁ ε₂ : ℝ → ℝ)
      (κ : (Fin 1 → ℝ) → (Fin 1 → ℝ)),
      deadbeatHorizon A B hctrl = 1 ∧
        IsDeadbeatGainSeq A B 1 K ∧
        Matrix.reachableSubmoduleUpTo A B 2 = ⊤ ∧
        Convex.IsPolytope 𝕏 ∧ Convex.IsPolytope 𝕌 ∧ Convex.IsPolytope 𝔻 ∧
        (0 : Fin 1 → ℝ) ∈ interior 𝕏 ∧
        (0 : Fin 1 → ℝ) ∈ interior 𝕌 ∧
        (0 : Fin 1 → ℝ) ∈ interior 𝔻 ∧
        (0 : Fin 1 → ℝ) ∈ interior (tightenedStateSet 𝕏 𝔻 A B K 1) ∧
        (0 : Fin 1 → ℝ) ∈ interior (tightenedInputSet 𝕌 𝔻 K 1) ∧
        HasStageCostBounds 𝕏 𝕌 ℓ ε₁ ε₂ ∧
        ¬ ContinuousOn (Function.uncurry ℓ) (𝕏 ×ˢ 𝕌) ∧
        IsDRMPCFeedbackLaw A B 𝕏 𝕌 𝔻 K 2 ℓ κ ∧
        IsFeedbackRPISet A B κ 𝕏 𝕌 𝔻 (drmpcFeasibleSet A B 𝕏 𝕌 𝔻 K 2) ∧
        ¬ IsDiscreteISSOn A B κ 𝕏 𝕌 𝔻 (drmpcFeasibleSet A B 𝕏 𝕌 𝔻 K 2) := by
  classical
  let 𝕏 : Set (Fin 1 → ℝ) := {x | |x 0| ≤ 2}
  let 𝕌 : Set (Fin 1 → ℝ) := {u | |u 0| ≤ 3}
  let 𝔻 : Set (Fin 1 → ℝ) := {d | |d 0| ≤ 1 / 2}
  have h0D : (0 : Fin 1 → ℝ) ∈ 𝔻 := by simp [𝔻]
  have hX1_sub : {x : Fin 1 → ℝ | |x 0| ≤ 3 / 2} ⊆ tightenedStateSet 𝕏 𝔻 mat1 mat1 gainK1 1 := by
    intro x hx
    rw [tightenedStateSet_one, Set.mem_pontryaginDiff_iff]
    intro d hd
    simp only [Set.mem_ofPred_eq, Pi.add_apply, 𝕏, 𝔻] at hx hd ⊢
    exact (abs_add_le _ _).trans (by linarith)
  have hU1_sub : {u : Fin 1 → ℝ | |u 0| ≤ 5 / 2} ⊆ tightenedInputSet 𝕌 𝔻 gainK1 1 := by
    intro u hu
    rw [tightenedInputSet_succ_of_lt 𝕌 𝔻 gainK1 zero_lt_one, tightenedInputSet_zero,
      Set.mem_pontryaginDiff_iff]
    rintro _ ⟨d, hd, rfl⟩
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
      gainK1, Matrix.neg_apply, Matrix.one_apply_eq, neg_mul, one_mul, 𝕌, 𝔻] at hu hd ⊢
    exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith)
  have h0X1_int : (0 : Fin 1 → ℝ) ∈ interior (tightenedStateSet 𝕏 𝔻 mat1 mat1 gainK1 1) :=
    interior_mono hX1_sub (zero_mem_interior_finOne_ball (by norm_num))
  have h0U1_int : (0 : Fin 1 → ℝ) ∈ interior (tightenedInputSet 𝕌 𝔻 gainK1 1) :=
    interior_mono hU1_sub (zero_mem_interior_finOne_ball (by norm_num))
  have h0U1 : (0 : Fin 1 → ℝ) ∈ tightenedInputSet 𝕌 𝔻 gainK1 1 := interior_subset h0U1_int
  let κ : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun x ↦
    if h : ∃ m : ℕ, 1 ≤ m ∧ x 0 = 1 + (1 / 3 : ℝ) ^ m then
      fun _ ↦ -(1 / 3 : ℝ) ^ (Classical.choose h + 1)
    else
      -x
  have hκ_law : IsDRMPCFeedbackLaw mat1 mat1 𝕏 𝕌 𝔻 gainK1 2 discCost κ := by
    intro x₀ hx₀
    by_cases hform : ∃ m : ℕ, 1 ≤ m ∧ x₀ 0 = 1 + (1 / 3 : ℝ) ^ m
    · set m := Classical.choose hform
      have hm_spec : 1 ≤ m ∧ x₀ 0 = 1 + (1 / 3 : ℝ) ^ m := Classical.choose_spec hform
      have hm1 : 1 ≤ m := hm_spec.1
      have hx₀_eq : x₀ 0 = 1 + (1 / 3 : ℝ) ^ m := hm_spec.2
      let x₁val : ℝ := 1 + 2 * (1 / 3 : ℝ) ^ (m + 1)
      let u_star : Fin 2 → Fin 1 → ℝ := fun j ↦
        if j.1 = 0 then (fun _ ↦ -(1 / 3 : ℝ) ^ (m + 1)) else (fun _ ↦ -x₁val)
      have hpow_le_third : (1 / 3 : ℝ) ^ m ≤ 1 / 3 := one_third_pow_le_third hm1
      have hpow1_le_ninth : (1 / 3 : ℝ) ^ (m + 1) ≤ 1 / 9 := by
        rw [pow_succ]; linarith
      have hpow_nn : 0 ≤ (1 / 3 : ℝ) ^ m := by positivity
      have hpow1_nn : 0 ≤ (1 / 3 : ℝ) ^ (m + 1) := by positivity
      have hx₁_nn : 0 ≤ x₁val := by dsimp [x₁val]; linarith
      have hx₁_eq : Matrix.controlTrajectory mat1 mat1 x₀ (extendInputZero u_star) 1 =
          fun _ ↦ x₁val := by
        rw [controlTrajectory_mat1_1]
        ext i
        fin_cases i
        change x₀ 0 + u_star 0 0 = x₁val
        simp only [u_star, Fin.val_zero, ↓reduceIte, x₁val]
        rw [hx₀_eq, pow_succ]
        ring
      have hx₂_eq : Matrix.controlTrajectory mat1 mat1 x₀ (extendInputZero u_star) 2 = 0 := by
        rw [controlTrajectory_mat1_2, ← controlTrajectory_mat1_1, hx₁_eq]
        ext i
        simp [u_star]
      have hfeas : IsDRMPCFeasible mat1 mat1 𝕏 𝕌 𝔻 gainK1 2 x₀ u_star := by
        refine ⟨fun j ↦ ?_, fun j ↦ ?_, hx₂_eq⟩
        · fin_cases j
          · rw [tightenedInputSet_zero]
            simp only [Set.mem_ofPred_eq, u_star, ↓reduceIte, 𝕌]
            rw [abs_neg, abs_of_nonneg hpow1_nn]
            linarith
          · apply hU1_sub
            simp only [Set.mem_ofPred_eq, u_star, one_ne_zero, ↓reduceIte, x₁val]
            rw [abs_neg, abs_of_nonneg hx₁_nn]
            linarith
        · fin_cases j
          · rw [hx₁_eq]
            apply hX1_sub
            simp only [Set.mem_ofPred_eq, x₁val]
            rw [abs_of_nonneg hx₁_nn]
            linarith
          · rw [hx₂_eq, tightenedStateSet_of_ge 𝕏 𝔻 mat1 mat1 gainK1 le_rfl (by omega : 1 ≤ 2)]
            exact interior_subset h0X1_int
      have hcost0 : discCost x₀ (u_star 0) = ‖x₀‖ ^ 2 := by
        refine discCost_eq_of_not ?_
        rintro ⟨k, _, hxk, huk⟩
        rw [hx₀_eq] at hxk
        have hmk : m = k := one_third_pow_inj (by linarith)
        subst hmk
        exact huk (by simp [u_star])
      have hcost1 : discCost (fun _ ↦ x₁val) (u_star 1) = ‖(fun _ : Fin 1 ↦ x₁val)‖ ^ 2 := by
        refine discCost_eq_of_not ?_
        rintro ⟨k, _, hxk, _⟩
        have heq : 2 * (1 / 3 : ℝ) ^ (m + 1) = (1 / 3 : ℝ) ^ k := by
          dsimp [x₁val] at hxk; linarith
        exact two_mul_one_third_pow_ne m k heq
      have hobj_u : drmpcObjective discCost mat1 mat1 x₀ u_star =
          ‖x₀‖ ^ 2 + ‖(fun _ : Fin 1 ↦ x₁val)‖ ^ 2 := by
        rw [drmpcObjective_def]
        simp only [Fin.sum_univ_two, Matrix.controlTrajectory_zero, Fin.val_zero, Fin.val_one]
        rw [hx₁_eq, hcost0, hcost1]
      have hopt : IsDRMPCOptimal mat1 mat1 𝕏 𝕌 𝔻 gainK1 2 discCost x₀ u_star := by
        refine ⟨hfeas, fun v hv ↦ ?_⟩
        by_cases hv0 : v 0 = u_star 0
        · have hv2 := hv.2.2
          rw [controlTrajectory_mat1_2] at hv2
          have hu2 := hx₂_eq
          rw [controlTrajectory_mat1_2] at hu2
          have hv1 : v 1 = u_star 1 := by
            ext i
            have h1 := congr_fun hv2 i
            have h2 := congr_fun hu2 i
            have h0 := congr_fun hv0 i
            simp only [Pi.add_apply, Pi.zero_apply] at h1 h2
            linarith
          have hv_eq : v = u_star := by
            ext j i
            fin_cases j
            · exact congr_fun hv0 i
            · exact congr_fun hv1 i
          rw [hv_eq]
        · have hv0_ne : v 0 0 ≠ -(1 / 3 : ℝ) ^ (m + 1) := by
            intro h
            apply hv0
            ext i
            fin_cases i
            simpa [u_star] using h
          have hyes : ∃ k : ℕ, 1 ≤ k ∧ x₀ 0 = 1 + (1 / 3 : ℝ) ^ k ∧
              v 0 0 ≠ -(1 / 3 : ℝ) ^ (k + 1) := ⟨m, hm1, hx₀_eq, hv0_ne⟩
          have hv_cost0 : discCost x₀ (v 0) = 10 * ‖x₀‖ ^ 2 := discCost_eq_of_exists hyes
          have hv_cost1 : 0 ≤ discCost (Matrix.controlTrajectory mat1 mat1 x₀ (extendInputZero v) 1)
              (v 1) := by
            dsimp [discCost]; split_ifs <;> positivity
          have hv_obj : 10 * ‖x₀‖ ^ 2 ≤ drmpcObjective discCost mat1 mat1 x₀ v := by
            rw [drmpcObjective_def]
            simp only [Fin.sum_univ_two, Matrix.controlTrajectory_zero, Fin.val_zero,
              Fin.val_one]
            linarith
          have hx₁_lt_x₀ : ‖(fun _ : Fin 1 ↦ x₁val)‖ ≤ ‖x₀‖ := by
            rw [norm_finOne, norm_finOne, hx₀_eq, abs_of_nonneg hx₁_nn,
              abs_of_nonneg (by linarith)]
            dsimp [x₁val]
            rw [pow_succ]
            linarith
          have hx₁_sq : ‖(fun _ : Fin 1 ↦ x₁val)‖ ^ 2 ≤ ‖x₀‖ ^ 2 := by
            nlinarith [norm_nonneg (fun _ : Fin 1 ↦ x₁val), norm_nonneg x₀]
          have hx₀_nn : 0 ≤ ‖x₀‖ ^ 2 := sq_nonneg ‖x₀‖
          linarith [hobj_u]
      refine ⟨u_star, hopt, fun _ ↦ ?_⟩
      dsimp only [κ, u_star]
      simp only [↓reduceIte]
      split_ifs
      rfl
    · let u_other : Fin 2 → Fin 1 → ℝ := fun j ↦ if j.1 = 0 then -x₀ else 0
      have hx₁_eq : Matrix.controlTrajectory mat1 mat1 x₀ (extendInputZero u_other) 1 = 0 := by
        rw [controlTrajectory_mat1_1]
        simp [u_other]
      have hx₂_eq : Matrix.controlTrajectory mat1 mat1 x₀ (extendInputZero u_other) 2 = 0 := by
        rw [controlTrajectory_mat1_2]
        simp [u_other]
      have hx₀X : |x₀ 0| ≤ 2 := hx₀.1
      have hfeas : IsDRMPCFeasible mat1 mat1 𝕏 𝕌 𝔻 gainK1 2 x₀ u_other := by
        refine ⟨fun j ↦ ?_, fun j ↦ ?_, hx₂_eq⟩
        · fin_cases j
          · rw [tightenedInputSet_zero]
            simp only [Set.mem_ofPred_eq, u_other, ↓reduceIte, Pi.neg_apply, abs_neg, 𝕌]
            linarith
          · simpa [u_other] using h0U1
        · fin_cases j
          · rw [hx₁_eq]; exact interior_subset h0X1_int
          · rw [hx₂_eq, tightenedStateSet_of_ge 𝕏 𝔻 mat1 mat1 gainK1 le_rfl (by omega : 1 ≤ 2)]
            exact interior_subset h0X1_int
      have hcost0 : discCost x₀ (u_other 0) = ‖x₀‖ ^ 2 := by
        refine discCost_eq_of_not ?_
        rintro ⟨k, hk1, hxk, _⟩
        exact hform ⟨k, hk1, hxk⟩
      have hcost1 : discCost 0 (u_other 1) = 0 := by
        dsimp [discCost]; split_ifs <;> simp
      have hobj_u : drmpcObjective discCost mat1 mat1 x₀ u_other = ‖x₀‖ ^ 2 := by
        rw [drmpcObjective_def]
        simp only [Fin.sum_univ_two, Matrix.controlTrajectory_zero, Fin.val_zero, Fin.val_one]
        rw [hx₁_eq, hcost0, hcost1, add_zero]
      have hopt : IsDRMPCOptimal mat1 mat1 𝕏 𝕌 𝔻 gainK1 2 discCost x₀ u_other := by
        refine ⟨hfeas, fun v _ ↦ ?_⟩
        rw [hobj_u]
        have hv0 : ‖x₀‖ ^ 2 ≤ discCost x₀ (v 0) := by
          dsimp [discCost]; split_ifs <;> nlinarith [sq_nonneg ‖x₀‖]
        have hv1 : 0 ≤ discCost (Matrix.controlTrajectory mat1 mat1 x₀ (extendInputZero v) 1)
            (v 1) := by
          dsimp [discCost]; split_ifs <;> positivity
        rw [drmpcObjective_def]
        simp only [Fin.sum_univ_two, Matrix.controlTrajectory_zero, Fin.val_zero, Fin.val_one]
        linarith
      refine ⟨u_other, hopt, fun _ ↦ ?_⟩
      dsimp only [κ, u_other]
      exact dite_eq_right_iff.mpr fun h' ↦ absurd h' hform
  refine ⟨mat1, mat1, mat1_controllable, gainK1, 𝕏, 𝕌, 𝔻, discCost,
    (fun r ↦ r ^ 2), (fun r ↦ 10 * r ^ 2), κ,
    mat1_deadbeatHorizon, gainK1_isDeadbeat, mat1_reachable2,
    isPolytope_finOne_ball 2, isPolytope_finOne_ball 3, isPolytope_finOne_ball (1 / 2),
    zero_mem_interior_finOne_ball (by norm_num), zero_mem_interior_finOne_ball (by norm_num),
    zero_mem_interior_finOne_ball (by norm_num), h0X1_int, h0U1_int,
    discCost_bounds 𝕏 𝕌, discCost_not_continuousOn, hκ_law,
    isFeedbackRPISet_drmpcFeasibleSet gainK1_isDeadbeat le_rfl (by omega) h0D h0U1 hκ_law, ?_⟩
  rw [isDiscreteISSOn_iff]
  rintro ⟨_, β, γ, hβ, hγ, hiss⟩
  obtain ⟨δ, hδ, hγ_lt⟩ := hγ.exists_pos_forall_lt (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨N₀, hN₀⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 3 : ℝ) < 1)
  let m : ℕ := max N₀ 1
  have hm1 : 1 ≤ m := le_max_right N₀ 1
  have hpow_lt_δ : (1 / 3 : ℝ) ^ (m + 1) < δ := by
    have hle : (1 / 3 : ℝ) ^ (m + 1) ≤ (1 / 3 : ℝ) ^ N₀ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : N₀ ≤ m + 1)
    exact hle.trans_lt hN₀
  let x₀ : Fin 1 → ℝ := fun _ ↦ 1 + (1 / 3 : ℝ) ^ m
  have hx₀_form : ∃ k : ℕ, 1 ≤ k ∧ x₀ 0 = 1 + (1 / 3 : ℝ) ^ k := ⟨m, hm1, rfl⟩
  have hpow_le_third : (1 / 3 : ℝ) ^ m ≤ 1 / 3 := one_third_pow_le_third hm1
  have hpow1_le_ninth : (1 / 3 : ℝ) ^ (m + 1) ≤ 1 / 9 := by
    rw [pow_succ]; linarith
  have hpow_nn : 0 ≤ (1 / 3 : ℝ) ^ m := by positivity
  have hpow1_nn : 0 ≤ (1 / 3 : ℝ) ^ (m + 1) := by positivity
  have hx₀_mem : x₀ ∈ drmpcFeasibleSet mat1 mat1 𝕏 𝕌 𝔻 gainK1 2 := by
    let x₁val : ℝ := 1 + 2 * (1 / 3 : ℝ) ^ (m + 1)
    have hx₁_nn : 0 ≤ x₁val := by dsimp [x₁val]; linarith
    let u_cand : Fin 2 → Fin 1 → ℝ := fun j ↦
      if j.1 = 0 then (fun _ ↦ -(1 / 3 : ℝ) ^ (m + 1)) else (fun _ ↦ -x₁val)
    have hx₁_eq : Matrix.controlTrajectory mat1 mat1 x₀ (extendInputZero u_cand) 1 =
        fun _ ↦ x₁val := by
      rw [controlTrajectory_mat1_1]
      ext i
      fin_cases i
      change 1 + (1 / 3 : ℝ) ^ m + u_cand 0 0 = x₁val
      simp only [u_cand, Fin.val_zero, ↓reduceIte, x₁val]
      rw [pow_succ]; ring
    have hx₂_eq : Matrix.controlTrajectory mat1 mat1 x₀ (extendInputZero u_cand) 2 = 0 := by
      rw [controlTrajectory_mat1_2, ← controlTrajectory_mat1_1, hx₁_eq]
      ext i; simp [u_cand]
    refine ⟨?_, u_cand, fun j ↦ ?_, fun j ↦ ?_, hx₂_eq⟩
    · simp only [Set.mem_ofPred_eq, x₀, 𝕏]
      rw [abs_of_nonneg (by linarith)]
      linarith
    · fin_cases j
      · rw [tightenedInputSet_zero]
        simp only [Set.mem_ofPred_eq, u_cand, ↓reduceIte, 𝕌]
        rw [abs_neg, abs_of_nonneg hpow1_nn]; linarith
      · apply hU1_sub
        simp only [Set.mem_ofPred_eq, u_cand, one_ne_zero, ↓reduceIte, x₁val]
        rw [abs_neg, abs_of_nonneg hx₁_nn]; linarith
    · fin_cases j
      · rw [hx₁_eq]; apply hX1_sub
        simp only [Set.mem_ofPred_eq, x₁val]
        rw [abs_of_nonneg hx₁_nn]; linarith
      · rw [hx₂_eq, tightenedStateSet_of_ge 𝕏 𝔻 mat1 mat1 gainK1 le_rfl (by omega : 1 ≤ 2)]
        exact interior_subset h0X1_int
  have hκx₀ : κ x₀ = fun _ ↦ -(1 / 3 : ℝ) ^ (m + 1) := by
    have hchoose : ∀ h : ∃ k : ℕ, 1 ≤ k ∧ x₀ 0 = 1 + (1 / 3 : ℝ) ^ k,
        Classical.choose h = m := fun h ↦ by
      have hspec := (Classical.choose_spec h).2
      exact one_third_pow_inj (by dsimp [x₀] at hspec; linarith)
    dsimp only [κ]
    rw [dite_eq_left_of_eq_true (eq_true hx₀_form), hchoose]
  let d₀ : Fin 1 → ℝ := fun _ ↦ (1 / 3 : ℝ) ^ (m + 1)
  have hd₀_mem : d₀ ∈ 𝔻 := by
    simp only [Set.mem_ofPred_eq, d₀, 𝔻]
    rw [abs_of_nonneg hpow1_nn]
    linarith
  have hstep_fix : dtStep mat1 mat1 x₀ (κ x₀) d₀ = x₀ := by
    ext i
    fin_cases i
    simp [dtStep_def, mat1, hκx₀, d₀]
  have htraj_fix : ∀ k : ℕ, closedLoopState mat1 mat1 κ x₀ (fun _ ↦ d₀) k = x₀ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [closedLoopState_succ, ih, hstep_fix]
  have hd₀_norm : ‖d₀‖ = (1 / 3 : ℝ) ^ (m + 1) := by
    rw [norm_finOne]
    exact abs_of_nonneg hpow1_nn
  have hmaxd_le : ∀ k : ℕ, Dynamics.disturbanceSup (fun _ : ℕ ↦ d₀) k ≤ (1 / 3 : ℝ) ^ (m + 1) :=
    fun k ↦ Dynamics.disturbanceSup_le _ hpow1_nn fun _ _ ↦ hd₀_norm.le
  have hβ_lim : Tendsto (fun k : ℕ ↦ β ‖x₀‖ (k : ℝ)) atTop (𝓝 0) :=
    (hβ.tendsto_right (norm_nonneg x₀)).comp tendsto_natCast_atTop_atTop
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hβ_lim (1 / 2) (by norm_num)
  have hbound := hiss x₀ (fun _ ↦ d₀) K₀ hx₀_mem (fun _ ↦ hd₀_mem)
  rw [htraj_fix K₀] at hbound
  have hγ_bound : γ (Dynamics.disturbanceSup (fun _ : ℕ ↦ d₀) K₀) < 1 / 2 :=
    hγ_lt _ ⟨Dynamics.disturbanceSup_nonneg _ K₀, (hmaxd_le K₀).trans_lt hpow_lt_δ⟩
  have hβ_bound : β ‖x₀‖ (K₀ : ℝ) < 1 / 2 := by
    have hdist := hK₀ K₀ le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hβ.nonneg (norm_nonneg x₀) (Nat.cast_nonneg K₀))]
      at hdist
    exact hdist
  have hx₀_gt : 1 < ‖x₀‖ := by
    rw [norm_finOne]
    have hpow_pos : (0 : ℝ) < (1 / 3 : ℝ) ^ m := by positivity
    simp only [x₀]
    rw [abs_of_nonneg (by linarith)]
    linarith
  linarith

end DiscontinuousStageCost

/-! ### 3. Continuous stage cost on unbounded polyhedra -/

section UnboundedStageCost

private def bump (m : ℕ) (x : ℝ) : ℝ :=
  max 0 (1 - 4 * (m : ℝ) * |x - (m : ℝ)|)

private noncomputable def notch (m : ℕ) (u : ℝ) : ℝ :=
  min 1 (2 * (m : ℝ) * |u + 1 / (m : ℝ)|)

private noncomputable def contMod (x u : ℝ) : ℝ :=
  if 2 ≤ Nat.floor (x + 1 / 2) then
    bump (Nat.floor (x + 1 / 2)) x * notch (Nat.floor (x + 1 / 2)) u
  else 0

private noncomputable def contCost (x u : Fin 1 → ℝ) : ℝ :=
  ‖x‖ ^ 2 * (1 + 9 * contMod (x 0) (u 0))

private lemma contCost_apply (x u : Fin 1 → ℝ) :
    contCost x u = ‖x‖ ^ 2 * (1 + 9 * contMod (x 0) (u 0)) :=
  rfl

private lemma contMod_of_ge {x u : ℝ} (h : 2 ≤ Nat.floor (x + 1 / 2)) :
    contMod x u = bump (Nat.floor (x + 1 / 2)) x * notch (Nat.floor (x + 1 / 2)) u := by
  dsimp only [contMod]
  exact ite_eq_left_iff.mpr fun h' ↦ absurd h h'

private lemma bump_nonneg (m : ℕ) (x : ℝ) : 0 ≤ bump m x :=
  le_max_left _ _

private lemma bump_le_one (m : ℕ) (x : ℝ) : bump m x ≤ 1 := by
  refine max_le zero_le_one ?_
  have hnn : 0 ≤ 4 * (m : ℝ) * |x - (m : ℝ)| := by positivity
  linarith

private lemma notch_nonneg (m : ℕ) (u : ℝ) : 0 ≤ notch m u :=
  le_min zero_le_one (by positivity)

private lemma notch_le_one (m : ℕ) (u : ℝ) : notch m u ≤ 1 :=
  min_le_left _ _

private lemma contMod_nonneg (x u : ℝ) : 0 ≤ contMod x u := by
  dsimp [contMod]
  split_ifs
  · exact mul_nonneg (bump_nonneg _ _) (notch_nonneg _ _)
  · exact le_rfl

private lemma contMod_le_one (x u : ℝ) : contMod x u ≤ 1 := by
  dsimp [contMod]
  split_ifs
  · calc bump (Nat.floor (x + 1 / 2)) x * notch (Nat.floor (x + 1 / 2)) u
        ≤ 1 * notch (Nat.floor (x + 1 / 2)) u :=
          mul_le_mul_of_nonneg_right (bump_le_one _ _) (notch_nonneg _ _)
      _ = notch (Nat.floor (x + 1 / 2)) u := one_mul _
      _ ≤ 1 := notch_le_one _ _
  · exact zero_le_one

private lemma contCost_bounds (𝕏 𝕌 : Set (Fin 1 → ℝ)) :
    HasStageCostBounds 𝕏 𝕌 contCost (fun r ↦ r ^ 2) (fun r ↦ 10 * r ^ 2) := by
  refine ⟨ODE.isClassKInf_pow two_ne_zero,
    (ODE.isClassKInf_pow two_ne_zero).const_mul (by norm_num), fun x _ u _ ↦ ?_⟩
  have h0 : 0 ≤ contMod (x 0) (u 0) := contMod_nonneg (x 0) (u 0)
  have h1 : contMod (x 0) (u 0) ≤ 1 := contMod_le_one (x 0) (u 0)
  have hx0 : 0 ≤ ‖x‖ ^ 2 := sq_nonneg ‖x‖
  dsimp [contCost]
  constructor <;> nlinarith

private lemma continuous_contMod : Continuous (fun p : ℝ × ℝ ↦ contMod p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x, u⟩
  by_cases hx_low : x < 3 / 2
  · have hnhds : Iio (3 / 2 : ℝ) ×ˢ Set.univ ∈ 𝓝 (x, u) :=
      (isOpen_Iio.prod isOpen_univ).mem_nhds ⟨hx_low, trivial⟩
    refine continuousAt_const.congr (f := fun _ ↦ (0 : ℝ)) ?_
    filter_upwards [hnhds] with ⟨y, v⟩ hy
    have hy_lt : y < 3 / 2 := hy.1
    have hfl : Nat.floor (y + 1 / 2) < 2 :=
      (Nat.floor_lt' (by norm_num)).mpr (by norm_num; linarith)
    symm
    dsimp only [contMod]
    exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (Nat.not_le.mpr hfl)
  · have hx_ge : 3 / 2 ≤ x := not_lt.mp hx_low
    let m : ℕ := Nat.floor (x + 1 / 2)
    have hm2 : 2 ≤ m := Nat.le_floor (by norm_num; linarith)
    have hm_le : (m : ℝ) ≤ x + 1 / 2 := Nat.floor_le (by linarith)
    have hm_lt : x + 1 / 2 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    by_cases hx_mid : (m : ℝ) - 1 / 2 < x
    · have hnhds : Ioo ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2) ×ˢ Set.univ ∈ 𝓝 (x, u) :=
        (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨hx_mid, by linarith⟩, trivial⟩
      have hterm_cont : Continuous (fun q : ℝ × ℝ ↦ bump m q.1 * notch m q.2) := by
        unfold bump notch
        fun_prop
      refine hterm_cont.continuousAt.congr ?_
      filter_upwards [hnhds] with ⟨y, v⟩ hy
      have hfl : Nat.floor (y + 1 / 2) = m :=
        (Nat.floor_eq_iff (by linarith [hy.1.1, show (2 : ℝ) ≤ m by exact_mod_cast hm2])).mpr
          ⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩
      have hfl2 : 2 ≤ Nat.floor (y + 1 / 2) := hfl.symm ▸ hm2
      change bump m y * notch m v = contMod y v
      rw [contMod_of_ge hfl2, hfl]
    · have hx_half : x = (m : ℝ) - 1 / 2 := by linarith
      have hnhds : Ioo ((m : ℝ) - 3 / 4) ((m : ℝ) - 1 / 4) ×ˢ Set.univ ∈ 𝓝 (x, u) :=
        (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨by linarith, by linarith⟩, trivial⟩
      refine continuousAt_const.congr (f := fun _ ↦ (0 : ℝ)) ?_
      filter_upwards [hnhds] with ⟨y, v⟩ hy
      have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      have hy_lo : (m : ℝ) - 3 / 4 < y := hy.1.1
      have hy_hi : y < (m : ℝ) - 1 / 4 := hy.1.2
      have hy_nn : 0 ≤ y + 1 / 2 := by linarith
      symm
      dsimp only [contMod]
      split_ifs with hk2
      · set k := Nat.floor (y + 1 / 2)
        have hk_le : (k : ℝ) ≤ y + 1 / 2 := Nat.floor_le hy_nn
        have hk_lt : y + 1 / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
        have hkm_lo : m - 1 ≤ k := by
          by_contra hlt
          have hk_le' : (k : ℝ) + 1 ≤ (m : ℝ) - 1 := by
            have hkn : k + 1 ≤ m - 1 := by omega
            have hkr : ((k + 1 : ℕ) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hkn
            rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one, Nat.cast_add, Nat.cast_one] at hkr
            exact hkr
          linarith
        have hkm_hi : k ≤ m := by
          by_contra hlt
          have hmk' : (m : ℝ) + 1 ≤ (k : ℝ) := by
            have hmn : m + 1 ≤ k := by omega
            exact_mod_cast hmn
          linarith
        have hbump0 : bump k y = 0 := by
          have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
          have hdist : 1 / 4 < |y - (k : ℝ)| := by
            rcases Nat.eq_or_lt_of_le hkm_hi with hk_eq | hk_lt_m
            · rw [hk_eq, abs_sub_comm, abs_of_pos (by linarith)]
              linarith
            · have hk_eq : k = m - 1 := by omega
              have hkr : (k : ℝ) = (m : ℝ) - 1 := by
                rw [hk_eq, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
              rw [hkr, abs_of_pos (by linarith)]
              linarith
          have hmul : 1 ≤ 4 * (k : ℝ) * |y - (k : ℝ)| := by nlinarith
          simp only [bump, max_eq_left_iff]
          linarith
        simp [hbump0]
      · rfl

private lemma continuous_contCost : Continuous (Function.uncurry contCost) := by
  have hpair : Continuous (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ (p.1 0, p.2 0)) :=
    ((continuous_apply 0).comp continuous_fst).prodMk ((continuous_apply 0).comp continuous_snd)
  have hmod : Continuous (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ contMod (p.1 0) (p.2 0)) :=
    continuous_contMod.comp hpair
  change Continuous fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
    ‖p.1‖ ^ 2 * (1 + 9 * contMod (p.1 0) (p.2 0))
  exact ((continuous_norm.comp continuous_fst).pow 2).mul
    (continuous_const.add (continuous_const.mul hmod))

private lemma contCost_const_eq (a b : ℝ) :
    contCost (fun _ ↦ a) (fun _ ↦ b) = a ^ 2 * (1 + 9 * contMod a b) := by
  rw [contCost_apply, norm_finOne, sq_abs]

private lemma continuous_contCost_const {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun t ↦ contCost (fun _ ↦ f t) (fun _ ↦ g t) := by
  simp_rw [contCost_const_eq]
  exact (hf.pow 2).mul
    (continuous_const.add (continuous_const.mul (continuous_contMod.comp (hf.prodMk hg))))

private lemma not_uniformContinuousOn_contCost :
    ¬ UniformContinuousOn (Function.uncurry contCost)
      ((Set.univ : Set (Fin 1 → ℝ)) ×ˢ (Set.univ : Set (Fin 1 → ℝ))) := by
  intro hunif
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ, hδ, hclose⟩ := hunif 1 zero_lt_one
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (1 / (2 * δ))
  let m : ℕ := max m₀ 2
  have hm2 : 2 ≤ m := le_max_right m₀ 2
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have hm_gt : 1 / (2 * δ) < (m : ℝ) :=
    hm₀.trans_le (by exact_mod_cast le_max_left m₀ 2)
  have hstep_lt : 1 / (2 * (m : ℝ)) < δ := by
    have hm_pos : 0 < (m : ℝ) := by linarith
    rw [div_lt_iff₀ (by positivity)]
    have hmul := (div_lt_iff₀ (by positivity : 0 < 2 * δ)).mp hm_gt
    linarith
  let x : Fin 1 → ℝ := fun _ ↦ (m : ℝ)
  let u₁ : Fin 1 → ℝ := fun _ ↦ -1 / (m : ℝ)
  let u₂ : Fin 1 → ℝ := fun _ ↦ -1 / (m : ℝ) + 1 / (2 * (m : ℝ))
  have hdist : dist (x, u₁) (x, u₂) < δ := by
    rw [Prod.dist_eq, dist_self, dist_eq_norm, norm_finOne]
    have hsub : (u₁ - u₂) 0 = -(1 / (2 * (m : ℝ))) := by simp [u₁, u₂]
    rw [hsub, abs_neg, abs_of_nonneg (by positivity)]
    exact max_lt hδ hstep_lt
  have hmem1 : (x, u₁) ∈ (Set.univ : Set (Fin 1 → ℝ)) ×ˢ (Set.univ : Set (Fin 1 → ℝ)) :=
    ⟨Set.mem_univ _, Set.mem_univ _⟩
  have hmem2 : (x, u₂) ∈ (Set.univ : Set (Fin 1 → ℝ)) ×ˢ (Set.univ : Set (Fin 1 → ℝ)) :=
    ⟨Set.mem_univ _, Set.mem_univ _⟩
  have hdiff := hclose (x, u₁) hmem1 (x, u₂) hmem2 hdist
  have hfl : Nat.floor ((m : ℝ) + 1 / 2) = m :=
    (Nat.floor_eq_iff (by linarith)).mpr ⟨by linarith, by linarith⟩
  have hxnorm : ‖x‖ = (m : ℝ) := by
    rw [norm_finOne]; exact abs_of_nonneg (by linarith)
  have hfl_ge : 2 ≤ Nat.floor (x 0 + 1 / 2) := by
    change 2 ≤ Nat.floor ((m : ℝ) + 1 / 2)
    rw [hfl]
    exact hm2
  have hval1 : contCost x u₁ = (m : ℝ) ^ 2 := by
    have hnotch : notch m (u₁ 0) = 0 := by
      simp [notch, u₁, div_eq_inv_mul]
    rw [contCost_apply, hxnorm, contMod_of_ge hfl_ge]
    change (m : ℝ) ^ 2 * (1 + 9 * (bump (Nat.floor ((m : ℝ) + 1 / 2)) (x 0) *
      notch (Nat.floor ((m : ℝ) + 1 / 2)) (u₁ 0))) = (m : ℝ) ^ 2
    rw [hfl, hnotch, mul_zero, mul_zero, add_zero, mul_one]
  have hval2 : contCost x u₂ = 10 * (m : ℝ) ^ 2 := by
    have hbump : bump m (x 0) = 1 := by simp [bump, x]
    have hnotch : notch m (u₂ 0) = 1 := by
      have harg : u₂ 0 + 1 / (m : ℝ) = 1 / (2 * (m : ℝ)) := by
        simp [u₂]; ring
      rw [notch, harg, abs_of_nonneg (by positivity), min_eq_left_iff]
      exact (mul_one_div_cancel (by positivity)).ge
    rw [contCost_apply, hxnorm, contMod_of_ge hfl_ge]
    change (m : ℝ) ^ 2 * (1 + 9 * (bump (Nat.floor ((m : ℝ) + 1 / 2)) (x 0) *
      notch (Nat.floor ((m : ℝ) + 1 / 2)) (u₂ 0))) = 10 * (m : ℝ) ^ 2
    rw [hfl, hbump, hnotch, mul_one, mul_one]
    ring
  change |contCost x u₁ - contCost x u₂| < 1 at hdiff
  have hm_sq : (4 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  rw [hval1, hval2, abs_of_neg (by linarith)] at hdiff
  linarith

private lemma unbounded_feasible_of_terminal (x₀ : Fin 1 → ℝ) (u : Fin 2 → Fin 1 → ℝ)
    (hu2 : Matrix.controlTrajectory mat1 mat1 x₀ (extendInputZero u) 2 = 0) :
    IsDRMPCFeasible mat1 mat1 Set.univ Set.univ {d | |d 0| ≤ 1} gainK1 2 x₀ u := by
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, hu2⟩
  · fin_cases j
    · rw [tightenedInputSet_zero]; trivial
    · rw [tightenedInputSet_succ_of_lt _ _ gainK1 zero_lt_one, tightenedInputSet_zero,
        Set.mem_pontryaginDiff_iff]
      intro _ _; trivial
  · fin_cases j
    · rw [tightenedStateSet_one, Set.mem_pontryaginDiff_iff]; intro _ _; trivial
    · rw [tightenedStateSet_of_ge _ _ mat1 mat1 gainK1 le_rfl (by omega : 1 ≤ 2),
        tightenedStateSet_one, Set.mem_pontryaginDiff_iff]
      intro _ _; trivial

private lemma unbounded_objective_eq (x₀ : Fin 1 → ℝ) (u : Fin 2 → Fin 1 → ℝ)
    (hu2 : Matrix.controlTrajectory mat1 mat1 x₀ (extendInputZero u) 2 = 0) :
    drmpcObjective contCost mat1 mat1 x₀ u =
      contCost x₀ (fun _ ↦ u 0 0) +
        contCost (fun _ ↦ x₀ 0 + u 0 0) (fun _ ↦ -(x₀ 0 + u 0 0)) := by
  have h2 := congr_fun hu2 0
  rw [controlTrajectory_mat1_2] at h2
  simp only [Pi.add_apply, Pi.zero_apply] at h2
  have hx₁ : Matrix.controlTrajectory mat1 mat1 x₀ (extendInputZero u) 1 =
      fun _ ↦ x₀ 0 + u 0 0 := by
    rw [controlTrajectory_mat1_1]
    ext i; fin_cases i; simp
  have hu₀ : u 0 = fun _ ↦ u 0 0 := by ext i; fin_cases i; rfl
  have hu₁ : u 1 = fun _ ↦ -(x₀ 0 + u 0 0) := by
    ext i; fin_cases i
    change u 1 0 = -(x₀ 0 + u 0 0)
    linarith
  rw [drmpcObjective_def]
  simp only [Fin.sum_univ_two, Matrix.controlTrajectory_zero, Fin.val_zero, Fin.val_one, hx₁]
  conv_lhs => rw [hu₀, hu₁]

private lemma unbounded_aux_continuous (x₀ : Fin 1 → ℝ) :
    Continuous (fun t : ℝ ↦
      contCost x₀ (fun _ ↦ t) + contCost (fun _ ↦ x₀ 0 + t) (fun _ ↦ -(x₀ 0 + t))) := by
  have hx₀_const : x₀ = fun _ ↦ x₀ 0 := by ext i; fin_cases i; rfl
  rw [hx₀_const]
  exact (continuous_contCost_const continuous_const continuous_id).add
    (continuous_contCost_const (continuous_const.add continuous_id)
      (continuous_const.add continuous_id).neg)

private lemma unbounded_exists_optimal (x₀ : Fin 1 → ℝ) :
    ∃ u : Fin 2 → Fin 1 → ℝ,
      IsDRMPCOptimal mat1 mat1 Set.univ Set.univ {d | |d 0| ≤ 1} gainK1 2 contCost x₀ u := by
  let f : ℝ → ℝ := fun t ↦
    contCost x₀ (fun _ ↦ t) + contCost (fun _ ↦ x₀ 0 + t) (fun _ ↦ -(x₀ 0 + t))
  have hf_cont : Continuous f := unbounded_aux_continuous x₀
  let R : ℝ := 5 * ‖x₀‖ + 1
  have ht₀_mem : -x₀ 0 ∈ Set.Icc (-R) R := by
    have hx0 : |x₀ 0| ≤ ‖x₀‖ := (norm_finOne x₀).ge
    rw [Set.mem_Icc, ← abs_le, abs_neg]
    dsimp [R]; linarith [norm_nonneg x₀]
  obtain ⟨t_star, _, ht_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨-x₀ 0, ht₀_mem⟩ hf_cont.continuousOn
  have ht_global : ∀ t : ℝ, f t_star ≤ f t := by
    intro t
    by_cases ht : t ∈ Set.Icc (-R) R
    · exact ht_min ht
    · have hgt : R < |t| := by
        rw [Set.mem_Icc, ← abs_le] at ht
        exact lt_of_not_ge ht
      have hstep_gt : 4 * ‖x₀‖ + 1 < |x₀ 0 + t| := by
        have hx0 : |x₀ 0| ≤ ‖x₀‖ := (norm_finOne x₀).ge
        have htri := abs_sub_abs_le_abs_sub t (-x₀ 0)
        rw [sub_neg_eq_add, add_comm t (x₀ 0), abs_neg] at htri
        dsimp [R] at hgt
        linarith
      have hft_gt : 10 * ‖x₀‖ ^ 2 < f t := by
        have hbounds := (contCost_bounds Set.univ Set.univ).2.2
        have h0_nn : 0 ≤ contCost x₀ (fun _ ↦ t) :=
          (sq_nonneg ‖x₀‖).trans (hbounds x₀ (Set.mem_univ _) _ (Set.mem_univ _)).1
        have h1_ge : ‖(fun _ : Fin 1 ↦ x₀ 0 + t)‖ ^ 2 ≤
            contCost (fun _ ↦ x₀ 0 + t) (fun _ ↦ -(x₀ 0 + t)) :=
          (hbounds _ (Set.mem_univ _) _ (Set.mem_univ _)).1
        rw [norm_finOne, sq_abs] at h1_ge
        have hsq : (4 * ‖x₀‖ + 1) ^ 2 < |x₀ 0 + t| ^ 2 :=
          pow_lt_pow_left₀ hstep_gt (by positivity) two_ne_zero
        rw [sq_abs] at hsq
        have h10 : 10 * ‖x₀‖ ^ 2 < (4 * ‖x₀‖ + 1) ^ 2 := by
          nlinarith [norm_nonneg x₀]
        dsimp [f]
        linarith
      have hft₀_le : f (-x₀ 0) ≤ 10 * ‖x₀‖ ^ 2 := by
        have hzero : contCost (fun _ ↦ x₀ 0 + (-x₀ 0)) (fun _ ↦ -(x₀ 0 + (-x₀ 0))) = 0 := by
          have h0v : (fun _ : Fin 1 ↦ x₀ 0 + (-x₀ 0)) = 0 := by ext _; simp
          rw [h0v]
          simp [contCost]
        have h0_le : contCost x₀ (fun _ ↦ -x₀ 0) ≤ 10 * ‖x₀‖ ^ 2 :=
          ((contCost_bounds Set.univ Set.univ).2.2 x₀ (Set.mem_univ _) _ (Set.mem_univ _)).2
        dsimp [f]
        linarith
      exact (ht_min ht₀_mem).trans (hft₀_le.trans hft_gt.le)
  let u_star : Fin 2 → Fin 1 → ℝ := fun j ↦
    if j.1 = 0 then (fun _ ↦ t_star) else (fun _ ↦ -(x₀ 0 + t_star))
  have hu_star_2 : Matrix.controlTrajectory mat1 mat1 x₀ (extendInputZero u_star) 2 = 0 := by
    rw [controlTrajectory_mat1_2]
    ext i; fin_cases i; simp [u_star]
  refine ⟨u_star, unbounded_feasible_of_terminal x₀ u_star hu_star_2, fun v hv ↦ ?_⟩
  rw [unbounded_objective_eq x₀ u_star hu_star_2, unbounded_objective_eq x₀ v hv.2.2]
  change f t_star ≤ f (v 0 0)
  exact ht_global (v 0 0)

private lemma exists_drmpc_feedback_unbounded :
    ∃ κ : (Fin 1 → ℝ) → (Fin 1 → ℝ),
      IsDRMPCFeedbackLaw mat1 mat1 Set.univ Set.univ {d | |d 0| ≤ 1} gainK1 2 contCost κ := by
  classical
  refine ⟨fun x₀ ↦ Classical.choose (unbounded_exists_optimal x₀) 0, fun x₀ _ ↦ ?_⟩
  exact ⟨Classical.choose (unbounded_exists_optimal x₀),
    Classical.choose_spec (unbounded_exists_optimal x₀), fun _ ↦ rfl⟩

/-- **Sharpness of constraint-set boundedness for Theorem 17**:
even on a 1D controllable system with $M = 1$, $N = 2$, $K_0 = -1$, unbounded polyhedral
constraint sets $\mathbb{X} = \mathbb{R}$, $\mathbb{U} = \mathbb{R}$ (`TauCeti.IsConvexPolyhedron`),
compact polytope disturbance set $\mathbb{D} = [-1, 1]$ with $0 \in \mathrm{int}(\mathbb{X}_1)$
and $0 \in \mathrm{int}(\mathbb{U}_1)$, and a globally continuous stage cost $\ell$ satisfying
Assumption 16 (`HasStageCostBounds`) with $\varepsilon_1(r) = r^2$ and $\varepsilon_2(r) = 10 r^2$,
a DRMPC feedback law $\kappa$ can fail to be input-to-state stable on $\mathcal{X}_2$ when
$\ell$ is not uniformly continuous on $\mathbb{X} \times \mathbb{U}$. -/
theorem exists_not_isDiscreteISSOn_of_unbounded :
    ∃ (A B : Matrix (Fin 1) (Fin 1) ℝ) (hctrl : Matrix.IsControllable A B)
      (K : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ)
      (𝕏 𝕌 𝔻 : Set (Fin 1 → ℝ))
      (ℓ : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ) (ε₁ ε₂ : ℝ → ℝ)
      (κ : (Fin 1 → ℝ) → (Fin 1 → ℝ)),
      deadbeatHorizon A B hctrl = 1 ∧
        IsDeadbeatGainSeq A B 1 K ∧
        Matrix.reachableSubmoduleUpTo A B 2 = ⊤ ∧
        TauCeti.IsConvexPolyhedron 𝕏 ∧ TauCeti.IsConvexPolyhedron 𝕌 ∧ Convex.IsPolytope 𝔻 ∧
        (0 : Fin 1 → ℝ) ∈ interior 𝕏 ∧
        (0 : Fin 1 → ℝ) ∈ interior 𝕌 ∧
        (0 : Fin 1 → ℝ) ∈ interior 𝔻 ∧
        (0 : Fin 1 → ℝ) ∈ interior (tightenedStateSet 𝕏 𝔻 A B K 1) ∧
        (0 : Fin 1 → ℝ) ∈ interior (tightenedInputSet 𝕌 𝔻 K 1) ∧
        HasStageCostBounds 𝕏 𝕌 ℓ ε₁ ε₂ ∧
        Continuous (Function.uncurry ℓ) ∧
        ¬ UniformContinuousOn (Function.uncurry ℓ) (𝕏 ×ˢ 𝕌) ∧
        IsDRMPCFeedbackLaw A B 𝕏 𝕌 𝔻 K 2 ℓ κ ∧
        IsFeedbackRPISet A B κ 𝕏 𝕌 𝔻 (drmpcFeasibleSet A B 𝕏 𝕌 𝔻 K 2) ∧
        ¬ IsDiscreteISSOn A B κ 𝕏 𝕌 𝔻 (drmpcFeasibleSet A B 𝕏 𝕌 𝔻 K 2) := by
  let 𝕏 : Set (Fin 1 → ℝ) := Set.univ
  let 𝕌 : Set (Fin 1 → ℝ) := Set.univ
  let 𝔻 : Set (Fin 1 → ℝ) := {d | |d 0| ≤ 1}
  have h0D : (0 : Fin 1 → ℝ) ∈ 𝔻 := by simp [𝔻]
  have hX1_eq : tightenedStateSet 𝕏 𝔻 mat1 mat1 gainK1 1 = Set.univ := by
    ext x
    rw [tightenedStateSet_one, Set.mem_pontryaginDiff_iff]
    simp [𝕏]
  have hU1_eq : tightenedInputSet 𝕌 𝔻 gainK1 1 = Set.univ := by
    ext u
    rw [tightenedInputSet_succ_of_lt 𝕌 𝔻 gainK1 zero_lt_one, tightenedInputSet_zero,
      Set.mem_pontryaginDiff_iff]
    simp [𝕌]
  have h0X1_int : (0 : Fin 1 → ℝ) ∈ interior (tightenedStateSet 𝕏 𝔻 mat1 mat1 gainK1 1) := by
    rw [hX1_eq, interior_univ]; trivial
  have h0U1_int : (0 : Fin 1 → ℝ) ∈ interior (tightenedInputSet 𝕌 𝔻 gainK1 1) := by
    rw [hU1_eq, interior_univ]; trivial
  have h0U1 : (0 : Fin 1 → ℝ) ∈ tightenedInputSet 𝕌 𝔻 gainK1 1 := interior_subset h0U1_int
  obtain ⟨κ, hκ⟩ := exists_drmpc_feedback_unbounded
  refine ⟨mat1, mat1, mat1_controllable, gainK1, 𝕏, 𝕌, 𝔻, contCost,
    (fun r ↦ r ^ 2), (fun r ↦ 10 * r ^ 2), κ,
    mat1_deadbeatHorizon, gainK1_isDeadbeat, mat1_reachable2,
    TauCeti.isConvexPolyhedron_univ, TauCeti.isConvexPolyhedron_univ, isPolytope_finOne_ball 1,
    by rw [interior_univ]; trivial, by rw [interior_univ]; trivial,
    zero_mem_interior_finOne_ball zero_lt_one, h0X1_int, h0U1_int,
    contCost_bounds 𝕏 𝕌, continuous_contCost, not_uniformContinuousOn_contCost, hκ,
    isFeedbackRPISet_drmpcFeasibleSet gainK1_isDeadbeat le_rfl (by omega) h0D h0U1 hκ, ?_⟩
  rw [isDiscreteISSOn_iff]
  rintro ⟨_, β, γ, hβ, hγ, hiss⟩
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (γ 1)
  let m : ℕ := max m₀ 2
  have hm2 : 2 ≤ m := le_max_right m₀ 2
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have hm_ne : (m : ℝ) ≠ 0 := by linarith
  have hm_gt_γ : γ 1 < (m : ℝ) := hm₀.trans_le (by exact_mod_cast le_max_left m₀ 2)
  let x₀ : Fin 1 → ℝ := fun _ ↦ (m : ℝ)
  have hx₀_mem : x₀ ∈ drmpcFeasibleSet mat1 mat1 𝕏 𝕌 𝔻 gainK1 2 := by
    refine ⟨trivial, fun j ↦ if j.1 = 0 then -x₀ else 0, fun j ↦ ?_, fun j ↦ ?_, ?_⟩
    · fin_cases j
      · rw [tightenedInputSet_zero]; trivial
      · simpa using h0U1
    · fin_cases j
      · rw [hX1_eq]; trivial
      · rw [tightenedStateSet_of_ge 𝕏 𝔻 mat1 mat1 gainK1 le_rfl (by omega : 1 ≤ 2), hX1_eq]
        trivial
    · rw [controlTrajectory_mat1_2]; ext i; simp
  obtain ⟨u_star, hopt, hκ_eq⟩ := hκ x₀ hx₀_mem
  have hκx₀ : κ x₀ = u_star 0 := hκ_eq (by omega)
  let u_cand : Fin 2 → Fin 1 → ℝ := fun j ↦
    if j.1 = 0 then (fun _ ↦ -(1 / (m : ℝ))) else (fun _ ↦ -((m : ℝ) - 1 / (m : ℝ)))
  have hcand_feas : IsDRMPCFeasible mat1 mat1 𝕏 𝕌 𝔻 gainK1 2 x₀ u_cand := by
    refine ⟨fun j ↦ ?_, fun j ↦ ?_, ?_⟩
    · fin_cases j
      · rw [tightenedInputSet_zero]; trivial
      · rw [hU1_eq]; trivial
    · fin_cases j
      · rw [hX1_eq]; trivial
      · rw [tightenedStateSet_of_ge 𝕏 𝔻 mat1 mat1 gainK1 le_rfl (by omega : 1 ≤ 2), hX1_eq]
        trivial
    · rw [controlTrajectory_mat1_2]
      ext i; fin_cases i
      change (m : ℝ) + -(1 / (m : ℝ)) + -((m : ℝ) - 1 / (m : ℝ)) = 0
      ring
  have hfl_m : Nat.floor ((m : ℝ) + 1 / 2) = m :=
    (Nat.floor_eq_iff (by linarith)).mpr ⟨by linarith, by linarith⟩
  have hx₁_eq : Matrix.controlTrajectory mat1 mat1 x₀ (extendInputZero u_cand) 1 =
      fun _ ↦ (m : ℝ) - 1 / (m : ℝ) := by
    rw [controlTrajectory_mat1_1]
    ext i; fin_cases i; simp [x₀, u_cand, sub_eq_add_neg]
  have hxnorm : ‖x₀‖ = (m : ℝ) := by
    rw [norm_finOne]; exact abs_of_nonneg (by linarith)
  have hfl_x₀_ge : 2 ≤ Nat.floor (x₀ 0 + 1 / 2) := by
    change 2 ≤ Nat.floor ((m : ℝ) + 1 / 2)
    rw [hfl_m]
    exact hm2
  have hcand_term0 : contCost x₀ (u_cand 0) = (m : ℝ) ^ 2 := by
    have hnotch : notch m (u_cand 0 0) = 0 := by
      simp [notch, u_cand, div_eq_inv_mul]
    rw [contCost_apply, hxnorm, contMod_of_ge hfl_x₀_ge]
    change (m : ℝ) ^ 2 * (1 + 9 * (bump (Nat.floor ((m : ℝ) + 1 / 2)) (x₀ 0) *
      notch (Nat.floor ((m : ℝ) + 1 / 2)) (u_cand 0 0))) = (m : ℝ) ^ 2
    rw [hfl_m, hnotch, mul_zero, mul_zero, add_zero, mul_one]
  have hcand_term1 :
      contCost (Matrix.controlTrajectory mat1 mat1 x₀ (extendInputZero u_cand) 1) (u_cand 1) =
        ((m : ℝ) - 1 / (m : ℝ)) ^ 2 := by
    rw [hx₁_eq]
    have hinv_le : 1 / (m : ℝ) ≤ 1 / 2 := by
      rw [one_div_le_one_div (by linarith) (by norm_num)]
      exact hm_real
    have hinv_pos : 0 < 1 / (m : ℝ) := by positivity
    have hfl_x₁ : Nat.floor (((m : ℝ) - 1 / (m : ℝ)) + 1 / 2) = m :=
      (Nat.floor_eq_iff (by linarith)).mpr ⟨by linarith, by linarith⟩
    have hbump : bump m ((m : ℝ) - 1 / (m : ℝ)) = 0 := by
      have habs : |(m : ℝ) - 1 / (m : ℝ) - (m : ℝ)| = 1 / (m : ℝ) := by
        rw [show (m : ℝ) - 1 / (m : ℝ) - (m : ℝ) = -(1 / (m : ℝ)) by ring, abs_neg,
          abs_of_pos hinv_pos]
      rw [bump, habs, max_eq_left_iff]
      have hmul : 4 * (m : ℝ) * (1 / (m : ℝ)) = 4 := by
        rw [mul_assoc, mul_one_div_cancel hm_ne, mul_one]
      linarith
    have hx₁_norm : ‖(fun _ : Fin 1 ↦ (m : ℝ) - 1 / (m : ℝ))‖ = (m : ℝ) - 1 / (m : ℝ) := by
      rw [norm_finOne]; exact abs_of_nonneg (by linarith)
    have hfl_x₁_ge : 2 ≤ Nat.floor (((m : ℝ) - 1 / (m : ℝ)) + 1 / 2) := by
      rw [hfl_x₁]; exact hm2
    rw [contCost_apply, hx₁_norm, contMod_of_ge hfl_x₁_ge]
    change ((m : ℝ) - 1 / (m : ℝ)) ^ 2 *
      (1 + 9 * (bump (Nat.floor (((m : ℝ) - 1 / (m : ℝ)) + 1 / 2)) ((m : ℝ) - 1 / (m : ℝ)) *
        notch (Nat.floor (((m : ℝ) - 1 / (m : ℝ)) + 1 / 2)) (u_cand 1 0))) =
      ((m : ℝ) - 1 / (m : ℝ)) ^ 2
    rw [hfl_x₁, hbump, zero_mul, mul_zero, add_zero, mul_one]
  have hcand_lt : drmpcObjective contCost mat1 mat1 x₀ u_cand < 2 * (m : ℝ) ^ 2 := by
    rw [drmpcObjective_def]
    simp only [Fin.sum_univ_two, Matrix.controlTrajectory_zero, Fin.val_zero, Fin.val_one]
    rw [hcand_term0, hcand_term1]
    have hinv_pos : 0 < 1 / (m : ℝ) := by positivity
    have hinv_le : 1 / (m : ℝ) ≤ 1 / 2 := by
      rw [one_div_le_one_div (by linarith) (by norm_num)]
      exact hm_real
    nlinarith
  have hstar_term0_lt : contCost x₀ (u_star 0) < 2 * (m : ℝ) ^ 2 := by
    have hterm1_nn : 0 ≤ contCost
        (Matrix.controlTrajectory mat1 mat1 x₀ (extendInputZero u_star) 1) (u_star 1) :=
      (sq_nonneg _).trans
        (((contCost_bounds 𝕏 𝕌).2.2 _ (Set.mem_univ _) _ (Set.mem_univ _)).1)
    have hobj_le : drmpcObjective contCost mat1 mat1 x₀ u_star ≤
        drmpcObjective contCost mat1 mat1 x₀ u_cand := hopt.2 u_cand hcand_feas
    have hsplit : contCost x₀ (u_star 0) ≤ drmpcObjective contCost mat1 mat1 x₀ u_star := by
      rw [drmpcObjective_def]
      simp only [Fin.sum_univ_two, Matrix.controlTrajectory_zero, Fin.val_zero,
        Fin.val_one]
      linarith
    exact hsplit.trans_lt (hobj_le.trans_lt hcand_lt)
  have hκ_close : |κ x₀ 0 + 1 / (m : ℝ)| < 1 / (2 * (m : ℝ)) := by
    by_contra hge
    have hge' : 1 / (2 * (m : ℝ)) ≤ |u_star 0 0 + 1 / (m : ℝ)| := by
      rw [← hκx₀]; exact not_lt.mp hge
    have hnotch : notch m (u_star 0 0) = 1 := by
      rw [notch, min_eq_left_iff]
      calc (1 : ℝ) = 2 * (m : ℝ) * (1 / (2 * (m : ℝ))) :=
            (mul_one_div_cancel (by positivity)).symm
        _ ≤ 2 * (m : ℝ) * |u_star 0 0 + 1 / (m : ℝ)| :=
            mul_le_mul_of_nonneg_left hge' (by positivity)
    have hbump : bump m (x₀ 0) = 1 := by simp [bump, x₀]
    have hval10 : contCost x₀ (u_star 0) = 10 * (m : ℝ) ^ 2 := by
      rw [contCost_apply, hxnorm, contMod_of_ge hfl_x₀_ge]
      change (m : ℝ) ^ 2 * (1 + 9 * (bump (Nat.floor ((m : ℝ) + 1 / 2)) (x₀ 0) *
        notch (Nat.floor ((m : ℝ) + 1 / 2)) (u_star 0 0))) = 10 * (m : ℝ) ^ 2
      rw [hfl_m, hbump, hnotch, mul_one, mul_one]
      ring
    rw [hval10] at hstar_term0_lt
    have hm_sq : (4 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    linarith
  have hκ_bound : |κ x₀ 0| ≤ 1 := by
    have hinv_le : 1 / (m : ℝ) ≤ 1 / 2 := by
      rw [one_div_le_one_div (by linarith) (by norm_num)]
      exact hm_real
    have htri := abs_add_le (κ x₀ 0 + 1 / (m : ℝ)) (-(1 / (m : ℝ)))
    rw [add_neg_cancel_right, abs_neg,
      abs_of_nonneg (by positivity : 0 ≤ 1 / (m : ℝ))] at htri
    have hhalf : 1 / (2 * (m : ℝ)) ≤ 1 / 4 := by
      rw [one_div_le_one_div (by positivity) (by norm_num)]
      linarith
    linarith
  let d₀ : Fin 1 → ℝ := -(κ x₀)
  have hd₀_mem : d₀ ∈ 𝔻 := by
    simp only [Set.mem_ofPred_eq, d₀, Pi.neg_apply, abs_neg, 𝔻]
    exact hκ_bound
  have hstep_fix : dtStep mat1 mat1 x₀ (κ x₀) d₀ = x₀ := by
    ext i; fin_cases i; simp [dtStep_def, mat1, d₀]
  have htraj_fix : ∀ k : ℕ, closedLoopState mat1 mat1 κ x₀ (fun _ ↦ d₀) k = x₀ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [closedLoopState_succ, ih, hstep_fix]
  have hd₀_norm : ‖d₀‖ ≤ 1 := by
    rw [norm_finOne]
    simpa [d₀] using hκ_bound
  have hmaxd_le : ∀ k : ℕ, Dynamics.disturbanceSup (fun _ : ℕ ↦ d₀) k ≤ 1 :=
    fun k ↦ Dynamics.disturbanceSup_le _ zero_le_one fun _ _ ↦ hd₀_norm
  have hβ_lim : Tendsto (fun k : ℕ ↦ β ‖x₀‖ (k : ℝ)) atTop (𝓝 0) :=
    (hβ.tendsto_right (norm_nonneg x₀)).comp tendsto_natCast_atTop_atTop
  let gap : ℝ := (m : ℝ) - γ 1
  have hgap : 0 < gap := sub_pos.mpr hm_gt_γ
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hβ_lim gap hgap
  have hbound := hiss x₀ (fun _ ↦ d₀) K₀ hx₀_mem (fun _ ↦ hd₀_mem)
  rw [htraj_fix K₀] at hbound
  have hγ_le : γ (Dynamics.disturbanceSup (fun _ : ℕ ↦ d₀) K₀) ≤ γ 1 :=
    hγ.monotoneOn (Dynamics.disturbanceSup_nonneg _ K₀) zero_le_one (hmaxd_le K₀)
  have hβ_lt : β ‖x₀‖ (K₀ : ℝ) < gap := by
    have hdist := hK₀ K₀ le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hβ.nonneg (norm_nonneg x₀) (Nat.cast_nonneg K₀))]
      at hdist
    exact hdist
  linarith

end UnboundedStageCost

end Papers.arxiv_2510_01794
