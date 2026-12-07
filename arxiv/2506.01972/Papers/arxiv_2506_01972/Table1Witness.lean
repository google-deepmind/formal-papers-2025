module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziye Jia, Can Cui, Chao Dong, Qihui Wu,
   Zhuang Ling, Dusit Niyato, Zhu Han, "Distributionally Robust Optimization for Aerial
   Multi-access Edge Computing via Cooperation of UAVs and HAPs", arXiv:2506.01972 (v1),
   https://arxiv.org/abs/2506.01972v1, DOI: https://doi.org/10.1109/TMC.2025.3571023. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_01972.BwoaPenalty
public import Papers.arxiv_2506_01972.WkdDeployment

/-!
# Section V Table I Non-Vacuity Witness (Multi-GU/UAV, Non-Dirac Uncertainty)

Concrete intended-domain joint non-vacuity verification under the exact physical parameters of
Table I and Section V of `arXiv:2506.01972v1`:
- $M = 2$ distinct ground users ($\mathbf{w}_0 \neq \mathbf{w}_1$) and $N = 2$ distinct UAVs
  ($v_0 \neq v_1$) inside the $[0, 1000]^2\text{ m}^2$ deployment region at altitude $100\text{ m}$,
  with HAP at $\varpi_h = (500, 500, 2 \times 10^4)\text{ m}$;
- Exact Table I physical settings including $-174\text{ dBm/Hz}$ noise ($n_0 = 10^{-102/5}$),
  $-23\text{ dB}$ line loss ($L_l = 10^{-23/10}$), $42\text{ dB}$ antenna gain
  ($g_n^h = 10^{21/5}$), task data sizes $L_m \in \{50, 60\}\text{ Mbits}$, and non-zero HAP
  offloading ($\lambda_1^1 = 1$, $\lambda_0^0 = 0$);
- Strictly positive CSI uncertainty $\sigma_m = 0.1 \bar{g}_m^u > 0$ witnessed by symmetric
  non-Dirac Bernoulli distributions in `momentAmbiguitySet 0 (σ m)`;
- Simultaneous satisfaction of WKD deployment fixed-point (`wkdAssign`, `wkdConnectionMatrix`),
  `IsP0Feasible`, `IsP1Feasible`, universal `IsTaskDrccFeasible`, `IsP2Feasible`,
  `IsP3Feasible`, `IsP4Feasible`, and **P5** `Optimization.penaltyFeasibleSet`
  (`bwoaPenaltySum = 0`).

## Main declarations

- `Papers.arxiv_2506_01972.exists_table1_aerial_mec_joint_feasible`: joint multi-user,
  non-Dirac non-vacuity theorem spanning WKD, **P0**, **P1** (with full DRCC), **P2**, **P3**,
  **P4**, and **P5**.

## Source correspondence

- `final.tex`, Section V, Table I. Note that Table I line 561 prints `g_m^h = 42 dB` as a
  subscript typo
  for the UAV-to-HAP antenna gain `g_n^h` introduced in Section III-B, Eq. (12).
-/

public section

namespace Papers.arxiv_2506_01972

open MeasureTheory ProbabilityTheory Real Set PaperLib.Optimization
open scoped BigOperators ENNReal NNReal

section Table1JointWitness

private theorem log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  have h := Real.add_one_lt_exp (show (-(1 / 2 : ℝ)) ≠ 0 by norm_num)
  rw [Real.exp_neg] at h
  have h1 : (1 / 2 : ℝ) < (Real.exp (1 / 2 : ℝ))⁻¹ := by linarith only [h]
  have h2 : Real.exp (1 / 2 : ℝ) < 2 := by
    have hmul := mul_lt_mul_of_pos_left h1 (Real.exp_pos (1 / 2 : ℝ))
    rw [mul_inv_cancel₀ (Real.exp_pos _).ne'] at hmul
    linarith only [hmul]
  exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr h2

/-- Concrete intended-domain joint non-vacuity verification under the physical parameter setting of
Table I and Section V, with $M = 2$ distinct ground users,
$N = 2$ distinct UAVs, non-zero HAP offloading ($\lambda_1^1 = 1$), strictly positive CSI error
deviation $\sigma_m = 0.1 \bar{g}_m^u > 0$, non-Dirac distributions
$P_m \in \mathcal{P}_m(0, \sigma_m)$, WKD cluster fixed point, and joint feasibility of **P0**,
**P1** (including universal `IsTaskDrccFeasible`), **P2**, **P3**, **P4**, and **P5**. -/
theorem exists_table1_aerial_mec_joint_feasible :
    ∃ (w v : Fin 2 → EuclideanSpace ℝ (Fin 2)) (z : Fin 2 → ℝ)
      (ϖ_h : EuclideanSpace ℝ (Fin 3)) (δ lam : Fin 2 → Fin 2 → ℝ)
      (f β e q z_aux s : Fin 2 → ℝ) (P : Fin 2 → Measure ℝ),
      let g0_u : ℝ := (10 : ℝ)⁻¹ ^ 5
      let B_u : ℝ := 5 * 10 ^ 6
      let p_u : ℝ := 1 / 2
      let n_0 : ℝ := (10 : ℝ) ^ (-102 / 5 : ℝ)
      let B_h : ℝ := 5 * 10 ^ 6
      let p_h : ℝ := 2
      let v_c : ℝ := 3 * 10 ^ 8
      let f_c : ℝ := 24 * 10 ^ 8
      let L_l : ℝ := (10 : ℝ) ^ (-23 / 10 : ℝ)
      let k_B : ℝ := 138 * (10 : ℝ)⁻¹ ^ 25
      let T_0 : ℝ := 1000
      let ε_h : ℝ := (10 : ℝ)⁻¹ ^ 28
      let F_max_h : ℝ := 4 * 10 ^ 11
      let E_max_h : ℝ := 20000
      let H : ℝ := 10
      let g_nh : Fin 2 → ℝ := fun _ ↦ (10 : ℝ) ^ (21 / 5 : ℝ)
      let ε_uav : Fin 2 → ℝ := fun _ ↦ (10 : ℝ)⁻¹ ^ 27
      let F_max_uav : Fin 2 → ℝ := fun _ ↦ 8 * 10 ^ 9
      let E_max_uav : Fin 2 → ℝ := fun _ ↦ 200
      let c : Fin 2 → ℝ := fun _ ↦ 300
      let L : Fin 2 → ℝ := ![5 * 10 ^ 7, 6 * 10 ^ 7]
      let T_max : Fin 2 → ℝ := fun _ ↦ 20
      let α : Fin 2 → ℝ := fun _ ↦ 95 / 100
      let gBar_u : Fin 2 → ℝ := idealG2UGain w v z δ g0_u
      let r_h : Fin 2 → ℝ := fun n ↦
        u2hRate B_h p_h (g_nh n) (freeSpaceLoss v_c f_c (uavHapDist v z ϖ_h n)) L_l k_B T_0
      let μ : Fin 2 → ℝ := fun _ ↦ 0
      let σ : Fin 2 → ℝ := fun m ↦ (1 / 10 : ℝ) * gBar_u m
      let ι : Fin 2 → ℝ := wkdTaskWeight (4 / 10) (2 / 10) L c T_max
      w 0 ≠ w 1 ∧ v 0 ≠ v 1 ∧ lam 1 1 = 1 ∧
      z = (fun _ ↦ 100) ∧ ϖ_h 0 = 500 ∧ ϖ_h 1 = 500 ∧ ϖ_h 2 = 20000 ∧
      (∀ m, 0 < σ m) ∧ (∀ m, P m ∈ momentAmbiguitySet (μ m) (σ m)) ∧
      (∀ m, 0 < ι m) ∧
      wkdConnectionMatrix (wkdAssign 100 w ι v) = δ ∧
      wkdLloydStep 100 w ι v (wkdAssign 100 w ι v, v) = (wkdAssign 100 w ι v, v) ∧
      IsP0Feasible P w z ϖ_h g0_u B_u p_u n_0 B_h p_h v_c f_c L_l k_B T_0 ε_h F_max_h E_max_h
        H g_nh ε_uav F_max_uav E_max_uav c L T_max α 0 1000 0 1000 v δ lam f ∧
      IsP1Feasible P B_u p_u n_0 p_h ε_h F_max_h E_max_h H gBar_u r_h ε_uav F_max_uav E_max_uav
        c L T_max α δ lam f ∧
      (∀ m, IsTaskDrccFeasible μ σ B_u p_u n_0 gBar_u δ lam r_h c L f T_max α m) ∧
      IsP2Feasible B_u p_u n_0 p_h ε_h F_max_h E_max_h H gBar_u r_h ε_uav F_max_uav E_max_uav c L
        T_max α μ σ δ lam f β e q z_aux s ∧
      IsP3Feasible B_u p_u n_0 p_h ε_h F_max_h E_max_h gBar_u r_h ε_uav F_max_uav E_max_uav c L
        T_max α μ σ δ lam f β e q z_aux s ∧
      IsP4Feasible B_u p_u n_0 p_h ε_h F_max_h E_max_h H gBar_u r_h ε_uav F_max_uav E_max_uav c L
        T_max α μ σ δ lam f β e q z_aux s ∧
      lam ∈ penaltyFeasibleSet {l : Fin 2 → Fin 2 → ℝ | IsBinaryMatrix l}
        (fun l ↦ bwoaPenaltySum B_u p_u n_0 p_h ε_h F_max_h E_max_h H gBar_u r_h ε_uav F_max_uav
          E_max_uav c L T_max μ δ l f β e q z_aux) := by
  let w0 : EuclideanSpace ℝ (Fin 2) := !₂[200, 300]
  let w1 : EuclideanSpace ℝ (Fin 2) := !₂[800, 700]
  let w : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![w0, w1]
  let v : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![w0, w1]
  let z : Fin 2 → ℝ := fun _ ↦ 100
  let ϖ_h : EuclideanSpace ℝ (Fin 3) := !₂[500, 500, 20000]
  let δ : Fin 2 → Fin 2 → ℝ := fun m n ↦ if m = n then 1 else 0
  let lam : Fin 2 → Fin 2 → ℝ := fun m n ↦ if m = 1 ∧ n = 1 then 1 else 0
  let f : Fin 2 → ℝ := ![2 * 10 ^ 9, 10 ^ 10]
  let g0_u : ℝ := (10 : ℝ)⁻¹ ^ 5
  let B_u : ℝ := 5 * 10 ^ 6
  let p_u : ℝ := 1 / 2
  let n_0 : ℝ := (10 : ℝ) ^ (-102 / 5 : ℝ)
  let B_h : ℝ := 5 * 10 ^ 6
  let p_h : ℝ := 2
  let v_c : ℝ := 3 * 10 ^ 8
  let f_c : ℝ := 24 * 10 ^ 8
  let L_l : ℝ := (10 : ℝ) ^ (-23 / 10 : ℝ)
  let k_B : ℝ := 138 * (10 : ℝ)⁻¹ ^ 25
  let T_0 : ℝ := 1000
  let ε_h : ℝ := (10 : ℝ)⁻¹ ^ 28
  let F_max_h : ℝ := 4 * 10 ^ 11
  let E_max_h : ℝ := 20000
  let H : ℝ := 10
  let g_nh : Fin 2 → ℝ := fun _ ↦ (10 : ℝ) ^ (21 / 5 : ℝ)
  let ε_uav : Fin 2 → ℝ := fun _ ↦ (10 : ℝ)⁻¹ ^ 27
  let F_max_uav : Fin 2 → ℝ := fun _ ↦ 8 * 10 ^ 9
  let E_max_uav : Fin 2 → ℝ := fun _ ↦ 200
  let c : Fin 2 → ℝ := fun _ ↦ 300
  let L : Fin 2 → ℝ := ![5 * 10 ^ 7, 6 * 10 ^ 7]
  let T_max : Fin 2 → ℝ := fun _ ↦ 20
  let α : Fin 2 → ℝ := fun _ ↦ 95 / 100
  let gBar_u : Fin 2 → ℝ := idealG2UGain w v z δ g0_u
  let r_h : Fin 2 → ℝ := fun n ↦
    u2hRate B_h p_h (g_nh n) (freeSpaceLoss v_c f_c (uavHapDist v z ϖ_h n)) L_l k_B T_0
  let μ : Fin 2 → ℝ := fun _ ↦ 0
  let σ : Fin 2 → ℝ := fun m ↦ (1 / 10 : ℝ) * gBar_u m
  let ι : Fin 2 → ℝ := wkdTaskWeight (4 / 10) (2 / 10) L c T_max
  let pHalf : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let P : Fin 2 → Measure ℝ := fun m ↦ bernoulliMeasure (σ m) (-σ m) pHalf
  have hwne : w 0 ≠ w 1 := by
    intro h
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
    norm_num [w, w0, w1] at h0
  have hvne : v 0 ≠ v 1 := hwne
  have hdist_diag : ∀ m : Fin 2, guUavDist w v z m m = 100 := fun m ↦ by
    rw [guUavDist_def]
    fin_cases m <;>
    · dsimp only [w, v, z, w0, w1]
      norm_num
      rw [show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hdist_off : ∀ {m n : Fin 2}, m ≠ n → 500 < guUavDist w v z m n := fun {m n} hne ↦ by
    rw [guUavDist_def]
    refine Real.lt_sqrt_of_sq_lt ?_
    fin_cases m <;> fin_cases n <;> simp at hne <;>
    · dsimp only [w, v, z, w0, w1]
      norm_num
  have hgBar : ∀ m : Fin 2, gBar_u m = (10 : ℝ)⁻¹ ^ 9 := fun m ↦ by
    dsimp [gBar_u]
    rw [idealG2UGain_def, Fin.sum_univ_two]
    fin_cases m
    · simp only [δ, ↓reduceIte, Fin.zero_eta, Fin.isValue, hdist_diag 0, g0_u]
      norm_num
    · simp only [δ, Fin.mk_one, Fin.isValue, ↓reduceIte, hdist_diag 1, g0_u]
      norm_num
  have hσ_pos : ∀ m : Fin 2, 0 < σ m := fun m ↦ by
    dsimp [σ]; rw [hgBar m]; positivity
  have hP_mem : ∀ m : Fin 2, P m ∈ momentAmbiguitySet (μ m) (σ m) := fun m ↦ by
    have : IsProbabilityMeasure (P m) := inferInstance
    have hLp : MemLp id 2 (P m) :=
      (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2
        (integrable_bernoulliMeasure _ _ pHalf fun x ↦ x ^ 2)
    have hmean : (∫ x, x ∂(P m)) = μ m := by
      dsimp [P, μ]; rw [integral_bernoulliMeasure]; simp [pHalf]; ring
    have hvar : variance id (P m) = σ m ^ 2 := by
      rw [variance_eq_integral measurable_id.aemeasurable]
      simp only [id_eq, hmean]
      dsimp [P, μ]; rw [integral_bernoulliMeasure]; simp [pHalf]; ring
    exact mem_momentAmbiguitySet_iff.mpr ⟨inferInstance, hLp, hmean, hvar⟩
  have hι_pos : ∀ m : Fin 2, 0 < ι m := fun m ↦
    wkdTaskWeight_pos (by norm_num) (by norm_num) (by norm_num)
      (by fin_cases m <;> simp [L]) (by norm_num [c]) (by norm_num [T_max])
  have hw_box : ∀ m : Fin 2, w m ∈ wkdDeployBox 0 1000 0 1000 := fun m ↦ by
    rw [mem_wkdDeployBox_iff]
    fin_cases m <;> simp [w, w0, w1] <;> norm_num
  have hv_box : IsUavInDeployBox v 0 1000 0 1000 := by
    rw [isUavInDeployBox_iff_forall_mem]
    exact hw_box
  have hassign_eq : wkdAssign 100 w ι v = fun m : Fin 2 ↦ m := by
    funext m
    have hle := guUavDist_wkdAssign_le 100 w hι_pos v m m
    by_contra hne
    have hlt := hdist_off (Ne.symm hne)
    have hdiag := hdist_diag m
    change guUavDist w v z m (wkdAssign 100 w ι v m) ≤ guUavDist w v z m m at hle
    linarith only [hle, hlt, hdiag]
  have hconn_eq : wkdConnectionMatrix (wkdAssign 100 w ι v) = δ := by
    ext m n
    rw [wkdConnectionMatrix_def, hassign_eq]
    fin_cases m <;> fin_cases n <;> simp [δ]
  have hlloyd_eq :
      wkdLloydStep 100 w ι v (wkdAssign 100 w ι v, v) = (wkdAssign 100 w ι v, v) := by
    rw [wkdLloydStep_def]
    apply Prod.ext
    · rw [lloydGenStep_fst, ← wkdAssign_def]
    · ext n i
      rw [lloydGenStep_snd]
      dsimp only
      rw [← wkdAssign_def, hassign_eq]
      have hfib : clusterFiber (fun m : Fin 2 ↦ m) n = {n} := by
        ext m
        simp [mem_clusterFiber_iff]
      rw [hfib, wkdSafeCentroid_def]
      have hne0 : (∑ m ∈ ({n} : Finset (Fin 2)), ι m) ≠ 0 := by
        simpa using (hι_pos n).ne'
      simp only [hne0, ↓reduceIte]
      rw [wkdCentroid_apply]
      simp only [Finset.sum_singleton]
      rw [mul_div_cancel_left₀ _ (hι_pos n).ne']
  have hn0_pos : 0 < n_0 := Real.rpow_pos_of_pos (by norm_num) _
  have hn0_le : n_0 ≤ (10 : ℝ)⁻¹ ^ 20 := by
    dsimp [n_0]
    rw [inv_pow, ← Real.rpow_natCast (10 : ℝ) 20, ← Real.rpow_neg (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hLl_ge : (10 : ℝ)⁻¹ ^ 3 ≤ L_l := by
    dsimp [L_l]
    rw [inv_pow, ← Real.rpow_natCast (10 : ℝ) 3, ← Real.rpow_neg (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hgnh_ge : ∀ n : Fin 2, (10 : ℝ) ^ 4 ≤ g_nh n := fun _ ↦ by
    dsimp [g_nh]
    rw [← Real.rpow_natCast (10 : ℝ) 4]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have huav_hap_pos : ∀ n : Fin 2, 0 < uavHapDist v z ϖ_h n := fun n ↦
    uavHapDist_pos v z ϖ_h n (by dsimp [z, ϖ_h]; norm_num)
  have huav_hap_le : ∀ n : Fin 2, uavHapDist v z ϖ_h n ≤ 20000 := fun n ↦ by
    rw [uavHapDist_def]
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    fin_cases n <;>
    · dsimp only [v, z, w0, w1, ϖ_h]
      norm_num
  have hrh_ge : ∀ n : Fin 2, 2 * 10 ^ 7 ≤ r_h n := fun n ↦ by
    dsimp [r_h]
    rw [u2hRate_def]
    have hd_pos := huav_hap_pos n
    have hd_le := huav_hap_le n
    have hden_pos : 0 < 4 * Real.pi * uavHapDist v z ϖ_h n * f_c :=
      mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hd_pos) (by dsimp [f_c]; norm_num)
    have hden_lt : 4 * Real.pi * uavHapDist v z ϖ_h n * f_c < 8 * 10 ^ 14 := by
      have hpi : Real.pi ≤ 4 := Real.pi_le_four
      have hfc : f_c = 24 * 10 ^ 8 := rfl
      nlinarith only [hd_pos, hd_le, hpi, hfc]
    have hLs_ge : (10 : ℝ)⁻¹ ^ 13 ≤ freeSpaceLoss v_c f_c (uavHapDist v z ϖ_h n) := by
      rw [freeSpaceLoss_def]
      have hq : (3 * 10 ^ 8 : ℝ) / (8 * 10 ^ 14) <
          v_c / (4 * Real.pi * uavHapDist v z ϖ_h n * f_c) :=
        div_lt_div_of_pos_left (by norm_num) hden_pos hden_lt
      have hnum : (10 : ℝ)⁻¹ ^ 13 ≤ ((3 * 10 ^ 8 : ℝ) / (8 * 10 ^ 14)) ^ 2 := by norm_num
      have hvc_nn : 0 ≤ v_c / (4 * Real.pi * uavHapDist v z ϖ_h n * f_c) :=
        div_nonneg (by dsimp [v_c]; norm_num) hden_pos.le
      have hsq : ((3 * 10 ^ 8 : ℝ) / (8 * 10 ^ 14)) ^ 2 ≤
          (v_c / (4 * Real.pi * uavHapDist v z ϖ_h n * f_c)) ^ 2 :=
        sq_le_sq' (by linarith only [hvc_nn]) hq.le
      exact hnum.trans hsq
    have hkB_pos : 0 < k_B * T_0 * B_h := by dsimp [k_B, T_0, B_h]; positivity
    have hnum_ge : (2 * 10 ^ (-12 : ℤ) : ℝ) ≤
        p_h * g_nh n * freeSpaceLoss v_c f_c (uavHapDist v z ϖ_h n) * L_l := by
      have hp_eq : p_h = 2 := rfl
      have h1 : (10 : ℝ) ^ 4 * (10 : ℝ)⁻¹ ^ 13 ≤
          g_nh n * freeSpaceLoss v_c f_c (uavHapDist v z ϖ_h n) :=
        mul_le_mul (hgnh_ge n) hLs_ge (by positivity) (by positivity)
      have h2 := mul_le_mul h1 hLl_ge (by positivity) (by positivity)
      have h3 : 2 * ((10 : ℝ) ^ 4 * (10 : ℝ)⁻¹ ^ 13 * (10 : ℝ)⁻¹ ^ 3) ≤
          2 * (g_nh n * freeSpaceLoss v_c f_c (uavHapDist v z ϖ_h n) * L_l) :=
        mul_le_mul_of_nonneg_left h2 zero_le_two
      have harith :
          (2 * 10 ^ (-12 : ℤ) : ℝ) = 2 * ((10 : ℝ) ^ 4 * (10 : ℝ)⁻¹ ^ 13 * (10 : ℝ)⁻¹ ^ 3) := by
        norm_num
      rw [hp_eq, harith]
      simpa only [mul_assoc] using h3
    have hkB_le : k_B * T_0 * B_h = 69 * 10 ^ (-15 : ℤ) := by
      dsimp [k_B, T_0, B_h]; norm_num
    have hsnr_ge : (15 : ℝ) ≤
        p_h * g_nh n * freeSpaceLoss v_c f_c (uavHapDist v z ϖ_h n) * L_l / (k_B * T_0 * B_h) := by
      rw [le_div_iff₀ hkB_pos, hkB_le]
      have hcmp : (15 : ℝ) * (69 * 10 ^ (-15 : ℤ)) ≤ 2 * 10 ^ (-12 : ℤ) := by norm_num
      exact hcmp.trans hnum_ge
    have hlogb_ge : (4 : ℝ) ≤
        Real.logb 2 (1 + p_h * g_nh n * freeSpaceLoss v_c f_c (uavHapDist v z ϖ_h n) * L_l /
          (k_B * T_0 * B_h)) := by
      rw [Real.le_logb_iff_rpow_le one_lt_two (by linarith only [hsnr_ge])]
      have h2_4 : (2 : ℝ) ^ (4 : ℝ) = 16 := by norm_num
      linarith only [hsnr_ge, h2_4]
    have hBh_eq : B_h = 5 * 10 ^ 6 := rfl
    nlinarith only [hlogb_ge, hBh_eq]
  have hsnr_g2u_ge : ∀ (m : Fin 2) {Δ : ℝ}, -(1 / 2 : ℝ) * gBar_u m ≤ Δ →
      1024 ≤ 1 + p_u * (gBar_u m + Δ) / (n_0 * B_u) := by
    intro m Δ hΔ
    have hg_ge : (1 / 2 : ℝ) * (10 : ℝ)⁻¹ ^ 9 ≤ gBar_u m + Δ := by
      rw [hgBar m] at hΔ ⊢; linarith only [hΔ]
    have hnB_pos : 0 < n_0 * B_u := mul_pos hn0_pos (by dsimp [B_u]; norm_num)
    have hnB_le : n_0 * B_u ≤ 5 * 10 ^ (-14 : ℤ) := by
      have h := mul_le_mul_of_nonneg_right hn0_le (by dsimp [B_u]; norm_num : 0 ≤ B_u)
      have harith : (10 : ℝ)⁻¹ ^ 20 * B_u = 5 * 10 ^ (-14 : ℤ) := by dsimp [B_u]; norm_num
      exact h.trans_eq harith
    have hdiv_ge : (1023 : ℝ) ≤ p_u * (gBar_u m + Δ) / (n_0 * B_u) := by
      rw [le_div_iff₀ hnB_pos]
      have h1 : (1023 : ℝ) * (n_0 * B_u) ≤ 1023 * (5 * 10 ^ (-14 : ℤ)) :=
        mul_le_mul_of_nonneg_left hnB_le (by norm_num)
      have harith : (1023 : ℝ) * (5 * 10 ^ (-14 : ℤ)) ≤ (1 / 2 : ℝ) * (1 / 2 * (10 : ℝ)⁻¹ ^ 9) := by
        norm_num
      have hp_eq : p_u = 1 / 2 := rfl
      have h2 : (1 / 2 : ℝ) * (1 / 2 * (10 : ℝ)⁻¹ ^ 9) ≤ p_u * (gBar_u m + Δ) := by
        rw [hp_eq]
        exact mul_le_mul_of_nonneg_left hg_ge (by norm_num)
      exact h1.trans (harith.trans h2)
    linarith only [hdiv_ge]
  have hlogb_g2u_ge : ∀ (m : Fin 2) {Δ : ℝ}, -(1 / 2 : ℝ) * gBar_u m ≤ Δ →
      10 ≤ Real.logb 2 (1 + p_u * (gBar_u m + Δ) / (n_0 * B_u)) := by
    intro m Δ hΔ
    have hsnr := hsnr_g2u_ge m hΔ
    rw [Real.le_logb_iff_rpow_le one_lt_two (by linarith only [hsnr])]
    have h2_10 : (2 : ℝ) ^ (10 : ℝ) = 1024 := by norm_num
    linarith only [hsnr, h2_10]
  have hrate_g2u_ge : ∀ (m : Fin 2) {Δ : ℝ}, -(1 / 2 : ℝ) * gBar_u m ≤ Δ →
      5 * 10 ^ 7 ≤ g2uRate B_u p_u n_0 (gBar_u m + Δ) := by
    intro m Δ hΔ
    rw [g2uRate_def]
    have hlogb := hlogb_g2u_ge m hΔ
    have hBu_eq : B_u = 5 * 10 ^ 6 := rfl
    nlinarith only [hlogb, hBu_eq]
  have hg2u_delay_le : ∀ (m : Fin 2) {Δ : ℝ}, -(1 / 2 : ℝ) * gBar_u m ≤ Δ →
      g2uDelay (L m) (g2uRate B_u p_u n_0 (gBar_u m + Δ)) ≤ L m / (5 * 10 ^ 7) := by
    intro m Δ hΔ
    rw [g2uDelay_def]
    exact div_le_div_of_nonneg_left (by fin_cases m <;> norm_num [L])
      (by norm_num) (hrate_g2u_ge m hΔ)
  have hu2h_delay_le : u2hDelay lam L r_h 1 1 ≤ 3 := by
    have hrh1 := hrh_ge 1
    rw [u2hDelay_def, div_le_iff₀ (by linarith only [hrh1])]
    have hL1 : L 1 = 6 * 10 ^ 7 := by simp [L]
    have hlam11 : lam 1 1 = 1 := by simp [lam]
    rw [hL1, hlam11, one_mul]
    linarith only [hrh1]
  have hdelay_event : ∀ (m : Fin 2) {Δ : ℝ}, -(1 / 2 : ℝ) * gBar_u m ≤ Δ →
      IsTaskDelayEvent B_u p_u n_0 gBar_u δ lam r_h c L f T_max m Δ := by
    intro m Δ hΔ
    rw [isTaskDelayEvent_iff]
    refine ⟨by linarith only [hsnr_g2u_ge m hΔ], by linarith only [hrate_g2u_ge m hΔ],
      fun n _ ↦ by linarith only [hrh_ge n], by fin_cases m <;> norm_num [f], ?_⟩
    rw [totalTaskDelay_def, compDelay_def]
    have hg2u := hg2u_delay_le m hΔ
    rcases (Fin.forall_fin_two.mpr ⟨Or.inl rfl, Or.inr rfl⟩ : ∀ i : Fin 2, i = 0 ∨ i = 1) m with
      rfl | rfl
    · have hsum_u2h : (∑ n : Fin 2, lam 0 n * u2hDelay lam L r_h 0 n) = 0 := by
        rw [Fin.sum_univ_two]; simp [lam]
      have hsum_comp1 :
          (∑ n : Fin 2, (δ 0 n - lam 0 n) * (c 0 * L 0 / f 0)) = c 0 * L 0 / f 0 := by
        rw [Fin.sum_univ_two]; simp [δ, lam]
      have hsum_comp2 : (∑ n : Fin 2, lam 0 n * (c 0 * L 0 / f 0)) = 0 := by
        rw [Fin.sum_univ_two]; simp [lam]
      rw [hsum_u2h, hsum_comp1, hsum_comp2]
      have hL0 : L 0 = 5 * 10 ^ 7 := by simp [L]
      have hc0 : c 0 = 300 := rfl
      have hf0 : f 0 = 2 * 10 ^ 9 := by simp [f]
      have hT0 : T_max 0 = 20 := rfl
      rw [hL0] at hg2u
      rw [hc0, hL0, hf0, hT0]
      linarith only [hg2u]
    · have hsum_u2h :
          (∑ n : Fin 2, lam 1 n * u2hDelay lam L r_h 1 n) = u2hDelay lam L r_h 1 1 := by
        rw [Fin.sum_univ_two]; simp [lam]
      have hsum_comp1 : (∑ n : Fin 2, (δ 1 n - lam 1 n) * (c 1 * L 1 / f 1)) = 0 := by
        rw [Fin.sum_univ_two]; simp [δ, lam]
      have hsum_comp2 :
          (∑ n : Fin 2, lam 1 n * (c 1 * L 1 / f 1)) = c 1 * L 1 / f 1 := by
        rw [Fin.sum_univ_two]; simp [lam]
      rw [hsum_u2h, hsum_comp1, hsum_comp2]
      have hL1 : L 1 = 6 * 10 ^ 7 := by simp [L]
      have hc1 : c 1 = 300 := rfl
      have hf1 : f 1 = 10 ^ 10 := by simp [f]
      have hT1 : T_max 1 = 20 := rfl
      rw [hL1] at hg2u
      rw [hc1, hL1, hf1, hT1]
      linarith only [hg2u, hu2h_delay_le]
  have hdrcc : ∀ m : Fin 2,
      IsTaskDrccFeasible μ σ B_u p_u n_0 gBar_u δ lam r_h c L f T_max α m := by
    intro m
    rw [isTaskDrccFeasible_iff]
    intro Q hQ
    rw [isTaskChanceFeasible_iff]
    rcases mem_momentAmbiguitySet_iff.mp hQ with ⟨hprob, hLp, hmean, hvar⟩
    let t := (1 / 2 : ℝ) * gBar_u m
    have ht_pos : 0 < t := by dsimp [t]; rw [hgBar m]; positivity
    have hneg_Lp : MemLp (fun x : ℝ ↦ -x) 2 Q := hLp.neg
    have hcant := add_sq_mul_measureReal_sub_integral_ge_le_variance hneg_Lp ht_pos.le
    have hμm : μ m = 0 := rfl
    have hint_neg : ∫ x, -x ∂Q = 0 := by
      rw [integral_neg, hmean, hμm, neg_zero]
    have hvar_neg : variance (fun x : ℝ ↦ -x) Q = σ m ^ 2 := by
      have heq : (fun x : ℝ ↦ -x) = -id := rfl
      rw [heq, variance_neg]
      exact hvar
    simp_rw [hint_neg, sub_zero] at hcant
    rw [hvar_neg] at hcant
    have ht_eq : t ^ 2 = 25 * σ m ^ 2 := by
      dsimp [t, σ]; rw [hgBar m]; ring
    rw [ht_eq] at hcant
    have hsub_le : (26 : ℝ) * (σ m ^ 2) * Q.real {x : ℝ | t ≤ -x} ≤ σ m ^ 2 := by
      linarith only [hcant]
    have hσ2_pos : 0 < σ m ^ 2 := sq_pos_of_pos (hσ_pos m)
    have htail : Q.real {x : ℝ | t ≤ -x} ≤ 1 / 26 := by
      nlinarith only [hsub_le, hσ2_pos]
    have hset_eq : {x : ℝ | t ≤ -x} = {x : ℝ | x ≤ -t} := by
      ext x; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith only [h]
    rw [hset_eq] at htail
    have hmeas : MeasurableSet {x : ℝ | x ≤ -t} :=
      measurableSet_le measurable_id measurable_const
    have hsub_ev : ({x : ℝ | x ≤ -t})ᶜ ⊆
        {Δ : ℝ | IsTaskDelayEvent B_u p_u n_0 gBar_u δ lam r_h c L f T_max m Δ} := by
      intro Δ hΔ
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hΔ
      dsimp [t] at hΔ
      exact hdelay_event m (by linarith only [hΔ.le] : -(1 / 2 : ℝ) * gBar_u m ≤ Δ)
    have hmono : Q.real ({x : ℝ | x ≤ -t})ᶜ ≤
        Q.real {Δ : ℝ | IsTaskDelayEvent B_u p_u n_0 gBar_u δ lam r_h c L f T_max m Δ} :=
      ENNReal.toReal_mono (measure_ne_top Q _) (measure_mono hsub_ev)
    rw [probReal_compl_eq_one_sub hmeas] at hmono
    have hge : (95 / 100 : ℝ) ≤ 1 - Q.real {x : ℝ | x ≤ -t} := by linarith only [htail]
    have hα_eq : α m = 95 / 100 := rfl
    rw [hα_eq]
    exact hge.trans hmono
  have hflow : IsFlowConserved δ lam := by
    rw [isFlowConserved_iff]; intro m n; fin_cases m <;> fin_cases n <;> simp [δ, lam]
  have hδ_bin : IsBinaryMatrix δ := by
    rw [isBinaryMatrix_iff]; intro m n; fin_cases m <;> fin_cases n <;> simp [δ]
  have hlam_bin : IsBinaryMatrix lam := by
    rw [isBinaryMatrix_iff]; intro m n; fin_cases m <;> fin_cases n <;> simp [lam]
  have hsingle : IsSingleUavAssigned δ := by
    rw [isSingleUavAssigned_iff]; intro m
    fin_cases m <;> dsimp only <;> rw [Fin.sum_univ_two] <;> simp [δ]
  have hhap_cap : IsHapCapacityFeasible lam H := by
    rw [isHapCapacityFeasible_iff, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, lam]
    norm_num [H]
  have huav_freq : IsUavFreqFeasible δ lam f F_max_uav := by
    rw [isUavFreqFeasible_iff]
    intro n
    fin_cases n <;> dsimp only <;> rw [Fin.sum_univ_two] <;>
      simp [δ, lam, f, F_max_uav]; norm_num
  have hhap_freq : IsHapFreqFeasible lam f F_max_h := by
    rw [isHapFreqFeasible_iff, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, lam, f, F_max_h]
    norm_num
  have huav_energy : ∀ n : Fin 2,
      uavProjectedEnergy p_h δ lam ε_uav r_h c L f n ≤ E_max_uav n := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · simp [uavProjectedEnergy_def, u2hEnergy_def, u2hDelay_def, uavTaskCompEnergy_def,
        Fin.sum_univ_two, δ, lam, ε_uav, c, L, f, E_max_uav]
      norm_num
    · have hu2h_e : u2hEnergy p_h lam L r_h 1 1 ≤ 6 := by
        rw [u2hEnergy_def]
        have hp_eq : p_h = 2 := rfl
        rw [hp_eq]
        linarith only [hu2h_delay_le]
      simp only [uavProjectedEnergy_def, Fin.sum_univ_two]
      have hu2h0 : u2hEnergy p_h lam L r_h 0 1 = 0 := by
        rw [u2hEnergy_def, u2hDelay_def]; simp [lam]
      have hzero0 : (δ 0 1 - lam 0 1) * uavTaskCompEnergy δ lam ε_uav c L f 0 = 0 := by
        simp [δ, lam]
      have hzero1 : (δ 1 1 - lam 1 1) * uavTaskCompEnergy δ lam ε_uav c L f 1 = 0 := by
        simp [δ, lam]
      rw [hu2h0, zero_add, hzero0, hzero1, add_zero, add_zero]
      have hE1 : E_max_uav 1 = 200 := rfl
      linarith only [hu2h_e, hE1]
  have hhap_energy : hapTotalEnergy lam ε_h c L f ≤ E_max_h := by
    simp [hapTotalEnergy_def, hapTaskCompEnergy_def, Fin.sum_univ_two, lam, ε_h, c, L, f, E_max_h]
    norm_num
  have hclosed : ∀ m : Fin 2,
      lossTheta B_u p_u n_0 gBar_u L f m * μ m +
        lossThetaZero B_u p_u n_0 gBar_u lam r_h c L f T_max m +
        Real.sqrt (α m / (1 - α m)) * |lossTheta B_u p_u n_0 gBar_u L f m * σ m| < 0 := by
    intro m
    have hμ0 : μ m = 0 := rfl
    rw [hμ0, mul_zero, zero_add]
    have hΔ0 : -(1 / 2 : ℝ) * gBar_u m ≤ 0 := by rw [hgBar m]; norm_num
    have hlogb0 := hlogb_g2u_ge m (Δ := 0) hΔ0
    rw [add_zero] at hlogb0
    have hsnr0 := hsnr_g2u_ge m (Δ := 0) hΔ0
    rw [add_zero] at hsnr0
    have hrate0 : ∀ m' : Fin 2, 5 * 10 ^ 7 ≤
        B_u * Real.logb 2 (1 + p_u * gBar_u m' / (n_0 * B_u)) := fun m' ↦ by
      have h := hrate_g2u_ge m' (Δ := 0) (by rw [hgBar m']; norm_num)
      rwa [add_zero, g2uRate_def] at h
    have hf_pos : ∀ m' : Fin 2, 0 < f m' := fun m' ↦ by fin_cases m' <;> norm_num [f]
    have hBu_pos : 0 < B_u := by dsimp [B_u]; norm_num
    have hpu_pos : 0 < p_u := by dsimp [p_u]; norm_num
    have hg_pos : 0 < gBar_u m := by rw [hgBar m]; positivity
    have hden_g_pos : 0 < n_0 * B_u + p_u * gBar_u m :=
      add_pos (mul_pos hn0_pos hBu_pos) (mul_pos hpu_pos hg_pos)
    have hlog_pos : 0 < Real.log (1 + p_u * gBar_u m / (n_0 * B_u)) :=
      Real.log_pos (by linarith only [hsnr0])
    have hθ0_le : ∀ m' : Fin 2,
        lossThetaZero B_u p_u n_0 gBar_u lam r_h c L f T_max m' ≤ -11 * f m' := by
      refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
      · rw [lossThetaZero_def]
        have hg2u_f : L 0 * f 0 / (B_u * Real.logb 2 (1 + p_u * gBar_u 0 / (n_0 * B_u))) ≤
            f 0 * (L 0 / (5 * 10 ^ 7)) := by
          rw [show L 0 * f 0 / (B_u * Real.logb 2 (1 + p_u * gBar_u 0 / (n_0 * B_u))) =
            f 0 * (L 0 / (B_u * Real.logb 2 (1 + p_u * gBar_u 0 / (n_0 * B_u)))) by ring]
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (by norm_num [L]) (by norm_num) (hrate0 0)) (hf_pos 0).le
        have hsum0 : (∑ n : Fin 2, lam 0 n * L 0 * f 0 / r_h n) = 0 := by
          rw [Fin.sum_univ_two]; simp [lam]
        rw [hsum0]
        have hL0 : L 0 = 5 * 10 ^ 7 := by simp [L]
        have hf0 : f 0 = 2 * 10 ^ 9 := by simp [f]
        have hc0 : c 0 = 300 := rfl
        have hT0 : T_max 0 = 20 := rfl
        rw [hL0, hf0] at hg2u_f
        rw [hc0, hL0, hf0, hT0]
        linarith only [hg2u_f]
      · rw [lossThetaZero_def]
        have hg2u_f : L 1 * f 1 / (B_u * Real.logb 2 (1 + p_u * gBar_u 1 / (n_0 * B_u))) ≤
            f 1 * (L 1 / (5 * 10 ^ 7)) := by
          rw [show L 1 * f 1 / (B_u * Real.logb 2 (1 + p_u * gBar_u 1 / (n_0 * B_u))) =
            f 1 * (L 1 / (B_u * Real.logb 2 (1 + p_u * gBar_u 1 / (n_0 * B_u)))) by ring]
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (by norm_num [L]) (by norm_num) (hrate0 1)) (hf_pos 1).le
        have hsum1 : (∑ n : Fin 2, lam 1 n * L 1 * f 1 / r_h n) = f 1 * (L 1 / r_h 1) := by
          rw [Fin.sum_univ_two]; simp [lam]; ring
        rw [hsum1]
        have hrh1 := hrh_ge 1
        have hu2h_frac : L 1 / r_h 1 ≤ 3 := by
          rw [div_le_iff₀ (by linarith only [hrh1])]
          have hL1 : L 1 = 6 * 10 ^ 7 := by simp [L]
          rw [hL1]; linarith only [hrh1]
        have h1 : f 1 * (L 1 / r_h 1) ≤ 3 * f 1 := by
          have := mul_le_mul_of_nonneg_left hu2h_frac (hf_pos 1).le
          linarith only [this]
        have hL1 : L 1 = 6 * 10 ^ 7 := by simp [L]
        have hf1 : f 1 = 10 ^ 10 := by simp [f]
        have hc1 : c 1 = 300 := rfl
        have hT1 : T_max 1 = 20 := rfl
        rw [hL1, hf1] at hg2u_f
        rw [hL1, hf1] at h1
        rw [hc1, hL1, hf1, hT1]
        linarith only [hg2u_f, h1]
    have hlog_eq : Real.log (1 + p_u * gBar_u m / (n_0 * B_u)) =
        Real.log 2 * Real.logb 2 (1 + p_u * gBar_u m / (n_0 * B_u)) := by
      rw [Real.logb]; field_simp [(Real.log_pos one_lt_two).ne']
    have hlog_ratio : Real.log 2 / Real.log (1 + p_u * gBar_u m / (n_0 * B_u)) ^ 2 ≤ 1 / 50 := by
      rw [hlog_eq]
      have hlog2_pos := Real.log_pos one_lt_two
      have hden_ge : 50 * Real.log 2 ≤
          Real.log 2 ^ 2 * Real.logb 2 (1 + p_u * gBar_u m / (n_0 * B_u)) ^ 2 := by
        have hlb_sq : 100 ≤ Real.logb 2 (1 + p_u * gBar_u m / (n_0 * B_u)) ^ 2 := by
          nlinarith only [hlogb0]
        have h2 : (1 / 2 : ℝ) * 100 ≤
            Real.log 2 * Real.logb 2 (1 + p_u * gBar_u m / (n_0 * B_u)) ^ 2 :=
          mul_le_mul log_two_gt_half.le hlb_sq (by positivity) (by positivity)
        nlinarith only [h2, hlog2_pos]
      have hden_pos : 0 < (Real.log 2 * Real.logb 2 (1 + p_u * gBar_u m / (n_0 * B_u))) ^ 2 :=
        sq_pos_of_pos (mul_pos hlog2_pos (by linarith only [hlogb0]))
      rw [div_le_div_iff₀ hden_pos (by norm_num)]
      nlinarith only [hden_ge]
    have hgain_ratio : p_u * σ m / (n_0 * B_u + p_u * gBar_u m) ≤ 1 / 10 := by
      rw [div_le_iff₀ hden_g_pos]
      have hnB_nn : 0 ≤ n_0 * B_u := mul_nonneg hn0_pos.le hBu_pos.le
      have hσ_eq : p_u * σ m = (1 / 10 : ℝ) * (p_u * gBar_u m) := by dsimp [σ]; ring
      linarith only [hnB_nn, hσ_eq]
    have hθσ_le : |lossTheta B_u p_u n_0 gBar_u L f m * σ m| ≤ f m / 25 := by
      rw [lossTheta_def]
      have hprod :
          (-(L m * f m * Real.log 2 / B_u) *
              (p_u / ((n_0 * B_u + p_u * gBar_u m) *
                Real.log (1 + p_u * gBar_u m / (n_0 * B_u)) ^ 2)) * σ m) =
            -((L m / B_u * f m) *
              (Real.log 2 / Real.log (1 + p_u * gBar_u m / (n_0 * B_u)) ^ 2) *
              (p_u * σ m / (n_0 * B_u + p_u * gBar_u m))) := by
        field_simp [hBu_pos.ne', hden_g_pos.ne', hlog_pos.ne']
      rw [hprod, abs_neg, abs_of_nonneg]
      · have hfm_pos := hf_pos m
        have hLB_le : L m / B_u * f m ≤ 12 * f m := by
          have h1 : L m / B_u ≤ 12 := by fin_cases m <;> norm_num [L, B_u]
          exact mul_le_mul_of_nonneg_right h1 hfm_pos.le
        have h1 : (L m / B_u * f m) *
            (Real.log 2 / Real.log (1 + p_u * gBar_u m / (n_0 * B_u)) ^ 2) ≤
            (12 * f m) * (1 / 50) :=
          mul_le_mul hLB_le hlog_ratio
            (div_nonneg (Real.log_pos one_lt_two).le (sq_nonneg _)) (by linarith only [hfm_pos])
        have h2 : (L m / B_u * f m) *
            (Real.log 2 / Real.log (1 + p_u * gBar_u m / (n_0 * B_u)) ^ 2) *
            (p_u * σ m / (n_0 * B_u + p_u * gBar_u m)) ≤ ((12 * f m) * (1 / 50)) * (1 / 10) :=
          mul_le_mul h1 hgain_ratio
            (div_nonneg (mul_nonneg hpu_pos.le (hσ_pos m).le) hden_g_pos.le)
            (by linarith only [hfm_pos])
        have harith : ((12 * f m) * (1 / 50 : ℝ)) * (1 / 10 : ℝ) ≤ f m / 25 := by
          linarith only [hfm_pos]
        exact h2.trans harith
      · refine mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg
          (by fin_cases m <;> norm_num [L]) hBu_pos.le) (hf_pos m).le)
          (div_nonneg (Real.log_pos one_lt_two).le (sq_nonneg _)))
          (div_nonneg (mul_nonneg hpu_pos.le (hσ_pos m).le) hden_g_pos.le)
    have hsqrt_lt : Real.sqrt (α m / (1 - α m)) < 5 := by
      have hα_eq : α m / (1 - α m) = 19 := by dsimp [α]; norm_num
      rw [hα_eq]
      exact Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    have hprod_lt : Real.sqrt (α m / (1 - α m)) * |lossTheta B_u p_u n_0 gBar_u L f m * σ m| ≤
        f m / 5 := by
      have hmul : Real.sqrt (α m / (1 - α m)) * |lossTheta B_u p_u n_0 gBar_u L f m * σ m| ≤
          5 * (f m / 25) := mul_le_mul hsqrt_lt.le hθσ_le (abs_nonneg _) (by norm_num)
      linarith only [hmul]
    calc
      lossThetaZero B_u p_u n_0 gBar_u lam r_h c L f T_max m +
          Real.sqrt (α m / (1 - α m)) * |lossTheta B_u p_u n_0 gBar_u L f m * σ m|
        ≤ -11 * f m + f m / 5 := add_le_add (hθ0_le m) hprod_lt
      _ < 0 := by linarith only [hf_pos m]
  have hsocp0 : ∃ β₀ e₀ q₀ z₀ s₀ : ℝ,
      IsCvarSocpFeasible (lossTheta B_u p_u n_0 gBar_u L f 0)
        (lossThetaZero B_u p_u n_0 gBar_u lam r_h c L f T_max 0) (μ 0) (σ 0) β₀ e₀ q₀ z₀ s₀ ∧
      cvarSocpObj (α 0) β₀ e₀ s₀ ≤ 0 :=
    (exists_socpFeasible_nonpos_iff_closedForm_lt_zero _ _ _ _ (by norm_num [α])
      (by norm_num [α])).mpr (hclosed 0)
  have hsocp1 : ∃ β₁ e₁ q₁ z₁ s₁ : ℝ,
      IsCvarSocpFeasible (lossTheta B_u p_u n_0 gBar_u L f 1)
        (lossThetaZero B_u p_u n_0 gBar_u lam r_h c L f T_max 1) (μ 1) (σ 1) β₁ e₁ q₁ z₁ s₁ ∧
      cvarSocpObj (α 1) β₁ e₁ s₁ ≤ 0 :=
    (exists_socpFeasible_nonpos_iff_closedForm_lt_zero _ _ _ _ (by norm_num [α])
      (by norm_num [α])).mpr (hclosed 1)
  rcases hsocp0 with ⟨β₀, e₀, q₀, z₀, s₀, hsoc₀, hobj₀⟩
  rcases hsocp1 with ⟨β₁, e₁, q₁, z₁, s₁, hsoc₁, hobj₁⟩
  let β : Fin 2 → ℝ := ![β₀, β₁]
  let e : Fin 2 → ℝ := ![e₀, e₁]
  let q : Fin 2 → ℝ := ![q₀, q₁]
  let z_aux : Fin 2 → ℝ := ![z₀, z₁]
  let s : Fin 2 → ℝ := ![s₀, s₁]
  have hmisocp : ∀ m : Fin 2, IsMisocpDelayFeasible B_u p_u n_0 gBar_u lam r_h c L f T_max α μ σ
      β e q z_aux s m := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · rw [isMisocpDelayFeasible_iff]; exact ⟨hobj₀, hsoc₀⟩
    · rw [isMisocpDelayFeasible_iff]; exact ⟨hobj₁, hsoc₁⟩
  have hP2 : IsP2Feasible B_u p_u n_0 p_h ε_h F_max_h E_max_h H gBar_u r_h ε_uav F_max_uav
      E_max_uav c L T_max α μ σ δ lam f β e q z_aux s := by
    rw [isP2Feasible_def]
    exact ⟨hflow, huav_energy, hhap_energy, hhap_cap, huav_freq, hhap_freq, hlam_bin,
      fun m ↦ by fin_cases m <;> norm_num [f], hmisocp⟩
  rcases (isP2Feasible_iff_isP3Feasible_and_isP4Feasible B_u p_u n_0 p_h ε_h F_max_h E_max_h H
    gBar_u r_h ε_uav F_max_uav E_max_uav c L T_max α μ σ δ lam f β e q z_aux s).mp hP2 with
    ⟨hP3, hP4⟩
  refine ⟨w, v, z, ϖ_h, δ, lam, f, β, e, q, z_aux, s, P,
    hwne, hvne, rfl, rfl, rfl, rfl, rfl, hσ_pos, hP_mem, hι_pos, hconn_eq, hlloyd_eq, ?_, ?_,
    hdrcc, hP2, hP3, hP4, mem_penaltyFeasibleSet_of_isP4Feasible hP4⟩
  · rw [isP0Feasible_def]
    exact ⟨fun m ↦ isTaskDrccFeasible_iff.mp (hdrcc m) (P m) (hP_mem m), hflow, huav_energy,
      hhap_energy, hv_box, hδ_bin, hlam_bin, fun m ↦ by fin_cases m <;> norm_num [f], hsingle,
      hhap_cap, huav_freq, hhap_freq⟩
  · rw [isP1Feasible_def]
    exact ⟨fun m ↦ isTaskDrccFeasible_iff.mp (hdrcc m) (P m) (hP_mem m), hflow, huav_energy,
      hhap_energy, hhap_cap, huav_freq, hhap_freq, hlam_bin,
      fun m ↦ by fin_cases m <;> norm_num [f]⟩

end Table1JointWitness

end Papers.arxiv_2506_01972
