module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: AmirPouya Moeini, Albert Guillén i
   Fàbregas, "Class-Based Expurgation Attains Csiszár's Expurgated Source-Channel Exponent",
   arXiv:2507.03481 (v1), https://arxiv.org/abs/2507.03481. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_03481.StrongDualityAndThreshold

import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# Primal-Domain Partitioned JSCC Expurgation Bounds (`arXiv:2507.03481v3`)

Section III.A primal-domain results for `arXiv:2507.03481v3`:
* `lem_primal_given_slack`: unconditional rate-slack primal partitioned bound.
* `lem_primal_given`: zero-slack Lemma `lem-primal-given` when all Bhattacharyya coefficients
  are nonzero, via discrete Pinsker and convexity of `R ↦ (exExPrime W Q R).toReal`.
* `lem_primal_given_zero_slack_counterexample`: counterexample showing necessity of `hZ` or `δ > 0`.
* `thm_primal_best_partition_witness`, `thm_primal_best_partition`:
  Theorem `thm-primal-best-partition`.
* `primalPartitionExp_eq_of_const_maximizer` and companions: Remark `eq-remark-primal`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter Finset InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2507_03481

/-! ### Unconditional Rate-Slack Primal Partitioned Bound -/

section RateSlackPrimal

private lemma tendsto_log_add_one_sq_div {n : ℕ → ℕ}
    (hn_top : Filter.Tendsto n Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun r ↦ (Real.log ((n r : ℝ) + 1)) ^ 2 / (n r : ℝ))
      Filter.atTop (nhds 0) := by
  have hn_real : Tendsto (fun r ↦ (n r : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp hn_top
  have hsqrt_top : Tendsto (fun r ↦ Real.sqrt (n r : ℝ)) atTop atTop :=
    tendsto_atTop_atTop.2 fun b ↦
      let ⟨N₀, hN₀⟩ := tendsto_atTop_atTop.1 hn_real (max 0 b ^ 2)
      ⟨N₀, fun r hr ↦ (le_max_right 0 b).trans
        ((Real.sqrt_sq (le_max_left 0 b)).symm.trans_le (Real.sqrt_le_sqrt (hN₀ r hr)))⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (tendsto_inv_atTop_zero.comp hsqrt_top).const_mul (16 * Real.sqrt 2))
    (Eventually.of_forall fun _ ↦ div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) ?_
  filter_upwards [hn_top.eventually (eventually_ge_atTop 1)] with r hr
  have hn1 : (1 : ℝ) ≤ (n r : ℝ) := by exact_mod_cast hr
  have hx_pos : (0 : ℝ) < (n r : ℝ) + 1 := by linarith
  have hq_pos : 0 < Real.sqrt (Real.sqrt ((n r : ℝ) + 1)) :=
    Real.sqrt_pos.2 (Real.sqrt_pos.2 hx_pos)
  have hlog_eq :
      Real.log ((n r : ℝ) + 1) = 4 * Real.log (Real.sqrt (Real.sqrt ((n r : ℝ) + 1))) := by
    rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt hx_pos.le]; ring
  have hlog_le : Real.log ((n r : ℝ) + 1) ≤ 4 * Real.sqrt (Real.sqrt ((n r : ℝ) + 1)) := by
    rw [hlog_eq]; linarith [Real.log_le_sub_one_of_pos hq_pos]
  have hsq_le : (Real.log ((n r : ℝ) + 1)) ^ 2 ≤ 16 * Real.sqrt ((n r : ℝ) + 1) :=
    (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog_le 2).trans_eq
      (by rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]; norm_num)
  have hsqrt_le : Real.sqrt ((n r : ℝ) + 1) ≤ Real.sqrt 2 * Real.sqrt (n r : ℝ) :=
    (Real.sqrt_le_sqrt (by linarith)).trans_eq (Real.sqrt_mul (by norm_num) _)
  have hsq_ne : Real.sqrt (n r : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  calc (Real.log ((n r : ℝ) + 1)) ^ 2 / (n r : ℝ)
      ≤ (16 * Real.sqrt 2 * Real.sqrt (n r : ℝ)) / (n r : ℝ) :=
        div_le_div_of_nonneg_right (hsq_le.trans (by linarith)) (by linarith)
    _ = 16 * Real.sqrt 2 * (Real.sqrt (n r : ℝ))⁻¹ := by
        rw [mul_div_assoc]; congr 1
        rw [div_eq_iff (by linarith), eq_comm, inv_mul_eq_iff_eq_mul₀ hsq_ne,
          Real.mul_self_sqrt (by linarith)]

private lemma tendsto_log_add_one_atTop {n : ℕ → ℕ}
    (hn_top : Filter.Tendsto n Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun r ↦ Real.log ((n r : ℝ) + 1)) Filter.atTop Filter.atTop :=
  tendsto_atTop_atTop.2 fun b ↦
    let ⟨N₀, hN₀⟩ := exists_nat_ge (Real.exp b)
    let ⟨R₀, hR₀⟩ := tendsto_atTop_atTop.1 hn_top N₀
    ⟨R₀, fun r hr ↦ by
      have hn_ge : Real.exp b ≤ (n r : ℝ) := hN₀.trans (Nat.cast_le.2 (hR₀ r hr))
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos b) (by linarith)⟩

private lemma sourceExponent_le_discreteKLDiv_of_support_subset {V : Type*} [Fintype V]
    (P_V P_j : PMF V) (hsupp : P_j.support ⊆ P_V.support) :
    sourceExponent (pmfShannonEntropyReal P_j) P_V ≤
      (discreteKLDiv (fun u ↦ (P_j u).toReal) (fun u ↦ (P_V u).toReal) : EReal) := by
  rw [sourceExponent_def, ← klDivPMF_of_support_subset hsupp]
  exact iInf_le (fun Q : {Q : PMF V // pmfShannonEntropyReal P_j ≤ pmfShannonEntropyReal Q} ↦
    klDivPMF Q.1 P_V) ⟨P_j, le_rfl⟩

private lemma min_source_add_exExPrime_coe {V X Y : Type*} [Fintype V] [Fintype X] [Fintype Y]
    (P_V : PMF V) (W : DiscreteChannel X Y) (Q_c : PMF X) (P_j : PMF V)
    {kn M δ B_R : ℝ} (hkn : 0 ≤ kn) (hM : 0 < M) (hδ : 0 ≤ δ) (hBR : 0 ≤ B_R)
    (hRj_le : kn * pmfShannonEntropyReal P_j ≤ B_R) :
    let R_j := kn * pmfShannonEntropyReal P_j
    let s := (min (M : EReal) ((kn : EReal) * sourceExponent (pmfShannonEntropyReal P_j) P_V +
      exExPrime W Q_c (R_j + δ))).toReal
    (s : EReal) = min (M : EReal) ((kn : EReal) * sourceExponent (pmfShannonEntropyReal P_j) P_V +
      exExPrime W Q_c (R_j + δ)) := by
  intro R_j _
  have hex_ge1 : ((exPrime W Q_c 1 - 1 * (R_j + δ) : ℝ) : EReal) ≤ exExPrime W Q_c (R_j + δ) :=
    exExPrime_eq_dual W Q_c _ ▸ le_iSup (fun ρ : {ρ : ℝ // 1 ≤ ρ} ↦
      ((exPrime W Q_c ρ.1 - ρ.1 * (R_j + δ) : ℝ) : EReal)) ⟨1, le_rfl⟩
  have hex_neg : ((-(B_R + δ) : ℝ) : EReal) ≤ exExPrime W Q_c (R_j + δ) :=
    (EReal.coe_le_coe_iff.2 (by linarith [exPrime_nonneg W Q_c 1])).trans hex_ge1
  have hsum_ge : ((-(B_R + δ) : ℝ) : EReal) ≤
      (kn : EReal) * sourceExponent (pmfShannonEntropyReal P_j) P_V +
        exExPrime W Q_c (R_j + δ) := by
    simpa using add_le_add
      (mul_nonneg (EReal.coe_nonneg.2 hkn) (sourceExponent_nonneg _ P_V)) hex_neg
  have hmin_ge : ((-(B_R + δ) : ℝ) : EReal) ≤ min (M : EReal) _ :=
    le_min (EReal.coe_le_coe_iff.2 (by linarith)) hsum_ge
  exact EReal.coe_toReal ((min_le_left _ _).trans_lt (EReal.coe_lt_top M)).ne
    (lt_of_lt_of_le (EReal.bot_lt_coe (-(B_R + δ))) hmin_ge).ne'

private lemma primal_slack_rho_choice {V X Y : Type*} [Fintype V] [Fintype X] [Fintype Y]
    (P_V : PMF V) (W : DiscreteChannel X Y) (Q_c : PMF X) (P_j : PMF V)
    (hsupp : P_j.support ⊆ P_V.support) {kn M δ B_R ε_r : ℝ}
    (hkn : 0 ≤ kn) (hM : 0 < M) (hδ : 0 < δ) (hBR : 0 < B_R) (hε : 0 < ε_r)
    (hRj_le : kn * pmfShannonEntropyReal P_j ≤ B_R) :
    let R_j := kn * pmfShannonEntropyReal P_j
    let ρ_max := 1 + (M + B_R) / δ
    let s_r := (min (M : EReal) ((kn : EReal) * sourceExponent (pmfShannonEntropyReal P_j) P_V +
      exExPrime W Q_c (R_j + δ))).toReal
    let D_j := discreteKLDiv (fun u ↦ (P_j u).toReal) (fun u ↦ (P_V u).toReal)
    ∃ ρ : ℝ, 1 ≤ ρ ∧ ρ ≤ ρ_max ∧ s_r - ε_r ≤ kn * D_j + (exPrime W Q_c ρ - ρ * R_j) := by
  intro R_j ρ_max s_r D_j
  have hD_nn : 0 ≤ D_j := by
    have hkl := klDivPMF_nonneg P_j P_V
    rwa [klDivPMF_of_support_subset hsupp, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hkl
  have he_nn := sourceExponent_nonneg (pmfShannonEntropyReal P_j) P_V
  have he_le := sourceExponent_le_discreteKLDiv_of_support_subset P_V P_j hsupp
  have he_fin : ((sourceExponent (pmfShannonEntropyReal P_j) P_V).toReal : EReal) =
      sourceExponent (pmfShannonEntropyReal P_j) P_V :=
    EReal.coe_toReal (he_le.trans_lt (EReal.coe_lt_top D_j)).ne
      (lt_of_lt_of_le (EReal.bot_lt_coe 0) he_nn).ne'
  have he_r_le : (sourceExponent (pmfShannonEntropyReal P_j) P_V).toReal ≤ D_j := by
    rw [← EReal.coe_le_coe_iff, he_fin]; exact he_le
  have hs_coe := min_source_add_exExPrime_coe P_V W Q_c P_j hkn hM hδ.le hBR.le hRj_le
  have hs_le_M : s_r ≤ M := EReal.coe_le_coe_iff.1 (hs_coe.trans_le (min_le_left _ _))
  let L : ℝ := s_r - kn * D_j
  have hL_le_M : L ≤ M := by have := mul_nonneg hkn hD_nn; dsimp only [L]; linarith
  have hL_le_ex : (L : EReal) ≤ exExPrime W Q_c (R_j + δ) := by
    have hs_le_sum : (s_r : EReal) ≤
        ((kn * (sourceExponent (pmfShannonEntropyReal P_j) P_V).toReal : ℝ) : EReal) +
          exExPrime W Q_c (R_j + δ) := by
      rw [EReal.coe_mul, he_fin]; exact hs_coe.trans_le (min_le_right _ _)
    have hsub1 := EReal.sub_le_sub hs_le_sum
      (le_rfl : ((kn * (sourceExponent (pmfShannonEntropyReal P_j) P_V).toReal : ℝ) : EReal) ≤ _)
    have hadd_sub :
        ((kn * (sourceExponent (pmfShannonEntropyReal P_j) P_V).toReal : ℝ) : EReal) +
          exExPrime W Q_c (R_j + δ) -
          ((kn * (sourceExponent (pmfShannonEntropyReal P_j) P_V).toReal : ℝ) : EReal) =
        exExPrime W Q_c (R_j + δ) := by rw [add_comm]; exact EReal.add_sub_cancel_right
    rw [hadd_sub, ← EReal.coe_sub] at hsub1
    exact (EReal.coe_le_coe_iff.2 (by dsimp only [L]; nlinarith)).trans hsub1
  have hρ_max_gt1 : 1 < ρ_max := by
    dsimp only [ρ_max]; have : 0 < (M + B_R) / δ := div_pos (by linarith) hδ; linarith
  by_cases hlow : L - ε_r ≤ -B_R
  · exact ⟨1, le_rfl, hρ_max_gt1.le, by
      dsimp only [L] at hlow; linarith [exPrime_nonneg W Q_c 1]⟩
  · push Not at hlow
    have hlt_ex : ((L - ε_r : ℝ) : EReal) < exExPrime W Q_c (R_j + δ) :=
      (EReal.coe_lt_coe_iff.2 (by linarith [hε])).trans_le hL_le_ex
    rw [exExPrime_eq_dual, lt_iSup_iff] at hlt_ex
    obtain ⟨⟨ρ_star, hρ_star1⟩, hlt_star⟩ := hlt_ex
    rw [EReal.coe_lt_coe_iff] at hlt_star
    rcases le_or_gt ρ_star ρ_max with hle_max | hgt_max
    · have : 0 < ρ_star * δ := mul_pos (by linarith) hδ
      exact ⟨ρ_star, hρ_star1, hle_max, by dsimp only [L] at hlt_star; linarith⟩
    · refine ⟨ρ_max, hρ_max_gt1.le, le_rfl, ?_⟩
      let θ : ℝ := (ρ_max - 1) / (ρ_star - 1)
      have hden_pos : 0 < ρ_star - 1 := by linarith
      have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hden_pos.le
      have hθ1 : θ ≤ 1 := (div_le_one hden_pos).2 (by linarith)
      have hcomb : (1 - θ) * 1 + θ * ρ_star = ρ_max := by
        dsimp only [θ]; field_simp [hden_pos.ne']; ring
      have hconc := (concaveOn_exPrime W Q_c).2 (Set.mem_Ioi.2 zero_lt_one)
        (Set.mem_Ioi.2 (by linarith : 0 < ρ_star)) (sub_nonneg.2 hθ1) hθ0 (by ring)
      simp only [smul_eq_mul, hcomb] at hconc
      have hlin : (1 - θ) * (exPrime W Q_c 1 - 1 * R_j) +
          θ * (exPrime W Q_c ρ_star - ρ_star * R_j) ≤ exPrime W Q_c ρ_max - ρ_max * R_j := by
        have hr : (1 - θ) * (1 * R_j) + θ * (ρ_star * R_j) = ρ_max * R_j := by nlinarith [hcomb]
        linarith
      have h1 : (1 - θ) * (-B_R) + θ * (-B_R + ρ_star * δ) ≤
          (1 - θ) * (exPrime W Q_c 1 - 1 * R_j) + θ * (exPrime W Q_c ρ_star - ρ_star * R_j) :=
        by gcongr <;> linarith [exPrime_nonneg W Q_c 1]
      have hθ_prod : ρ_max - 1 ≤ θ * ρ_star := by
        dsimp only [θ]; rw [mul_comm, mul_div_assoc', le_div_iff₀ hden_pos]; nlinarith
      have h2 : -B_R + (ρ_max - 1) * δ ≤ (1 - θ) * (-B_R) + θ * (-B_R + ρ_star * δ) := by
        rw [show (1 - θ) * (-B_R) + θ * (-B_R + ρ_star * δ) = -B_R + (θ * ρ_star) * δ by ring]
        nlinarith
      have hM_eq : -B_R + (ρ_max - 1) * δ = M := by
        dsimp only [ρ_max]; field_simp [hδ.ne']; ring
      have hg_max_ge := h2.trans (h1.trans hlin); rw [hM_eq] at hg_max_ge
      dsimp only [L] at hL_le_M; linarith

private theorem lem_primal_given_slack_support
    {V X Y : Type*} [Fintype V] [Nonempty V] [Fintype X] [Nonempty X] [Fintype Y]
    (P_V : PMF V) (W : DiscreteChannel X Y) {t : ℝ} {m : ℕ}
    {k n : ℕ → ℕ} (hk : ∀ r, 0 < k r) (hn : ∀ r, 0 < n r)
    (hn_top : Filter.Tendsto n Filter.atTop Filter.atTop)
    (hrate : Filter.Tendsto (fun r ↦ (k r : ℝ) / (n r : ℝ)) Filter.atTop (nhds t))
    (part : ∀ r, ClassPartition V (k r) m)
    {Q : ℕ → Fin m → PMF X} (hQ : ∀ r c, Q r c ∈ empTypes X (n r)) :
    ∃ (C : ∀ r, JSCCCode V X Y (k r) (n r)) (A : ℕ → ℝ),
      (∀ r v,
        (C r).encoder v ∈ typeClassFin (hn r) (Q r ((part r).assign (empType (hk r) v)))) ∧
      (∀ r, 1 ≤ A r) ∧
      Filter.Tendsto (fun r ↦ Real.log (A r) / (n r : ℝ)) Filter.atTop (nhds 0) ∧
      ∀ (δ M : ℝ), 0 < δ → 0 < M → ∀ᶠ r in Filter.atTop,
        jsccAvgErrProb P_V W (C r) ≤ A r * ∑ c : Fin m, ∑ P_i ∈ (part r).types c,
          @ite ℝ (P_i.support ⊆ P_V.support) (Classical.propDecidable _)
            ((EReal.exp (-(n r : EReal) * min (M : EReal)
              ((((k r : ℝ) / (n r : ℝ) : ℝ) : EReal) *
                sourceExponent (pmfShannonEntropyReal P_i) P_V +
                exExPrime W (Q r c)
                  (((k r : ℝ) / (n r : ℝ)) * pmfShannonEntropyReal P_i + δ)))).toReal)
            0 := by
  classical
  obtain ⟨C, A₀, hC_supp, hA₀_ge1, hA₀_log, hC_bound⟩ :=
    jscc_partition_master_asymp P_V W hk hn hn_top hrate part hQ
  let A : ℕ → ℝ := fun r ↦
    Real.exp 1 * A₀ r * ((n r : ℝ) + 1) ^ (Real.log ((n r : ℝ) + 1) * (Fintype.card X : ℝ))
  have hA_ge1 : ∀ r, 1 ≤ A r := fun r ↦
    have hn1 : (1 : ℝ) ≤ (n r : ℝ) + 1 := by exact_mod_cast Nat.le_add_left 1 (n r)
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (Real.one_le_exp zero_le_one) (hA₀_ge1 r))
      (Real.one_le_rpow hn1 (mul_nonneg (Real.log_nonneg hn1) (Nat.cast_nonneg _)))
  have hA_log : Tendsto (fun r ↦ Real.log (A r) / (n r : ℝ)) atTop (nhds 0) := by
    have hinv : Tendsto (fun r ↦ (1 : ℝ) / (n r : ℝ)) atTop (nhds 0) :=
      (tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hn_top)).congr
        fun r ↦ (one_div _).symm
    have hsum : Tendsto (fun r ↦ 1 / (n r : ℝ) + Real.log (A₀ r) / (n r : ℝ) +
        (Fintype.card X : ℝ) * ((Real.log ((n r : ℝ) + 1)) ^ 2 / (n r : ℝ))) atTop (nhds 0) := by
      simpa using (hinv.add hA₀_log).add ((tendsto_log_add_one_sq_div hn_top).const_mul _)
    refine hsum.congr' (Eventually.of_forall fun r ↦ ?_)
    have hA₀_pos : 0 < A₀ r := by linarith [hA₀_ge1 r]
    have hx_pos : (0 : ℝ) < (n r : ℝ) + 1 := by positivity
    have hpow_pos :
        (0 : ℝ) < ((n r : ℝ) + 1) ^ (Real.log ((n r : ℝ) + 1) * (Fintype.card X : ℝ)) := by
      positivity
    dsimp only [A]
    rw [Real.log_mul (mul_pos (Real.exp_pos 1) hA₀_pos).ne' hpow_pos.ne',
      Real.log_mul (Real.exp_pos 1).ne' hA₀_pos.ne', Real.log_exp, Real.log_rpow hx_pos]; ring
  refine ⟨C, A, hC_supp, hA_ge1, hA_log, fun δ M hδ hM ↦ ?_⟩
  let B_R : ℝ := (t + 1) * Real.log (Fintype.card V : ℝ) + 1
  have hlogV_nn : 0 ≤ Real.log (Fintype.card V : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.2 Fintype.card_pos)
  have hBR_pos : 0 < B_R := by
    have ht0 : 0 ≤ t := ge_of_tendsto hrate
      (Eventually.of_forall fun r ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    dsimp only [B_R]; positivity
  let ρ_max : ℝ := 1 + (M + B_R) / δ
  have hρ_max_ge1 : 1 ≤ ρ_max := by
    dsimp only [ρ_max]; linarith [div_nonneg (add_pos hM hBR_pos).le hδ.le]
  let ρ_choice : ℕ → PMF V → Fin m → ℝ := fun r P_j c ↦
    if h : P_j.support ⊆ P_V.support ∧ ((k r : ℝ) / (n r : ℝ)) * pmfShannonEntropyReal P_j ≤ B_R
    then (primal_slack_rho_choice P_V W (Q r c) P_j h.1
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hM hδ hBR_pos
      (inv_pos.2 (Nat.cast_pos.2 (hn r))) h.2).choose
    else 1
  have hρ_bounds : ∀ᶠ r in atTop, ∀ P_j ∈ empTypes V (k r),
      1 ≤ ρ_choice r P_j ((part r).assign P_j) ∧
      ρ_choice r P_j ((part r).assign P_j) ≤ ρ_max :=
    Eventually.of_forall fun r P_j _ ↦ by
      dsimp only [ρ_choice]; split_ifs with h
      · have hs := (primal_slack_rho_choice P_V W (Q r ((part r).assign P_j)) P_j h.1
          (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hM hδ hBR_pos
          (inv_pos.2 (Nat.cast_pos.2 (hn r))) h.2).choose_spec
        exact ⟨hs.1, hs.2.1⟩
      · exact ⟨le_rfl, hρ_max_ge1⟩
  filter_upwards [hC_bound ρ_choice ρ_max hρ_bounds,
    hrate.eventually (gt_mem_nhds (by linarith : t < t + 1)),
    (tendsto_log_add_one_atTop hn_top).eventually (eventually_ge_atTop ρ_max)]
    with r hCr hrate_r hlog_r
  have hsum_le :
      (∑ c : Fin m, ∑ P_j ∈ (part r).types c,
        @ite ℝ (P_j.support ⊆ P_V.support) (Classical.propDecidable _)
          (((n r + 1 : ℝ) ^ (ρ_choice r P_j c * Fintype.card X)) *
            Real.exp (-(k r : ℝ) *
              discreteKLDiv (fun u ↦ (P_j u).toReal) (fun u ↦ (P_V u).toReal)) *
            Real.exp (-(n r : ℝ) * (exPrime W (Q r c) (ρ_choice r P_j c) -
              ρ_choice r P_j c * ((k r : ℝ) / (n r : ℝ) * pmfShannonEntropyReal P_j)))) 0) ≤
      (Real.exp 1 * ((n r : ℝ) + 1) ^ (Real.log ((n r : ℝ) + 1) * (Fintype.card X : ℝ))) *
        ∑ c : Fin m, ∑ P_i ∈ (part r).types c,
          @ite ℝ (P_i.support ⊆ P_V.support) (Classical.propDecidable _)
            ((EReal.exp (-(n r : EReal) * min (M : EReal)
              ((((k r : ℝ) / (n r : ℝ) : ℝ) : EReal) *
                sourceExponent (pmfShannonEntropyReal P_i) P_V +
                exExPrime W (Q r c)
                  (((k r : ℝ) / (n r : ℝ)) * pmfShannonEntropyReal P_i + δ)))).toReal) 0 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun c _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun P_j _ ↦ ?_
    by_cases hsupp : P_j.support ⊆ P_V.support
    · rw [ite_eq_left hsupp, ite_eq_left hsupp]
      have hkn_nn : 0 ≤ (k r : ℝ) / (n r : ℝ) :=
        div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hRj_le : ((k r : ℝ) / (n r : ℝ)) * pmfShannonEntropyReal P_j ≤ B_R := by
        have := mul_le_mul hrate_r.le (pmfShannonEntropyReal_le_log_card P_j)
          (pmfShannonEntropyReal_nonneg P_j) (by linarith)
        dsimp only [B_R]; linarith
      have hcond : P_j.support ⊆ P_V.support ∧
          ((k r : ℝ) / (n r : ℝ)) * pmfShannonEntropyReal P_j ≤ B_R := ⟨hsupp, hRj_le⟩
      have hρ_eq : ρ_choice r P_j c = (primal_slack_rho_choice P_V W (Q r c) P_j hcond.1 hkn_nn
          hM hδ hBR_pos (inv_pos.2 (Nat.cast_pos.2 (hn r))) hcond.2).choose := by
        dsimp only [ρ_choice]; exact dite_eq_left hcond
      have hspec := (primal_slack_rho_choice P_V W (Q r c) P_j hcond.1 hkn_nn hM hδ hBR_pos
        (inv_pos.2 (Nat.cast_pos.2 (hn r))) hcond.2).choose_spec
      rw [← hρ_eq] at hspec
      have hpoly_le : ((n r + 1 : ℝ) ^ (ρ_choice r P_j c * Fintype.card X)) ≤
          ((n r : ℝ) + 1) ^ (Real.log ((n r : ℝ) + 1) * (Fintype.card X : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.le_add_left 1 (n r))
          (mul_le_mul_of_nonneg_right (hspec.2.1.trans hlog_r) (Nat.cast_nonneg _))
      let kn : ℝ := (k r : ℝ) / (n r : ℝ)
      let R_j : ℝ := kn * pmfShannonEntropyReal P_j
      let s_r : ℝ := (min (M : EReal)
        ((kn : EReal) * sourceExponent (pmfShannonEntropyReal P_j) P_V +
          exExPrime W (Q r c) (R_j + δ))).toReal
      let D_j : ℝ := discreteKLDiv (fun u ↦ (P_j u).toReal) (fun u ↦ (P_V u).toReal)
      have hn_pos : (0 : ℝ) < (n r : ℝ) := Nat.cast_pos.2 (hn r)
      have hexp_le : Real.exp (-(k r : ℝ) * D_j) *
            Real.exp (-(n r : ℝ) *
              (exPrime W (Q r c) (ρ_choice r P_j c) - ρ_choice r P_j c * R_j)) ≤
          Real.exp 1 * Real.exp (-(n r : ℝ) * s_r) := by
        rw [← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.2 ?_
        have hk_eq : (k r : ℝ) = (n r : ℝ) * kn := by dsimp only [kn]; field_simp [hn_pos.ne']
        have hmul_n := mul_le_mul_of_nonneg_left hspec.2.2 hn_pos.le
        have hn_inv : (n r : ℝ) * (n r : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hn_pos.ne'
        rw [hk_eq]; nlinarith
      have hs_coe :=
        min_source_add_exExPrime_coe P_V W (Q r c) P_j hkn_nn hM hδ.le hBR_pos.le hRj_le
      have hexp_eq : Real.exp (-(n r : ℝ) * s_r) =
          (EReal.exp (-(n r : EReal) * min (M : EReal)
            ((kn : EReal) * sourceExponent (pmfShannonEntropyReal P_j) P_V +
              exExPrime W (Q r c) (R_j + δ)))).toReal := by
        rw [← ENNReal.toReal_ofReal (Real.exp_nonneg _), ← EReal.exp_coe,
          show ((-(n r : ℝ) * s_r : ℝ) : EReal) = -(n r : EReal) * (s_r : EReal) by
            rw [← EReal.coe_natCast, ← EReal.coe_neg, ← EReal.coe_mul], hs_coe]
      rw [mul_assoc]
      exact (mul_le_mul hpoly_le hexp_le (by positivity) (by positivity)).trans_eq
        (by rw [hexp_eq]; ring)
    · rw [ite_eq_right hsupp, ite_eq_right hsupp, mul_zero]
  calc jsccAvgErrProb P_V W (C r) ≤ A₀ r * _ := hCr
    _ ≤ A₀ r * _ := mul_le_mul_of_nonneg_left hsum_le (by linarith [hA₀_ge1 r])
    _ = A r * _ := by dsimp only [A]; ring

/-- Unconditional rate-slack primal partitioned bound valid for every discrete channel `W` and
source `P_V`, with subexponential prefactor `A r` independent of `δ` and `M`. -/
theorem lem_primal_given_slack
    {V X Y : Type*} [Fintype V] [Nonempty V] [Fintype X] [Nonempty X] [Fintype Y]
    (P_V : PMF V) (W : DiscreteChannel X Y) {t : ℝ} (_ht : 0 < t)
    {m : ℕ} (_hm : 0 < m) {k n : ℕ → ℕ} (hk : ∀ r, 0 < k r) (hn : ∀ r, 0 < n r)
    (hn_top : Filter.Tendsto n Filter.atTop Filter.atTop)
    (hrate : Filter.Tendsto (fun r ↦ (k r : ℝ) / (n r : ℝ)) Filter.atTop (nhds t))
    (part : ∀ r, ClassPartition V (k r) m)
    {Q : ℕ → Fin m → PMF X} (hQ : ∀ r c, Q r c ∈ empTypes X (n r)) :
    ∃ (C : ∀ r, JSCCCode V X Y (k r) (n r)) (A : ℕ → ℝ),
      (∀ r v,
        (C r).encoder v ∈ typeClassFin (hn r) (Q r ((part r).assign (empType (hk r) v)))) ∧
      (∀ r, 1 ≤ A r) ∧
      Filter.Tendsto (fun r ↦ Real.log (A r) / (n r : ℝ)) Filter.atTop (nhds 0) ∧
      ∀ (δ M : ℝ), 0 < δ → 0 < M → ∀ᶠ r in Filter.atTop,
        jsccAvgErrProb P_V W (C r) ≤ A r * ∑ c : Fin m, ∑ P_i ∈ (part r).types c,
          (EReal.exp (-(n r : EReal) * min (M : EReal)
            ((((k r : ℝ) / (n r : ℝ) : ℝ) : EReal) *
              sourceExponent (pmfShannonEntropyReal P_i) P_V +
              exExPrime W (Q r c)
                (((k r : ℝ) / (n r : ℝ)) * pmfShannonEntropyReal P_i + δ)))).toReal := by
  classical
  obtain ⟨C, A, hC_supp, hA_ge1, hA_log, hbound⟩ :=
    lem_primal_given_slack_support P_V W hk hn hn_top hrate part hQ
  refine ⟨C, A, hC_supp, hA_ge1, hA_log, fun δ M hδ hM ↦ ?_⟩
  filter_upwards [hbound δ M hδ hM] with r hr
  refine hr.trans (mul_le_mul_of_nonneg_left ?_ (by linarith [hA_ge1 r]))
  exact Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ by
    split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]

end RateSlackPrimal

/-! ### Zero-Slack Primal Bound via Discrete Pinsker and Convexity -/

section ZeroSlackPrimal

private lemma discreteKLDiv_l1_le_sqrt {α : Type*} [Fintype α] {P Q : PMF α}
    (hsupp : P.support ⊆ Q.support) :
    ∑ z : α, |(P z).toReal - (Q z).toReal| ≤
      Real.sqrt (2 * discreteKLDiv (fun z ↦ (P z).toReal) (fun z ↦ (Q z).toReal)) := by
  classical
  let _ : MeasurableSpace α := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  let S : Finset α := Finset.univ.filter fun z : α ↦ (Q z).toReal ≤ (P z).toReal
  have hpinsker := TauCeti.two_mul_sq_measureReal_sub_le_klDiv
    (μ := P.toMeasure) (ν := Q.toMeasure) (s := (S : Set α)) MeasurableSet.of_discrete
  have hreal : ∀ R : PMF α, R.toMeasure.real (S : Set α) = ∑ z ∈ S, (R z).toReal := fun R ↦ by
    rw [Measure.real, R.toMeasure_apply_finset, ENNReal.toReal_sum fun _ _ ↦ R.apply_ne_top _]
  have hsplit : ∑ z : α, |(P z).toReal - (Q z).toReal| =
      2 * (P.toMeasure.real (S : Set α) - Q.toMeasure.real (S : Set α)) := by
    rw [hreal P, hreal Q, ← Finset.sum_add_sum_compl S (fun z ↦ |(P z).toReal - (Q z).toReal|)]
    have h1 : ∑ z ∈ S, |(P z).toReal - (Q z).toReal| = ∑ z ∈ S, ((P z).toReal - (Q z).toReal) :=
      Finset.sum_congr rfl fun z hz ↦ abs_of_nonneg (sub_nonneg.2 (Finset.mem_filter.1 hz).2)
    have h2 : ∑ z ∈ Sᶜ, |(P z).toReal - (Q z).toReal| =
        ∑ z ∈ Sᶜ, ((Q z).toReal - (P z).toReal) := Finset.sum_congr rfl fun z hz ↦ by
      have hlt : (P z).toReal < (Q z).toReal := lt_of_not_ge fun hle ↦
        (Finset.mem_compl.1 hz) (Finset.mem_filter.2 ⟨Finset.mem_univ z, hle⟩)
      rw [abs_of_neg (sub_neg.2 hlt)]; ring
    have hP := P.sum_toReal_eq_one; have hQ := Q.sum_toReal_eq_one
    rw [← Finset.sum_add_sum_compl S (fun z ↦ (P z).toReal)] at hP
    rw [← Finset.sum_add_sum_compl S (fun z ↦ (Q z).toReal)] at hQ
    rw [h1, h2, Finset.sum_sub_distrib, Finset.sum_sub_distrib]; linarith
  have hkl_nn : 0 ≤ discreteKLDiv (fun z ↦ (P z).toReal) (fun z ↦ (Q z).toReal) := by
    have hkl := klDivPMF_nonneg P Q
    rwa [klDivPMF_of_support_subset hsupp, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hkl
  have hkl_eq : klDiv P.toMeasure Q.toMeasure =
      ENNReal.ofReal (discreteKLDiv (fun z ↦ (P z).toReal) (fun z ↦ (Q z).toReal)) := by
    have h1 := klDivPMF_eq_sanovRate P Q
    rw [klDivPMF_of_support_subset hsupp] at h1
    change _ = ((klDiv P.toMeasure Q.toMeasure : ℝ≥0∞) : EReal) at h1
    have h2 : ((ENNReal.ofReal (discreteKLDiv (fun z ↦ (P z).toReal)
          (fun z ↦ (Q z).toReal)) : ℝ≥0∞) : EReal) = (klDiv P.toMeasure Q.toMeasure : EReal) := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left hkl_nn]; exact h1
    exact (EReal.coe_ennreal_eq_coe_ennreal_iff.1 h2).symm
  rw [hkl_eq] at hpinsker
  have hle_kl := (ENNReal.ofReal_le_ofReal_iff hkl_nn).1 hpinsker
  have hsq : (∑ z : α, |(P z).toReal - (Q z).toReal|) ^ 2 ≤
      2 * discreteKLDiv (fun z ↦ (P z).toReal) (fun z ↦ (Q z).toReal) := by
    rw [hsplit]; linarith
  simpa only [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] using
    Real.sqrt_le_sqrt hsq

private lemma map_fst_pmfProd {α β : Type*} (Q₁ : PMF α) (Q₂ : PMF β) :
    (Q₁.prod Q₂).map Prod.fst = Q₁ := by
  classical
  ext a
  rw [PMF.map_apply, tsum_prod', tsum_eq_single a (fun x hx ↦ by simp [Ne.symm hx])]
  simp [PMF.prod_apply, ENNReal.tsum_mul_left, Q₂.tsum_coe]

private lemma map_snd_pmfProd {α β : Type*} (Q₁ : PMF α) (Q₂ : PMF β) :
    (Q₁.prod Q₂).map Prod.snd = Q₂ := by
  classical
  ext b
  rw [PMF.map_apply, tsum_prod', tsum_comm, tsum_eq_single b (fun y hy ↦ by simp [Ne.symm hy])]
  simp [PMF.prod_apply, ENNReal.tsum_mul_right, Q₁.tsum_coe]

private lemma pmfMutualInfo_pmfProd {α β : Type*} [Fintype α] [Fintype β]
    (Q₁ : PMF α) (Q₂ : PMF β) : pmfMutualInfo (Q₁.prod Q₂) = 0 := by
  rw [pmfMutualInfo_def, map_fst_pmfProd, map_snd_pmfProd]
  have htr : ∀ z : α × β, (Q₁.prod Q₂ z).toReal = (Q₁ z.1).toReal * (Q₂ z.2).toReal := fun z ↦ by
    rw [PMF.prod_apply, ENNReal.toReal_mul]
  simp_rw [htr, discreteKLDiv_self]

private lemma map_fst_ne_zero {α β : Type*} {P : PMF (α × β)} {a : α} {b : β}
    (h : P (a, b) ≠ 0) : P.map Prod.fst a ≠ 0 := by
  classical
  rw [PMF.map_apply]
  exact ne_of_gt (lt_of_lt_of_le (by simp [pos_iff_ne_zero, h])
    (le_tsum (fun z : α × β ↦ if a = z.1 then P z else 0) (a, b)))

private lemma map_snd_ne_zero {α β : Type*} {P : PMF (α × β)} {a : α} {b : β}
    (h : P (a, b) ≠ 0) : P.map Prod.snd b ≠ 0 := by
  classical
  rw [PMF.map_apply]
  exact ne_of_gt (lt_of_lt_of_le (by simp [pos_iff_ne_zero, h])
    (le_tsum (fun z : α × β ↦ if b = z.2 then P z else 0) (a, b)))

private lemma exExPrime_le_sup_bhattacharyyaDist {X Y : Type*} [Fintype X] [Nonempty X]
    [Fintype Y] (W : DiscreteChannel X Y)
    (hZ : ∀ x x' : X, InformationTheory.bhattacharyyaCoeff W x x' ≠ 0)
    (Q : PMF X) {R : ℝ} (hR : 0 ≤ R) :
    exExPrime W Q R ≤
      ((Finset.univ.sup' Finset.univ_nonempty
        (fun z : X × X ↦ bhattacharyyaDist W z.1 z.2) : ℝ) : EReal) := by
  let d_max := Finset.univ.sup' Finset.univ_nonempty (fun z : X × X ↦ bhattacharyyaDist W z.1 z.2)
  let P₀ := Q.prod Q
  have hP₀_adm : P₀ ∈ admissibleJointSet W Q :=
    (mem_admissibleJointSet_iff W Q P₀).2 ⟨map_fst_pmfProd Q Q, fun x x' _ ↦ hZ x x'⟩
  have hP₀_mi : pmfMutualInfo P₀ ≤ R := by rw [pmfMutualInfo_pmfProd]; exact hR
  rw [exExPrime_def]
  have hle := iInf_le (fun P : {P : PMF (X × X) //
      P ∈ admissibleJointSet W Q ∧ pmfMutualInfo P ≤ R} ↦
    (((∑ x : X, ∑ x' : X, (P.1 (x, x')).toReal * bhattacharyyaDist W x x') +
      pmfMutualInfo P.1 - R : ℝ) : EReal)) ⟨P₀, hP₀_adm, hP₀_mi⟩
  refine hle.trans (EReal.coe_le_coe_iff.2 ?_)
  dsimp only
  rw [pmfMutualInfo_pmfProd]
  have hsum_le : (∑ x : X, ∑ x' : X, (P₀ (x, x')).toReal * bhattacharyyaDist W x x') ≤ d_max := by
    rw [← Fintype.sum_prod_type']
    calc ∑ z : X × X, (P₀ z).toReal * bhattacharyyaDist W z.1 z.2
        ≤ ∑ z : X × X, (P₀ z).toReal * d_max := Finset.sum_le_sum fun z _ ↦
          mul_le_mul_of_nonneg_left (Finset.le_sup'
            (fun z' : X × X ↦ bhattacharyyaDist W z'.1 z'.2) (Finset.mem_univ z))
            ENNReal.toReal_nonneg
      _ = d_max := by rw [← Finset.sum_mul, P₀.sum_toReal_eq_one, one_mul]
  linarith

private lemma coe_toReal_exExPrime {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) (hZ : ∀ x x' : X, InformationTheory.bhattacharyyaCoeff W x x' ≠ 0)
    (Q : PMF X) {R : ℝ} (hR : 0 ≤ R) :
    ((exExPrime W Q R).toReal : EReal) = exExPrime W Q R := by
  have hub := exExPrime_le_sup_bhattacharyyaDist W hZ Q hR
  have hlb : ((exPrime W Q 1 - 1 * R : ℝ) : EReal) ≤ exExPrime W Q R :=
    exExPrime_eq_dual W Q R ▸
      le_iSup (fun ρ : {ρ : ℝ // 1 ≤ ρ} ↦ ((exPrime W Q ρ.1 - ρ.1 * R : ℝ) : EReal)) ⟨1, le_rfl⟩
  exact EReal.coe_toReal (hub.trans_lt (EReal.coe_lt_top _)).ne
    (lt_of_lt_of_le (EReal.bot_lt_coe _) hlb).ne'

private lemma convexOn_toReal_exExPrime {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) (hZ : ∀ x x' : X, InformationTheory.bhattacharyyaCoeff W x x' ≠ 0)
    (Q : PMF X) : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun R ↦ (exExPrime W Q R).toReal) := by
  refine ⟨convex_Ici 0, fun R₁ hR₁ R₂ hR₂ a b ha hb hab ↦ ?_⟩
  change (exExPrime W Q (a * R₁ + b * R₂)).toReal ≤
    a * (exExPrime W Q R₁).toReal + b * (exExPrime W Q R₂).toReal
  have hR₁₂ : 0 ≤ a * R₁ + b * R₂ := by nlinarith [Set.mem_Ici.1 hR₁, Set.mem_Ici.1 hR₂]
  rw [← EReal.coe_le_coe_iff, coe_toReal_exExPrime W hZ Q hR₁₂, exExPrime_eq_dual]
  refine iSup_le fun ⟨ρ, hρ⟩ ↦ EReal.coe_le_coe_iff.2 ?_
  have hpt : ∀ R : ℝ, 0 ≤ R → exPrime W Q ρ - ρ * R ≤ (exExPrime W Q R).toReal := fun R hR ↦ by
    rw [← EReal.coe_le_coe_iff, coe_toReal_exExPrime W hZ Q hR, exExPrime_eq_dual]
    exact le_iSup (fun ρ' : {ρ' : ℝ // 1 ≤ ρ'} ↦ ((exPrime W Q ρ'.1 - ρ'.1 * R : ℝ) : EReal))
      ⟨ρ, hρ⟩
  have h1 := mul_le_mul_of_nonneg_left (hpt R₁ (Set.mem_Ici.1 hR₁)) ha
  have h2 := mul_le_mul_of_nonneg_left (hpt R₂ (Set.mem_Ici.1 hR₂)) hb
  have hE : (a + b) * exPrime W Q ρ = exPrime W Q ρ := by rw [hab, one_mul]
  linarith

private lemma toReal_exExPrime_sub_le {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) (hZ : ∀ x x' : X, InformationTheory.bhattacharyyaCoeff W x x' ≠ 0)
    (Q : PMF X) {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ) :
    let d_max :=
      Finset.univ.sup' Finset.univ_nonempty (fun z : X × X ↦ bhattacharyyaDist W z.1 z.2)
    0 ≤ (exExPrime W Q R).toReal - (exExPrime W Q (R + δ)).toReal ∧
      (exExPrime W Q R).toReal - (exExPrime W Q (R + δ)).toReal ≤
        δ + d_max * Real.sqrt (2 * δ) := by
  classical
  intro d_max
  let f : ℝ → ℝ := fun x ↦ (exExPrime W Q x).toReal
  have hanti : f (R + δ) ≤ f R := by
    rw [← EReal.coe_le_coe_iff, coe_toReal_exExPrime W hZ Q hR,
      coe_toReal_exExPrime W hZ Q (by linarith)]
    exact exExPrime_antitone W Q (by linarith)
  have hslope : f R - f (R + δ) ≤ f 0 - f δ := by
    let α : ℝ := R / (R + δ)
    have hden : 0 < R + δ := by linarith
    have hα1 : α ≤ 1 := (div_le_one hden).2 (by linarith)
    have hc₁ := (convexOn_toReal_exExPrime W hZ Q).2 (Set.mem_Ici.2 le_rfl)
      (Set.mem_Ici.2 hden.le) (sub_nonneg.2 hα1) (div_nonneg hR hden.le) (by ring)
    have hc₂ := (convexOn_toReal_exExPrime W hZ Q).2 (Set.mem_Ici.2 le_rfl)
      (Set.mem_Ici.2 hden.le) (div_nonneg hR hden.le) (sub_nonneg.2 hα1) (by ring)
    have h1 : (1 - α) * 0 + α * (R + δ) = R := by dsimp only [α]; field_simp [hden.ne']; ring
    have h2 : α * 0 + (1 - α) * (R + δ) = δ := by dsimp only [α]; field_simp [hden.ne']; ring
    simp only [smul_eq_mul] at hc₁ hc₂
    change f ((1 - α) * 0 + α * (R + δ)) ≤ (1 - α) * f 0 + α * f (R + δ) at hc₁
    change f (α * 0 + (1 - α) * (R + δ)) ≤ α * f 0 + (1 - α) * f (R + δ) at hc₂
    rw [h1] at hc₁; rw [h2] at hc₂; linarith
  have hdmax_nn : 0 ≤ d_max := by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    exact (bhattacharyyaDist_nonneg W x₀ x₀).trans
      (Finset.le_sup' (fun z : X × X ↦ bhattacharyyaDist W z.1 z.2) (Finset.mem_univ (x₀, x₀)))
  have hf0_sub : f 0 - (δ + d_max * Real.sqrt (2 * δ)) ≤ f δ := by
    rw [← EReal.coe_le_coe_iff, coe_toReal_exExPrime W hZ Q hδ.le, exExPrime_def]
    refine le_iInf fun ⟨P, hP_adm, hP_mi⟩ ↦ EReal.coe_le_coe_iff.2 ?_
    dsimp only
    obtain ⟨hfst, _⟩ := (mem_admissibleJointSet_iff W Q P).1 hP_adm
    let P_prod : PMF (X × X) := Q.prod (P.map Prod.snd)
    have hPp_adm : P_prod ∈ admissibleJointSet W Q := (mem_admissibleJointSet_iff W Q P_prod).2
      ⟨map_fst_pmfProd Q (P.map Prod.snd), fun x x' _ ↦ hZ x x'⟩
    have hPp_mi : pmfMutualInfo P_prod ≤ 0 := by rw [pmfMutualInfo_pmfProd]
    have h0 := iInf_le (fun P' : {P' : PMF (X × X) //
        P' ∈ admissibleJointSet W Q ∧ pmfMutualInfo P' ≤ 0} ↦
      (((∑ x : X, ∑ x' : X, (P'.1 (x, x')).toReal * bhattacharyyaDist W x x') +
        pmfMutualInfo P'.1 - 0 : ℝ) : EReal)) ⟨P_prod, hPp_adm, hPp_mi⟩
    dsimp only at h0
    rw [← exExPrime_def, ← coe_toReal_exExPrime W hZ Q le_rfl, EReal.coe_le_coe_iff,
      pmfMutualInfo_pmfProd, add_zero, sub_zero] at h0
    have hsupp_P : P.support ⊆ P_prod.support := fun ⟨x, x'⟩ hmem ↦ by
      rw [PMF.mem_support_iff] at hmem ⊢
      dsimp only [P_prod]; rw [PMF.prod_apply, ← hfst]
      exact mul_ne_zero (map_fst_ne_zero hmem) (map_snd_ne_zero hmem)
    have hl1 : ∑ z : X × X, |(P z).toReal - (P_prod z).toReal| ≤ Real.sqrt (2 * δ) := by
      have hpins := discreteKLDiv_l1_le_sqrt hsupp_P
      have hkl_eq :
          discreteKLDiv (fun z ↦ (P z).toReal) (fun z ↦ (P_prod z).toReal) = pmfMutualInfo P := by
        rw [pmfMutualInfo_def, hfst]; congr 1; ext ⟨x, x'⟩
        dsimp only [P_prod]; rw [PMF.prod_apply, ENNReal.toReal_mul]
      rw [hkl_eq] at hpins; exact hpins.trans (Real.sqrt_le_sqrt (by linarith))
    have hdiff_dB : (∑ x : X, ∑ x' : X, (P_prod (x, x')).toReal * bhattacharyyaDist W x x') -
        (∑ x : X, ∑ x' : X, (P (x, x')).toReal * bhattacharyyaDist W x x') ≤
        d_max * Real.sqrt (2 * δ) := by
      rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Finset.sum_sub_distrib]
      calc ∑ z : X × X, ((P_prod z).toReal * bhattacharyyaDist W z.1 z.2 -
            (P z).toReal * bhattacharyyaDist W z.1 z.2)
          ≤ ∑ z : X × X, |(P z).toReal - (P_prod z).toReal| * d_max :=
            Finset.sum_le_sum fun z _ ↦ by
              have hd_le := Finset.le_sup'
                (fun z' : X × X ↦ bhattacharyyaDist W z'.1 z'.2) (Finset.mem_univ z)
              calc (P_prod z).toReal * bhattacharyyaDist W z.1 z.2 -
                    (P z).toReal * bhattacharyyaDist W z.1 z.2
                  = ((P_prod z).toReal - (P z).toReal) * bhattacharyyaDist W z.1 z.2 := by ring
                _ ≤ |(P_prod z).toReal - (P z).toReal| * bhattacharyyaDist W z.1 z.2 :=
                    mul_le_mul_of_nonneg_right (le_abs_self _) (bhattacharyyaDist_nonneg W _ _)
                _ = |(P z).toReal - (P_prod z).toReal| * bhattacharyyaDist W z.1 z.2 := by
                    rw [abs_sub_comm]
                _ ≤ |(P z).toReal - (P_prod z).toReal| * d_max :=
                    mul_le_mul_of_nonneg_left hd_le (abs_nonneg _)
        _ = d_max * ∑ z : X × X, |(P z).toReal - (P_prod z).toReal| := by
            rw [← Finset.sum_mul, mul_comm]
        _ ≤ d_max * Real.sqrt (2 * δ) := mul_le_mul_of_nonneg_left hl1 hdmax_nn
    linarith [pmfMutualInfo_nonneg P]
  exact ⟨sub_nonneg.2 hanti, hslope.trans (by linarith)⟩

private lemma discreteKLDiv_le_sum_abs_log_of_support_subset {V : Type*} [Fintype V]
    (P_V P_j : PMF V) (hsupp : P_j.support ⊆ P_V.support) :
    discreteKLDiv (fun v ↦ (P_j v).toReal) (fun v ↦ (P_V v).toReal) ≤
      ∑ v : V, |Real.log (P_V v).toReal| := by
  rw [discreteKLDiv_eq_sum]
  have hsum : (∑ v : V, (P_j v).toReal * Real.log ((P_j v).toReal / (P_V v).toReal)) =
      -pmfShannonEntropyReal P_j + ∑ v : V, (P_j v).toReal * (-Real.log (P_V v).toReal) := by
    rw [pmfShannonEntropyReal_def, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hpj0 : P_j v = 0
    · simp [hpj0]
    · have hpv0 : P_V v ≠ 0 := hsupp ((P_j.mem_support_iff v).2 hpj0)
      rw [Real.log_div (ENNReal.toReal_pos hpj0 (P_j.apply_ne_top v)).ne'
        (ENNReal.toReal_pos hpv0 (P_V.apply_ne_top v)).ne', Real.negMulLog]; ring
  have h2 : ∑ v : V, (P_j v).toReal * (-Real.log (P_V v).toReal) ≤
      ∑ v : V, |Real.log (P_V v).toReal| := Finset.sum_le_sum fun v _ ↦
    (mul_le_mul_of_nonneg_left (neg_le_abs _) ENNReal.toReal_nonneg).trans
      ((mul_le_mul_of_nonneg_right (ENNReal.toReal_mono ENNReal.one_ne_top (P_j.coe_le_one v))
        (abs_nonneg _)).trans_eq (one_mul _))
  linarith [pmfShannonEntropyReal_nonneg P_j]

/-- **Lemma `lem-primal-given`**: under positive pairwise Bhattacharyya overlap
`∀ x x', bhattacharyyaCoeff W x x' ≠ 0`, for any blocklength sequence `(k r, n r)` with
`n r → ∞` and `k r / n r → t > 0`, arbitrary `m`-class partitions `part r`, and codeword
distributions `Q r c ∈ empTypes X (n r)`, there exists a code sequence `C r` with codewords of
type `Q r ((part r).assign (empType (hk r) v))` achieving the zero-slack primal partitioned bound
with `R_i = t * H(P_i)`. -/
theorem lem_primal_given
    {V X Y : Type*} [Fintype V] [Nonempty V] [Fintype X] [Nonempty X] [Fintype Y]
    (P_V : PMF V) (W : DiscreteChannel X Y)
    (hZ : ∀ x x' : X, InformationTheory.bhattacharyyaCoeff W x x' ≠ 0)
    {t : ℝ} (ht : 0 < t) {m : ℕ} (_hm : 0 < m)
    {k n : ℕ → ℕ} (hk : ∀ r, 0 < k r) (hn : ∀ r, 0 < n r)
    (hn_top : Filter.Tendsto n Filter.atTop Filter.atTop)
    (hrate : Filter.Tendsto (fun r ↦ (k r : ℝ) / (n r : ℝ)) Filter.atTop (nhds t))
    (part : ∀ r, ClassPartition V (k r) m)
    {Q : ℕ → Fin m → PMF X} (hQ : ∀ r c, Q r c ∈ empTypes X (n r)) :
    ∃ (C : ∀ r, JSCCCode V X Y (k r) (n r)),
      (∀ r v,
        (C r).encoder v ∈ typeClassFin (hn r) (Q r ((part r).assign (empType (hk r) v)))) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ r in Filter.atTop,
        jsccAvgErrProb P_V W (C r) ≤ Real.exp ((n r : ℝ) * ε) *
          ∑ c : Fin m, ∑ P_i ∈ (part r).types c,
            (EReal.exp (-(n r : EReal) *
              ((t : EReal) * sourceExponent (pmfShannonEntropyReal P_i) P_V +
                exExPrime W (Q r c) (t * pmfShannonEntropyReal P_i)))).toReal := by
  classical
  obtain ⟨C, A, hC_supp, hA_ge1, hA_log, hslack⟩ :=
    lem_primal_given_slack_support P_V W hk hn hn_top hrate part hQ
  refine ⟨C, hC_supp, fun ε hε ↦ ?_⟩
  let d_max := Finset.univ.sup' Finset.univ_nonempty (fun z : X × X ↦ bhattacharyyaDist W z.1 z.2)
  have hdmax_nn : 0 ≤ d_max := by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    exact (bhattacharyyaDist_nonneg W x₀ x₀).trans
      (Finset.le_sup' (fun z : X × X ↦ bhattacharyyaDist W z.1 z.2) (Finset.mem_univ (x₀, x₀)))
  let M_src : ℝ := ∑ v : V, |Real.log (P_V v).toReal|
  have hMsrc_nn : 0 ≤ M_src := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let M : ℝ := (t + 1) * M_src + d_max + 1
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  let δ : ℝ := min (ε / 8) ((ε / (8 * (d_max + 1))) ^ 2 / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_cont : δ + d_max * Real.sqrt (2 * δ) ≤ ε / 4 := by
    have hδ1 : δ ≤ ε / 8 := min_le_left _ _
    have h2δ : 2 * δ ≤ (ε / (8 * (d_max + 1))) ^ 2 := by
      linarith [min_le_right (ε / 8) ((ε / (8 * (d_max + 1))) ^ 2 / 2)]
    have hsqrt : Real.sqrt (2 * δ) ≤ ε / (8 * (d_max + 1)) :=
      (Real.sqrt_le_sqrt h2δ).trans_eq (Real.sqrt_sq (by positivity))
    have hdm : d_max * Real.sqrt (2 * δ) ≤ ε / 8 :=
      (mul_le_mul (le_add_of_le_of_nonneg le_rfl zero_le_one) hsqrt (Real.sqrt_nonneg _)
        (by positivity)).trans_eq (by
        have hd1 : d_max + 1 ≠ 0 := by linarith
        field_simp [hd1])
    linarith
  have hev_A : ∀ᶠ r in atTop, A r ≤ Real.exp ((n r : ℝ) * (ε / 2)) := by
    filter_upwards [hA_log.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 2)),
        hn_top.eventually (eventually_ge_atTop 1)] with r hlog hr1
    have hn_pos : (0 : ℝ) < (n r : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hr1
    rw [← Real.exp_log (by linarith [hA_ge1 r] : 0 < A r)]
    exact Real.exp_le_exp.2 ((div_le_iff₀' hn_pos).1 hlog.le)
  have hev_src : ∀ᶠ r in atTop, |(k r : ℝ) / (n r : ℝ) - t| * M_src ≤ ε / 4 :=
    (((hrate.sub_const t).abs.mul_const M_src).eventually
      (gt_mem_nhds (by simpa using (by linarith : (0 : ℝ) < ε / 4)))).mono fun _ h ↦ h.le
  have hev_ent : ∀ᶠ r in atTop,
      |(k r : ℝ) / (n r : ℝ) - t| * Real.log (Fintype.card V : ℝ) ≤ δ / 2 :=
    (((hrate.sub_const t).abs.mul_const _).eventually
      (gt_mem_nhds (by simpa using (by linarith : (0 : ℝ) < δ / 2)))).mono fun _ h ↦ h.le
  filter_upwards [hslack (δ / 2) M (by positivity) hM_pos, hev_A,
    hrate.eventually (gt_mem_nhds (by linarith : t < t + 1)), hev_src, hev_ent]
    with r hr hAr hlt_r hsrc_r hent_r
  have hsum_le :
      (∑ c : Fin m, ∑ P_i ∈ (part r).types c,
        @ite ℝ (P_i.support ⊆ P_V.support) (Classical.propDecidable _)
          ((EReal.exp (-(n r : EReal) * min (M : EReal)
            ((((k r : ℝ) / (n r : ℝ) : ℝ) : EReal) *
              sourceExponent (pmfShannonEntropyReal P_i) P_V +
              exExPrime W (Q r c)
                (((k r : ℝ) / (n r : ℝ)) * pmfShannonEntropyReal P_i + δ / 2)))).toReal) 0) ≤
      Real.exp ((n r : ℝ) * (ε / 2)) *
        ∑ c : Fin m, ∑ P_i ∈ (part r).types c,
          (EReal.exp (-(n r : EReal) *
            ((t : EReal) * sourceExponent (pmfShannonEntropyReal P_i) P_V +
              exExPrime W (Q r c) (t * pmfShannonEntropyReal P_i)))).toReal := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun c _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun P_i _ ↦ ?_
    by_cases hsupp : P_i.support ⊆ P_V.support
    · rw [ite_eq_left hsupp]
      let kn : ℝ := (k r : ℝ) / (n r : ℝ)
      have he_nn := sourceExponent_nonneg (pmfShannonEntropyReal P_i) P_V
      have he_le_M : sourceExponent (pmfShannonEntropyReal P_i) P_V ≤ (M_src : EReal) :=
        (sourceExponent_le_discreteKLDiv_of_support_subset P_V P_i hsupp).trans
          (EReal.coe_le_coe_iff.2 (discreteKLDiv_le_sum_abs_log_of_support_subset P_V P_i hsupp))
      have he_fin : ((sourceExponent (pmfShannonEntropyReal P_i) P_V).toReal : EReal) =
          sourceExponent (pmfShannonEntropyReal P_i) P_V :=
        EReal.coe_toReal (he_le_M.trans_lt (EReal.coe_lt_top _)).ne
          (lt_of_lt_of_le (EReal.bot_lt_coe 0) he_nn).ne'
      have he_r_nn : 0 ≤ (sourceExponent (pmfShannonEntropyReal P_i) P_V).toReal := by
        rw [← EReal.coe_le_coe_iff, he_fin, EReal.coe_zero]; exact he_nn
      have he_r_le : (sourceExponent (pmfShannonEntropyReal P_i) P_V).toReal ≤ M_src := by
        rw [← EReal.coe_le_coe_iff, he_fin]; exact he_le_M
      have hH_nn := pmfShannonEntropyReal_nonneg P_i
      have hrate_H : kn * pmfShannonEntropyReal P_i + δ / 2 ≤
          t * pmfShannonEntropyReal P_i + δ := by
        have hdiff := (mul_le_mul_of_nonneg_right (le_abs_self (kn - t)) hH_nn).trans
          (mul_le_mul_of_nonneg_left (pmfShannonEntropyReal_le_log_card P_i) (abs_nonneg _))
        linarith
      have hex_kn_nn : 0 ≤ kn * pmfShannonEntropyReal P_i + δ / 2 := by positivity
      have hex_t_nn : 0 ≤ t * pmfShannonEntropyReal P_i := mul_nonneg ht.le hH_nn
      have hex_kn_fin := coe_toReal_exExPrime W hZ (Q r c) hex_kn_nn
      have hex_t_fin := coe_toReal_exExPrime W hZ (Q r c) hex_t_nn
      have hex_tδ_fin := coe_toReal_exExPrime W hZ (Q r c)
        (show 0 ≤ t * pmfShannonEntropyReal P_i + δ by positivity)
      have hex_kn_le_d :
          (exExPrime W (Q r c) (kn * pmfShannonEntropyReal P_i + δ / 2)).toReal ≤ d_max := by
        rw [← EReal.coe_le_coe_iff, hex_kn_fin]
        exact exExPrime_le_sup_bhattacharyyaDist W hZ (Q r c) hex_kn_nn
      have hsum_le_M : kn * (sourceExponent (pmfShannonEntropyReal P_i) P_V).toReal +
          (exExPrime W (Q r c) (kn * pmfShannonEntropyReal P_i + δ / 2)).toReal ≤ M := by
        have := mul_le_mul hlt_r.le he_r_le he_r_nn (by linarith); dsimp only [M]; linarith
      let lhs_v : ℝ := kn * (sourceExponent (pmfShannonEntropyReal P_i) P_V).toReal +
        (exExPrime W (Q r c) (kn * pmfShannonEntropyReal P_i + δ / 2)).toReal
      let rhs_v : ℝ := t * (sourceExponent (pmfShannonEntropyReal P_i) P_V).toReal +
        (exExPrime W (Q r c) (t * pmfShannonEntropyReal P_i)).toReal
      have hmin_eq : min (M : EReal)
          ((kn : EReal) * sourceExponent (pmfShannonEntropyReal P_i) P_V +
            exExPrime W (Q r c) (kn * pmfShannonEntropyReal P_i + δ / 2)) = (lhs_v : EReal) := by
        dsimp only [lhs_v]; rw [← he_fin, ← hex_kn_fin, ← EReal.coe_mul, ← EReal.coe_add]
        exact min_eq_right (EReal.coe_le_coe_iff.2 hsum_le_M)
      have hex_cont := (toReal_exExPrime_sub_le W hZ (Q r c) hex_t_nn hδ_pos).2
      have hanti_r : (exExPrime W (Q r c) (t * pmfShannonEntropyReal P_i + δ)).toReal ≤
          (exExPrime W (Q r c) (kn * pmfShannonEntropyReal P_i + δ / 2)).toReal := by
        rw [← EReal.coe_le_coe_iff, hex_tδ_fin, hex_kn_fin]
        exact exExPrime_antitone W (Q r c) hrate_H
      have hsrc_diff : t * (sourceExponent (pmfShannonEntropyReal P_i) P_V).toReal -
          kn * (sourceExponent (pmfShannonEntropyReal P_i) P_V).toReal ≤ ε / 4 := by
        rw [← sub_mul]
        calc (t - kn) * (sourceExponent (pmfShannonEntropyReal P_i) P_V).toReal
            ≤ |kn - t| * (sourceExponent (pmfShannonEntropyReal P_i) P_V).toReal := by
              rw [abs_sub_comm]; exact mul_le_mul_of_nonneg_right (le_abs_self _) he_r_nn
          _ ≤ |kn - t| * M_src := mul_le_mul_of_nonneg_left he_r_le (abs_nonneg _)
          _ ≤ ε / 4 := hsrc_r
      have hv_ineq : rhs_v - ε / 2 ≤ lhs_v := by dsimp only [lhs_v, rhs_v] at *; linarith
      have hrhs_eq : (t : EReal) * sourceExponent (pmfShannonEntropyReal P_i) P_V +
          exExPrime W (Q r c) (t * pmfShannonEntropyReal P_i) = (rhs_v : EReal) := by
        dsimp only [rhs_v]; rw [EReal.coe_add, EReal.coe_mul, he_fin, hex_t_fin]
      rw [hmin_eq, hrhs_eq, ← EReal.coe_natCast, ← EReal.coe_neg, ← EReal.coe_mul,
        ← EReal.coe_mul, EReal.exp_coe, EReal.exp_coe, ENNReal.toReal_ofReal (Real.exp_nonneg _),
        ENNReal.toReal_ofReal (Real.exp_nonneg _), ← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith [show (0 : ℝ) ≤ (n r : ℝ) from Nat.cast_nonneg _])
    · rw [ite_eq_right hsupp]; positivity
  calc jsccAvgErrProb P_V W (C r) ≤ A r * _ := hr
    _ ≤ Real.exp ((n r : ℝ) * (ε / 2)) * (Real.exp ((n r : ℝ) * (ε / 2)) * _) :=
        mul_le_mul hAr hsum_le (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          ite_nonneg ENNReal.toReal_nonneg le_rfl) (Real.exp_pos _).le
    _ = Real.exp ((n r : ℝ) * ε) * _ := by rw [← mul_assoc, ← Real.exp_add]; congr 2; ring

end ZeroSlackPrimal

/-! ### Discontinuity Counterexample for Literal Zero-Slack `lem-primal-given` -/

section ZeroSlackCounterexample

private lemma choose_two_succ_eq (j : ℕ) :
    (j + 1) * Nat.choose (2 * j + 2) (j + 1) = 2 * (2 * j + 1) * Nat.choose (2 * j) j := by
  have h1 : Nat.choose (2 * j + 2) (j + 1) * (j + 1) = (2 * j + 2) * Nat.choose (2 * j + 1) j :=
    (Nat.add_one_mul_choose_eq (2 * j + 1) j).symm
  have h2 : Nat.choose (2 * j + 1) (j + 1) = Nat.choose (2 * j + 1) j := by
    simpa [show 2 * j + 1 - j = j + 1 by omega] using Nat.choose_symm (by omega : j ≤ 2 * j + 1)
  have h3 : (2 * j + 1) * Nat.choose (2 * j) j = Nat.choose (2 * j + 1) j * (j + 1) := by
    simpa [h2] using Nat.add_one_mul_choose_eq (2 * j) j
  exact Nat.mul_left_cancel (Nat.succ_pos j) (by nlinarith only [h1, h3])

private lemma choose_four_mul_le (m : ℕ) (hm : 1 ≤ m) :
    4 * Nat.choose (4 * m) (2 * m) ≤ 3 * 2 ^ (4 * m - 1) := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have ha : (2 * k + 1) * Nat.choose (4 * k + 2) (2 * k + 1) =
        2 * (4 * k + 1) * Nat.choose (4 * k) (2 * k) := by
      simpa [show 2 * (2 * k) + 2 = 4 * k + 2 by ring,
        show 2 * (2 * k) + 1 = 4 * k + 1 by ring, show 2 * (2 * k) = 4 * k by ring] using
        choose_two_succ_eq (2 * k)
    have hb : (2 * k + 2) * Nat.choose (4 * k + 4) (2 * k + 2) =
        2 * (4 * k + 3) * Nat.choose (4 * k + 2) (2 * k + 1) := by
      simpa [show 2 * (2 * k + 1) + 2 = 4 * k + 4 by ring,
        show 2 * (2 * k + 1) + 1 = 4 * k + 3 by ring,
        show 2 * (2 * k + 1) = 4 * k + 2 by ring] using choose_two_succ_eq (2 * k + 1)
    have h4 : (2 * k + 1) * (2 * k + 2) * Nat.choose (4 * (k + 1)) (2 * (k + 1)) =
        4 * (4 * k + 1) * (4 * k + 3) * Nat.choose (4 * k) (2 * k) := by
      rw [show 4 * (k + 1) = 4 * k + 4 by ring, show 2 * (k + 1) = 2 * k + 2 by ring]
      nlinarith only [ha, hb]
    have hstep : Nat.choose (4 * (k + 1)) (2 * (k + 1)) ≤ 16 * Nat.choose (4 * k) (2 * k) :=
      Nat.le_of_mul_le_mul_left (calc
        (2 * k + 1) * (2 * k + 2) * Nat.choose (4 * (k + 1)) (2 * (k + 1))
            = 4 * (4 * k + 1) * (4 * k + 3) * Nat.choose (4 * k) (2 * k) := h4
        _ ≤ 16 * ((2 * k + 1) * (2 * k + 2)) * Nat.choose (4 * k) (2 * k) :=
            Nat.mul_le_mul_right _ (by nlinarith)
        _ = (2 * k + 1) * (2 * k + 2) * (16 * Nat.choose (4 * k) (2 * k)) := by ring)
        (by positivity)
    have hpow : 2 ^ (4 * (k + 1) - 1) = 16 * 2 ^ (4 * k - 1) := by
      rw [show 4 * (k + 1) - 1 = (4 * k - 1) + 4 by omega, pow_add]; ring
    rw [hpow]; linarith

private lemma card_typeClassFin_uniform_four_mul (m : ℕ) (hm : 1 ≤ m) :
    2 ^ (4 * m - 1) ≤
      (typeClassFin (by omega : 0 < 4 * m) (PMF.uniformFintype (Bool × Bool))).card := by
  classical
  have hn : 0 < 4 * m := by omega
  let e4 : Bool × Bool ≃ Fin 4 := Fintype.equivFinOfCardEq (by simp)
  let e4m : Fin m × Fin 4 ≃ Fin (4 * m) := Fintype.equivFinOfCardEq (by simp [mul_comm])
  let seq : (Fin m → Equiv.Perm (Fin 4)) → Fin (4 * m) → Bool × Bool :=
    fun σ i ↦ e4.symm (σ (e4m.symm i).1 (e4m.symm i).2)
  have hle : (Finset.univ : Finset (Fin m → Equiv.Perm (Fin 4))).card ≤
      (typeClassFin hn (PMF.uniformFintype (Bool × Bool))).card := by
    refine Finset.card_le_card_of_injOn seq (fun σ _ ↦ ?_) fun σ₁ _ σ₂ _ h ↦ ?_
    · rw [Finset.mem_coe, mem_typeClassFin_iff]; ext z
      refine (ENNReal.toReal_eq_toReal_iff' ((empType hn (seq σ)).apply_ne_top z)
        ((PMF.uniformFintype (Bool × Bool)).apply_ne_top z)).1 ?_
      rw [toReal_empType_apply]
      have hcnt : (Finset.univ.filter fun i : Fin (4 * m) ↦ seq σ i = z).card = m := by
        let φ : Fin m → Fin (4 * m) := fun j ↦ e4m (j, (σ j).symm (e4 z))
        refine (Finset.card_bij (fun j _ ↦ φ j) (fun j _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _,
            by simp [seq, φ]⟩)
          (fun j₁ _ j₂ _ hj ↦ (Prod.ext_iff.1 (e4m.injective hj)).1) fun i hi ↦ ?_).symm.trans
          (Finset.card_fin m)
        refine ⟨(e4m.symm i).1, Finset.mem_univ _, ?_⟩
        have h2 : (e4m.symm i).2 = (σ (e4m.symm i).1).symm (e4 z) := by
          apply (σ (e4m.symm i).1).injective
          simpa [seq] using congrArg e4 (Finset.mem_filter.1 hi).2
        change e4m ((e4m.symm i).1, (σ (e4m.symm i).1).symm (e4 z)) = i
        rw [← h2, e4m.apply_symm_apply]
      rw [hcnt, PMF.uniformFintype_apply]; simp [Fintype.card_bool]; field_simp
    · funext j; ext l
      have hjl := congrFun h (e4m (j, l))
      simp only [seq, e4m.symm_apply_apply] at hjl
      exact congrArg Fin.val (e4.symm.injective hjl)
  calc 2 ^ (4 * m - 1) ≤ 2 ^ (4 * m) := Nat.pow_le_pow_right zero_lt_two (Nat.sub_le _ _)
    _ = 16 ^ m := by rw [pow_mul]; norm_num
    _ ≤ 24 ^ m := Nat.pow_le_pow_left (by norm_num) m
    _ = (Finset.univ : Finset (Fin m → Equiv.Perm (Fin 4))).card := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_perm,
          Fintype.card_fin]; norm_num
    _ ≤ _ := hle

private lemma exExPrime_pureFst_uniform_eq_top {k : ℕ} (hk : 0 < k) (hodd : k % 2 = 1)
    {P_i : PMF Bool} (hPi : P_i ∈ empTypes Bool k) {c : ℝ} (hc1 : c ≤ 1) :
    exExPrime (fun x : Bool × Bool ↦ PMF.pure x.1) (PMF.uniformFintype (Bool × Bool))
      (c * pmfShannonEntropyReal P_i) = ⊤ := by
  classical
  let W : DiscreteChannel (Bool × Bool) Bool := fun x ↦ PMF.pure x.1
  let Q₀ : PMF (Bool × Bool) := PMF.uniformFintype (Bool × Bool)
  have hPi_ne : P_i ≠ PMF.uniformFintype Bool := by
    intro heq; obtain ⟨v, hv⟩ := (mem_empTypes_iff hk P_i).1 hPi
    have hc := count_eq_mul_empType hk v true
    rw [hv, heq, PMF.uniformFintype_apply] at hc
    simp only [Fintype.card_bool, ENNReal.toReal_inv, ENNReal.toReal_natCast] at hc
    have hnat : 2 * (Finset.univ.filter fun i : Fin k ↦ v i = true).card = k := by
      exact_mod_cast (by linarith :
        (2 * (Finset.univ.filter fun i : Fin k ↦ v i = true).card : ℝ) = k)
    omega
  have hH_lt : pmfShannonEntropyReal P_i < Real.log 2 :=
    lt_of_le_of_ne (by simpa [Fintype.card_bool] using pmfShannonEntropyReal_le_log_card P_i)
      fun hlog ↦ hPi_ne ((pmfShannonEntropyReal_eq_log_card_iff P_i).1
        (by simpa [Fintype.card_bool] using hlog))
  have hmi_ge : ∀ P : PMF ((Bool × Bool) × (Bool × Bool)),
      P ∈ admissibleJointSet W Q₀ → Real.log 2 ≤ pmfMutualInfo P := fun P hP ↦ by
    obtain ⟨hfst, hadm⟩ := (mem_admissibleJointSet_iff W Q₀ P).1 hP
    have hx1 : ∀ x x' : Bool × Bool, P (x, x') ≠ 0 → x.1 = x'.1 := fun x x' hp0 ↦ by
      by_contra hne
      refine hadm x x' hp0 (bhattacharyyaCoeff_def W x x' ▸ Finset.sum_eq_zero fun y _ ↦ ?_)
      by_cases hy : y = x.1
      · simp [W, PMF.pure_apply, hy, hne]
      · simp [W, PMF.pure_apply, hy]
    let Q₂ := P.map Prod.snd
    let R_r : (Bool × Bool) × (Bool × Bool) → ℝ := fun z ↦
      if z.1.1 = z.2.1 then 2 * (Q₀ z.1).toReal * (Q₂ z.2).toReal else 0
    have hR_nn : ∀ z, 0 ≤ R_r z := fun z ↦ by dsimp only [R_r]; split_ifs <;> positivity
    have hQ0_val : ∀ x : Bool × Bool, (Q₀ x).toReal = (4 : ℝ)⁻¹ := fun x ↦ by
      dsimp only [Q₀]; rw [PMF.uniformFintype_apply]; simp [Fintype.card_bool]
    have hR_sum : ∑ z : (Bool × Bool) × (Bool × Bool), R_r z = 1 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      have hslice : ∀ x' : Bool × Bool, (∑ x : Bool × Bool, R_r (x, x')) = (Q₂ x').toReal :=
        fun ⟨b', _⟩ ↦ by
          dsimp only [R_r]; rw [Fintype.sum_prod_type]; simp_rw [hQ0_val]
          cases b' <;> simp <;> ring
      simp_rw [hslice, Q₂.sum_toReal_eq_one]
    have hR_supp : ∀ z, R_r z = 0 → (P z).toReal = 0 := fun ⟨x, x'⟩ hz0 ↦ by
      by_contra hp0
      have hp_ne : P (x, x') ≠ 0 := fun h ↦ hp0 (by simp [h])
      have hq2_pos := ENNReal.toReal_pos (map_snd_ne_zero hp_ne) (Q₂.apply_ne_top x')
      have hpos : 0 < R_r (x, x') := by
        dsimp only [R_r]; rw [ite_eq_left (hx1 x x' hp_ne), hQ0_val x]; positivity
      exact hpos.ne' hz0
    have hkl_nn := discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg) hR_nn
      P.sum_toReal_eq_one hR_sum hR_supp
    rw [discreteKLDiv_eq_sum] at hkl_nn
    have hid : (∑ z, (P z).toReal * Real.log ((P z).toReal / R_r z)) =
        pmfMutualInfo P - Real.log 2 := by
      rw [pmfMutualInfo_def, discreteKLDiv_eq_sum, hfst]
      have hlog2 : Real.log 2 = ∑ z, (P z).toReal * Real.log 2 := by
        rw [← Finset.sum_mul, P.sum_toReal_eq_one, one_mul]
      rw [hlog2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ⟨x, x'⟩ _ ↦ ?_
      by_cases hp0 : P (x, x') = 0
      · simp [hp0]
      · have hp_pos := ENNReal.toReal_pos hp0 (P.apply_ne_top (x, x'))
        have hq0_pos : 0 < (Q₀ x).toReal := by rw [hQ0_val x]; norm_num
        have hq2_pos := ENNReal.toReal_pos (map_snd_ne_zero hp0) (Q₂.apply_ne_top x')
        have hR_val : R_r (x, x') = 2 * ((Q₀ x).toReal * (Q₂ x').toReal) := by
          dsimp only [R_r]; rw [ite_eq_left (hx1 x x' hp0)]; ring
        dsimp only [Q₂] at *
        rw [hR_val, ← mul_sub, ← Real.log_div (div_pos hp_pos (mul_pos hq0_pos hq2_pos)).ne'
          (by norm_num : (2 : ℝ) ≠ 0)]
        congr 2; field_simp
    linarith
  rw [exExPrime_def, iInf_eq_top]
  rintro ⟨P, hP_adm, hP_mi⟩
  have hlt : c * pmfShannonEntropyReal P_i < Real.log 2 :=
    (mul_le_of_le_one_left (pmfShannonEntropyReal_nonneg P_i) hc1).trans_lt hH_lt
  exact False.elim ((hmi_ge P hP_adm).not_gt (hP_mi.trans_lt hlt))

/-- Concrete counterexample showing that the literal zero-slack bound in Lemma `lem-primal-given`
can fail when the channel has zero pairwise Bhattacharyya coefficients
(`bhattacharyyaCoeff W x x' = 0`): for `V = Bool`, `P_V = uniformFintype Bool`,
`X = Bool × Bool`, `Y = Bool`, `W x = PMF.pure x.1`, `Q₀ = uniformFintype (Bool × Bool)`,
`k r = 4 * (r + 3) - 1`, and `n r = 4 * (r + 3)`, the zero-slack RHS vanishes identically while
every code using `typeClassFin (hn r) Q₀` has error probability at least `1 / 4`. -/
theorem lem_primal_given_zero_slack_counterexample :
    let P_V : PMF Bool := PMF.uniformFintype Bool
    let W : DiscreteChannel (Bool × Bool) Bool := fun x ↦ PMF.pure x.1
    let Q₀ : PMF (Bool × Bool) := PMF.uniformFintype (Bool × Bool)
    let k : ℕ → ℕ := fun r ↦ 4 * (r + 3) - 1
    let n : ℕ → ℕ := fun r ↦ 4 * (r + 3)
    have hn : ∀ r, 0 < n r := fun r ↦ by dsimp only [n]; omega
    Filter.Tendsto n Filter.atTop Filter.atTop ∧
    Filter.Tendsto (fun r ↦ (k r : ℝ) / (n r : ℝ)) Filter.atTop (nhds 1) ∧
    (∀ r, Q₀ ∈ empTypes (Bool × Bool) (n r)) ∧
    (∀ r, 2 ^ (k r) ≤ (typeClassFin (hn r) Q₀).card) ∧
    (∀ r, ∀ P_i ∈ empTypes Bool (k r),
      exExPrime W Q₀ (((k r : ℝ) / (n r : ℝ)) * pmfShannonEntropyReal P_i) = ⊤ ∧
      exExPrime W Q₀ (1 * pmfShannonEntropyReal P_i) = ⊤) ∧
    (∀ r,
      (∑ P_i ∈ empTypes Bool (k r),
        (EReal.exp (-(n r : EReal) *
          ((((k r : ℝ) / (n r : ℝ) : ℝ) : EReal) *
            sourceExponent (pmfShannonEntropyReal P_i) P_V +
            exExPrime W Q₀ (((k r : ℝ) / (n r : ℝ)) * pmfShannonEntropyReal P_i)))).toReal) = 0 ∧
      (∑ P_i ∈ empTypes Bool (k r),
        (EReal.exp (-(n r : EReal) *
          ((1 : EReal) * sourceExponent (pmfShannonEntropyReal P_i) P_V +
            exExPrime W Q₀ (1 * pmfShannonEntropyReal P_i)))).toReal) = 0) ∧
    (∀ r, ∀ C : JSCCCode Bool (Bool × Bool) Bool (k r) (n r),
      (∀ v : Fin (k r) → Bool, C.encoder v ∈ typeClassFin (hn r) Q₀) →
      (1 / 4 : ℝ) ≤ jsccAvgErrProb P_V W C) := by
  classical
  intro P_V W Q₀ k n hn
  have hk : ∀ r, 0 < k r := fun r ↦ by dsimp only [k]; omega
  have hn_top : Tendsto n atTop atTop :=
    tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun r hr ↦ by dsimp only [n]; omega⟩
  have hrate : Tendsto (fun r ↦ (k r : ℝ) / (n r : ℝ)) atTop (nhds 1) := by
    have h0 : Tendsto (fun r : ℕ ↦ (1 : ℝ) / (4 * ((r : ℝ) + 3))) atTop (nhds 0) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds).const_mul_atTop
          (by norm_num : (0 : ℝ) < 4))
    refine (by simpa using tendsto_const_nhds.sub h0 :
      Tendsto (fun r : ℕ ↦ 1 - 1 / (4 * ((r : ℝ) + 3))) atTop (nhds 1)).congr fun r ↦ ?_
    have hn_pos : (0 : ℝ) < (n r : ℝ) := Nat.cast_pos.2 (hn r)
    have hnat : (k r : ℝ) = (n r : ℝ) - 1 := by
      have hc := congrArg (Nat.cast (R := ℝ)) (show k r + 1 = n r by dsimp only [k, n]; omega)
      push_cast at hc; linarith
    have hn_c : (n r : ℝ) = 4 * ((r : ℝ) + 3) := by dsimp only [n]; push_cast; ring
    rw [hnat, sub_div, div_self hn_pos.ne', hn_c]
  have hQ₀_mem : ∀ r, Q₀ ∈ empTypes (Bool × Bool) (n r) := fun r ↦ by
    let e : Fin (r + 3) × (Bool × Bool) ≃ Fin (n r) :=
      Fintype.equivFinOfCardEq (by simp [n, Fintype.card_bool]; ring)
    let x₀ : Fin (n r) → Bool × Bool := Prod.snd ∘ e.symm
    refine (mem_empTypes_iff (hn r) Q₀).2 ⟨x₀, ?_⟩; ext z
    refine (ENNReal.toReal_eq_toReal_iff' ((empType (hn r) x₀).apply_ne_top z)
      (Q₀.apply_ne_top z)).1 ?_
    rw [toReal_empType_apply]
    have hcard : (Finset.univ.filter fun i : Fin (n r) ↦ x₀ i = z).card = r + 3 := by
      rw [← Finset.card_map e.symm.toEmbedding]
      have himg : (Finset.univ.filter fun i : Fin (n r) ↦ x₀ i = z).map e.symm.toEmbedding =
          Finset.univ.image (fun j : Fin (r + 3) ↦ (j, z)) := by
        ext ⟨j, w⟩; simp [x₀, eq_comm]
      rw [himg, Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.ext_iff.1 h).1, Finset.card_fin]
    have hn_c : (n r : ℝ) = 4 * ((r : ℝ) + 3) := by dsimp only [n]; push_cast; ring
    rw [hcard]; dsimp only [Q₀]; rw [PMF.uniformFintype_apply]
    simp [Fintype.card_bool, hn_c]; field_simp
  have hQ₀_card : ∀ r, 2 ^ (k r) ≤ (typeClassFin (hn r) Q₀).card := fun r ↦
    card_typeClassFin_uniform_four_mul (r + 3) (by omega)
  have hex_top : ∀ r, ∀ P_i ∈ empTypes Bool (k r),
      exExPrime W Q₀ (((k r : ℝ) / (n r : ℝ)) * pmfShannonEntropyReal P_i) = ⊤ ∧
      exExPrime W Q₀ (1 * pmfShannonEntropyReal P_i) = ⊤ := fun r P_i hPi ↦
    ⟨exExPrime_pureFst_uniform_eq_top (hk r) (by dsimp only [k]; omega) hPi
        ((div_le_one (Nat.cast_pos.2 (hn r))).2
          (Nat.cast_le.2 (by dsimp only [k, n]; omega))),
      exExPrime_pureFst_uniform_eq_top (hk r) (by dsimp only [k]; omega) hPi le_rfl⟩
  have hrhs0 : ∀ r,
      (∑ P_i ∈ empTypes Bool (k r),
        (EReal.exp (-(n r : EReal) *
          ((((k r : ℝ) / (n r : ℝ) : ℝ) : EReal) *
            sourceExponent (pmfShannonEntropyReal P_i) P_V +
            exExPrime W Q₀ (((k r : ℝ) / (n r : ℝ)) * pmfShannonEntropyReal P_i)))).toReal) = 0 ∧
      (∑ P_i ∈ empTypes Bool (k r),
        (EReal.exp (-(n r : EReal) *
          ((1 : EReal) * sourceExponent (pmfShannonEntropyReal P_i) P_V +
            exExPrime W Q₀ (1 * pmfShannonEntropyReal P_i)))).toReal) = 0 := fun r ↦ by
    have hterm0 : ∀ {c : ℝ} {P_i : PMF Bool} {R : ℝ}, 0 ≤ c → exExPrime W Q₀ R = ⊤ →
        (EReal.exp (-(n r : EReal) *
          ((c : EReal) * sourceExponent (pmfShannonEntropyReal P_i) P_V +
            exExPrime W Q₀ R))).toReal = 0 := fun {c P_i R} hc htop ↦ by
      have hbot : (c : EReal) * sourceExponent (pmfShannonEntropyReal P_i) P_V ≠ ⊥ :=
        (lt_of_lt_of_le (EReal.bot_lt_coe 0)
          (mul_nonneg (EReal.coe_nonneg.2 hc) (sourceExponent_nonneg _ P_V))).ne'
      rw [htop, add_comm, EReal.top_add_of_ne_bot hbot, ← EReal.coe_natCast, ← EReal.coe_neg,
        EReal.coe_mul_top_of_neg (neg_lt_zero.2 (Nat.cast_pos.2 (hn r))), EReal.exp_bot,
        ENNReal.toReal_zero]
    exact ⟨Finset.sum_eq_zero fun P_i hPi ↦
        hterm0 (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hex_top r P_i hPi).1,
      Finset.sum_eq_zero fun P_i hPi ↦ hterm0 zero_le_one (hex_top r P_i hPi).2⟩
  refine ⟨hn_top, hrate, hQ₀_mem, hQ₀_card, hex_top, hrhs0, fun r C hC ↦ ?_⟩
  let m : ℕ := r + 3
  let π : (Fin (n r) → Bool × Bool) → (Fin (n r) → Bool) := fun x i ↦ (x i).1
  let B := Finset.univ.filter fun y : Fin (n r) → Bool ↦
    (Finset.univ.filter fun i : Fin (n r) ↦ y i = true).card = 2 * m
  let Correct := Finset.univ.filter fun v : Fin (k r) → Bool ↦ C.decoder (π (C.encoder v)) = v
  have hπ_mem : ∀ v : Fin (k r) → Bool, π (C.encoder v) ∈ B := fun v ↦ by
    have hv := (mem_typeClassFin_iff (hn r) Q₀ (C.encoder v)).1 (hC v)
    have hcnt : ∀ z : Bool × Bool,
        (Finset.univ.filter fun i : Fin (n r) ↦ C.encoder v i = z).card = m := fun z ↦ by
      have hc := count_eq_mul_empType (hn r) (C.encoder v) z
      rw [hv] at hc; dsimp only [Q₀] at hc; rw [PMF.uniformFintype_apply] at hc
      simp only [Fintype.card_prod, Fintype.card_bool, ENNReal.toReal_inv,
        ENNReal.toReal_natCast] at hc
      have hn_r : (n r : ℝ) = 4 * (m : ℝ) := by dsimp only [n, m]; push_cast; ring
      exact Nat.cast_injective (by rw [hn_r] at hc; norm_num at hc; linarith :
        ((Finset.univ.filter fun i : Fin (n r) ↦ C.encoder v i = z).card : ℝ) = m)
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin (n r) ↦ C.encoder v i = (true, true))
        (Finset.univ.filter fun i : Fin (n r) ↦ C.encoder v i = (true, false)) :=
      Finset.disjoint_left.2 fun _ hi1 hi2 ↦ by
        have h := ((Finset.mem_filter.1 hi1).2).symm.trans (Finset.mem_filter.1 hi2).2
        simp at h
    have hunion : (Finset.univ.filter fun i : Fin (n r) ↦ π (C.encoder v) i = true) =
        (Finset.univ.filter fun i : Fin (n r) ↦ C.encoder v i = (true, true)) ∪
        (Finset.univ.filter fun i : Fin (n r) ↦ C.encoder v i = (true, false)) := by
      ext i; simp only [π, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      cases C.encoder v i with | mk a b => cases a <;> cases b <;> simp
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      rw [hunion, Finset.card_union_of_disjoint hdisj, hcnt (true, true), hcnt (true, false)]; ring⟩
  have hB_card : B.card ≤ Nat.choose (4 * m) (2 * m) := by
    rw [← show (Finset.powersetCard (2 * m) (Finset.univ : Finset (Fin (n r)))).card =
        Nat.choose (4 * m) (2 * m) by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]]
    refine Finset.card_le_card_of_injOn
      (fun y ↦ Finset.univ.filter fun i : Fin (n r) ↦ y i = true)
      (fun y hy ↦ Finset.mem_coe.2 (Finset.mem_powersetCard.2
        ⟨Finset.subset_univ _, (Finset.mem_filter.1 hy).2⟩))
      fun y₁ _ y₂ _ heq ↦ by
        ext i; have hmem := congrArg (i ∈ ·) heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        cases h1 : y₁ i <;> cases h2 : y₂ i <;> simp_all
  have hCorr_card : Correct.card ≤ Nat.choose (4 * m) (2 * m) :=
    (Finset.card_le_card_of_injOn (fun v ↦ π (C.encoder v))
      (fun v _ ↦ Finset.mem_coe.2 (hπ_mem v))
      fun v₁ hv₁ v₂ hv₂ heq ↦ by
        dsimp only at heq
        rw [← (Finset.mem_filter.1 hv₁).2, ← (Finset.mem_filter.1 hv₂).2, heq]).trans hB_card
  have herr_prob : ∀ v : Fin (k r) → Bool, v ∉ Correct →
      1 ≤ jsccCodewordErrProb W C v := fun v hv ↦ by
    have hne : C.decoder (π (C.encoder v)) ≠ v :=
      fun h ↦ hv (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    rw [jsccCodewordErrProb_def]
    have hsingle :
        (InformationTheory.dmcExtend (n r) W (C.encoder v) (π (C.encoder v))).toReal = 1 := by
      rw [InformationTheory.dmcExtend_apply, PMF.pi_apply,
        Finset.prod_eq_one fun l _ ↦ by simp [W, π, PMF.pure_apply], ENNReal.toReal_one]
    have hterm := Finset.single_le_sum
      (f := fun y : Fin (n r) → Bool ↦
        @ite ℝ (C.decoder y = v) (Classical.propDecidable _) 0
          (InformationTheory.dmcExtend (n r) W (C.encoder v) y).toReal)
      (fun y _ ↦ by split_ifs <;> positivity) (Finset.mem_univ (π (C.encoder v)))
    rwa [ite_eq_right hne, hsingle] at hterm
  have hiid_val : ∀ v : Fin (k r) → Bool,
      (PMF.iidPMF (k r) P_V v).toReal = ((2 : ℝ) ^ k r)⁻¹ := fun v ↦ by
    rw [toReal_iidPMF_apply]
    have ht : ∀ i : Fin (k r), (P_V (v i)).toReal = (2 : ℝ)⁻¹ := fun i ↦ by
      dsimp only [P_V]; rw [PMF.uniformFintype_apply]; simp [Fintype.card_bool]
    simp [ht, Finset.card_univ, Fintype.card_fin]
  have hcompl_card : 2 ^ k r - Correct.card = Correctᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hnum : 2 ^ k r ≤ 4 * Correctᶜ.card := by
    have h4c := (Nat.mul_le_mul_left 4 hCorr_card).trans (choose_four_mul_le m (by omega))
    have h4c' : 4 * Correct.card ≤ 3 * 2 ^ k r := by
      change 4 * Correct.card ≤ 3 * 2 ^ k r at h4c
      exact h4c
    omega
  rw [jsccAvgErrProb_def]
  calc (1 / 4 : ℝ) = (2 : ℝ) ^ k r / (4 * (2 : ℝ) ^ k r) := by field_simp
    _ ≤ (Correctᶜ.card : ℝ) * ((2 : ℝ) ^ k r)⁻¹ := by
        rw [div_le_iff₀ (by positivity)]
        have hnum_r : (2 : ℝ) ^ k r ≤ 4 * (Correctᶜ.card : ℝ) := by exact_mod_cast hnum
        calc (2 : ℝ) ^ k r ≤ 4 * (Correctᶜ.card : ℝ) := hnum_r
          _ = (Correctᶜ.card : ℝ) * ((2 : ℝ) ^ k r)⁻¹ * (4 * (2 : ℝ) ^ k r) := by field_simp
    _ = ∑ v ∈ Correctᶜ, (PMF.iidPMF (k r) P_V v).toReal * 1 := by
        simp_rw [hiid_val, mul_one, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ v ∈ Correctᶜ, (PMF.iidPMF (k r) P_V v).toReal * jsccCodewordErrProb W C v :=
        Finset.sum_le_sum fun v hv ↦
          mul_le_mul_of_nonneg_left (herr_prob v (Finset.mem_compl.1 hv)) ENNReal.toReal_nonneg
    _ ≤ ∑ v : Fin (k r) → Bool, (PMF.iidPMF (k r) P_V v).toReal * jsccCodewordErrProb W C v :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ ↦ by
          refine mul_nonneg ENNReal.toReal_nonneg ?_
          rw [jsccCodewordErrProb_def]
          exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

end ZeroSlackCounterexample

/-! ### Theorem `thm-primal-best-partition` and Remark `eq-remark-primal` -/

section PrimalBestPartitionAndRemark

private lemma two_class_threshold_step_for_family
    {V X Y : Type*} [Fintype V] [Nonempty V] [Fintype X] [Nonempty X] [Fintype Y]
    (P_V : PMF V) (W : DiscreteChannel X Y) {t : ℝ} (ht : 0 < t)
    {m : ℕ} (hm : 0 < m) (Q : Fin m → PMF X)
    {k n : ℕ → ℕ} (hk : ∀ r, 0 < k r) (hn : ∀ r, 0 < n r)
    (hn_top : Filter.Tendsto n Filter.atTop Filter.atTop)
    (hrate : Filter.Tendsto (fun r ↦ (k r : ℝ) / (n r : ℝ)) Filter.atTop (nhds t))
    (Q_all : ℕ → Fin m → PMF X) (hQ_mem : ∀ r c, Q_all r c ∈ empTypes X (n r))
    (hQ_supp : ∀ r c, (Q_all r c).support ⊆ (Q c).support)
    (hQ_tend : ∀ c x, Filter.Tendsto (fun r ↦ (Q_all r c x).toReal) Filter.atTop
      (nhds (Q c x).toReal))
    {E' : ℝ} (hE' : (E' : EReal) < primalPartitionExp P_V W t Q) :
    ∃ (C : ∀ r, JSCCCode V X Y (k r) (n r)) (part : ∀ r, ClassPartition V (k r) m),
      (∀ r v,
        (C r).encoder v ∈ typeClassFin (hn r) (Q_all r ((part r).assign (empType (hk r) v)))) ∧
      ∀ᶠ r in Filter.atTop, jsccAvgErrProb P_V W (C r) ≤ Real.exp (-(n r : ℝ) * E') := by
  classical
  rw [primalPartitionExp_eq_dualPartitionExp P_V W ht hm Q, dualPartitionExp_def, lt_iSup_iff]
    at hE'
  obtain ⟨⟨lam, h1lam⟩, hlam⟩ := hE'
  rw [exPrimeOverline_eq_concaveHullIciOne W Q h1lam] at hlam
  have hadd_lt : ((E' + t * sourceExpGallager lam P_V : ℝ) : EReal) <
      concaveHullIciOne (exPrimeFamily W Q) lam := by
    have h1 := EReal.add_lt_add_right_coe hlam (t * sourceExpGallager lam P_V)
    rwa [EReal.sub_add_cancel, ← EReal.coe_add] at h1
  rw [concaveHullIciOne_eq_iSup_two_point (exPrimeFamily W Q) h1lam, lt_iSup_iff] at hadd_lt
  obtain ⟨⟨⟨⟨ρ₀, ρ₁⟩, θ⟩, h1ρ₀, hρ₀l, hlρ₁, hθ, hcomb⟩, hpt⟩ := hadd_lt
  rw [EReal.coe_lt_coe_iff] at hpt
  have hex_att : ∀ ρ : ℝ, ∃ c : Fin m, exPrimeFamily W Q ρ = exPrime W (Q c) ρ := fun ρ ↦ by
    let s := (Finset.univ : Finset (Fin m)).image (fun c : Fin m ↦ exPrime W (Q c) ρ)
    have hs_ne : s.Nonempty := (Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 hm)).image _
    obtain ⟨c_star, _, hc_star⟩ := Finset.mem_image.1 (Finset.max'_mem s hs_ne)
    rw [exPrimeFamily_def, dite_eq_left hm]; exact ⟨c_star, hc_star.symm⟩
  obtain ⟨c₀, hc₀⟩ := hex_att ρ₀; obtain ⟨c₁, hc₁⟩ := hex_att ρ₁
  have hE'_step : E' < (1 - θ) * exPrime W (Q c₀) ρ₀ + θ * exPrime W (Q c₁) ρ₁ -
      t * sourceExpGallager lam P_V := by rw [← hc₀, ← hc₁]; linarith [hpt]
  let σ : Equiv.Perm (Fin 2) := twoClassThresholdPerm W (Q c₀) (Q c₁) ρ₀ ρ₁
  let f : Fin 2 → Fin m := fun j ↦ if σ j = 0 then c₀ else c₁
  let Q₂ : ℕ → Fin 2 → PMF X := fun r j ↦ Q_all r (f j)
  have hQ₂_supp : ∀ r j, (Q₂ r j).support ⊆
      ((fun i : Fin 2 ↦ if i = 0 then Q c₀ else Q c₁) (σ j)).support := fun r j ↦ by
    by_cases hj : σ j = 0 <;> simp [Q₂, f, hj, hQ_supp r]
  have hQ₂_tend : ∀ j x, Tendsto (fun r ↦ (Q₂ r j x).toReal) atTop
      (nhds (((fun i : Fin 2 ↦ if i = 0 then Q c₀ else Q c₁) (σ j) x).toReal)) := fun j x ↦ by
    by_cases hj : σ j = 0 <;> simp [Q₂, f, hj, hQ_tend]
  obtain ⟨C, hC_supp, hC_err⟩ := two_class_threshold_step P_V W ht (Q c₀) (Q c₁) h1ρ₀ hρ₀l hlρ₁
    hθ hcomb hk hn hn_top hrate (fun r j ↦ hQ_mem r (f j)) hQ₂_supp hQ₂_tend
  let R₀ := twoClassThresholdRate V W t (Q c₀) (Q c₁) ρ₀ ρ₁
  exact ⟨C, fun r ↦ ⟨fun P ↦ f ((thresholdPartition V (k r) (n r) (hk r) R₀).assign P)⟩,
    fun r v ↦ hC_supp r v, hC_err E' hE'_step⟩

/-- Explicit `m`-class partitioned code witness for Theorem `thm-primal-best-partition`: along any
blocklength sequence `(k r, n r)` with `n r → ∞` and `k r / n r → t > 0`, there exist a single
code sequence `C r`, source-type partitions `part r`, and codeword types `Q_r r c ∈ empTypes X
(n r)` achieving every real exponent `E' < primalPartitionExp P_V W t Q`. -/
theorem thm_primal_best_partition_witness
    {V X Y : Type*} [Fintype V] [Nonempty V] [Fintype X] [Nonempty X] [Fintype Y]
    (P_V : PMF V) (W : DiscreteChannel X Y) {t : ℝ} (ht : 0 < t)
    {m : ℕ} (hm : 0 < m) (Q : Fin m → PMF X)
    {k n : ℕ → ℕ} (hk : ∀ r, 0 < k r) (hn : ∀ r, 0 < n r)
    (hn_top : Filter.Tendsto n Filter.atTop Filter.atTop)
    (hrate : Filter.Tendsto (fun r ↦ (k r : ℝ) / (n r : ℝ)) Filter.atTop (nhds t)) :
    ∃ (C : ∀ r, JSCCCode V X Y (k r) (n r))
      (part : ∀ r, ClassPartition V (k r) m)
      (Q_r : ℕ → Fin m → PMF X),
      (∀ r c, Q_r r c ∈ empTypes X (n r)) ∧
      (∀ r c, (Q_r r c).support ⊆ (Q c).support) ∧
      (∀ c x, Filter.Tendsto (fun r ↦ (Q_r r c x).toReal) Filter.atTop
        (nhds (Q c x).toReal)) ∧
      (∀ r v,
        (C r).encoder v ∈ typeClassFin (hn r) (Q_r r ((part r).assign (empType (hk r) v)))) ∧
      ∀ E' : ℝ, (E' : EReal) < primalPartitionExp P_V W t Q →
        ∀ᶠ r in Filter.atTop, jsccAvgErrProb P_V W (C r) ≤ Real.exp (-(n r : ℝ) * E') := by
  classical
  choose Q_all hQ_mem hQ_supp _ hQ_tend using fun c : Fin m ↦
    exists_empTypes_seq_approx (Q c) hn hn_top
  let P_code : ∀ r, JSCCCode V X Y (k r) (n r) → Prop := fun r C₀ ↦
    ∃ part_r : ClassPartition V (k r) m, ∀ v,
      C₀.encoder v ∈ typeClassFin (hn r) (Q_all (part_r.assign (empType (hk r) v)) r)
  have hne : ∀ r, ∃ c₀, P_code r c₀ := fun r ↦ by
    let c₀_idx : Fin m := ⟨0, hm⟩
    obtain ⟨x_vec, hx_vec⟩ := (mem_empTypes_iff (hn r) (Q_all c₀_idx r)).1 (hQ_mem c₀_idx r)
    exact ⟨⟨fun _ ↦ x_vec, fun _ _ ↦ Classical.arbitrary V⟩, ⟨fun _ ↦ c₀_idx⟩, fun _ ↦
      (mem_typeClassFin_iff (hn r) (Q_all c₀_idx r) x_vec).2 hx_vec⟩
  obtain ⟨C, hC_code, hC_err⟩ := exists_achievable_code_of_forall_lt P_V W P_code hne
    (primalPartitionExp P_V W t Q) fun E' hE' ↦ by
    obtain ⟨C', part', hC'_supp, hC'_err⟩ := two_class_threshold_step_for_family P_V W ht hm Q
      hk hn hn_top hrate (fun r c ↦ Q_all c r) (fun r c ↦ hQ_mem c r)
      (fun r c ↦ hQ_supp c r) hQ_tend hE'
    exact ⟨C', fun r ↦ ⟨part' r, fun v ↦ hC'_supp r v⟩, hC'_err⟩
  choose part hpart using hC_code
  exact ⟨C, part, fun r c ↦ Q_all c r, fun r c ↦ hQ_mem c r, fun r c ↦ hQ_supp c r, hQ_tend,
    hpart, hC_err⟩

/-- **Theorem `thm-primal-best-partition`**: for any finite tuple of codeword distributions
`Q : Fin m → PMF X` (`m ≥ 1`) and rate `t > 0`, `primalPartitionExp P_V W t Q` is achievable
under JSCC average error probability. -/
theorem thm_primal_best_partition
    {V X Y : Type*} [Fintype V] [Nonempty V] [Fintype X] [Nonempty X] [Fintype Y]
    (P_V : PMF V) (W : DiscreteChannel X Y) {t : ℝ} (ht : 0 < t)
    {m : ℕ} (hm : 0 < m) (Q : Fin m → PMF X) :
    IsAchievableJSCCExponent P_V W t (primalPartitionExp P_V W t Q) := by
  rw [isAchievableJSCCExponent_def]
  intro k n hk hn hn_top hrate
  obtain ⟨C, _, _, _, _, _, _, hC_err⟩ :=
    thm_primal_best_partition_witness P_V W ht hm Q hk hn hn_top hrate
  exact ⟨C, hC_err⟩

/-- **Remark `eq-remark-primal` (minimax collapse)**: if a single index `cStar : Fin m`
maximizes `exExPrime W (Q c) R` uniformly over all `R : ℝ`, then `primalPartitionExp P_V W t Q`
commutes `inf` and `sup`. -/
theorem primalPartitionExp_eq_of_const_maximizer
    {V X Y : Type*} [Fintype V] [Fintype X] [Fintype Y]
    (P_V : PMF V) (W : DiscreteChannel X Y) (t : ℝ) {m : ℕ} (Q : Fin m → PMF X)
    (hmax : ∃ cStar : Fin m, ∀ R : ℝ, ∀ c : Fin m,
      exExPrime W (Q c) R ≤ exExPrime W (Q cStar) R) :
    primalPartitionExp P_V W t Q =
      ⨆ c : Fin m, ⨅ R : ℝ, ((t : EReal) * sourceExponent (R / t) P_V + exExPrime W (Q c) R) := by
  obtain ⟨cStar, hcStar⟩ := hmax; rw [primalPartitionExp_def]
  refine le_antisymm ?_ (iSup_le fun c ↦ iInf_mono fun R ↦
    add_le_add le_rfl (le_iSup (fun c' : Fin m ↦ exExPrime W (Q c') R) c))
  refine (le_of_eq (iInf_congr fun R ↦ ?_)).trans (le_iSup (fun c : Fin m ↦
    ⨅ R : ℝ, ((t : EReal) * sourceExponent (R / t) P_V + exExPrime W (Q c) R)) cStar)
  congr 1; exact le_antisymm (iSup_le fun c ↦ hcStar R c)
    (le_iSup (fun c : Fin m ↦ exExPrime W (Q c) R) cStar)

/-- **Remark `eq-remark-primal` (CKM replacement upper bound)**: under the uniform maximizer
hypothesis, replacing `exExPrime` by CKM's `exEx` yields an upper bound on
`primalPartitionExp P_V W t Q`. -/
theorem primalPartitionExp_le_singleComp_exEx_of_const_maximizer
    {V X Y : Type*} [Fintype V] [Fintype X] [Fintype Y]
    (P_V : PMF V) (W : DiscreteChannel X Y) (t : ℝ) {m : ℕ} (Q : Fin m → PMF X)
    (hmax : ∃ cStar : Fin m, ∀ R : ℝ, ∀ c : Fin m,
      exExPrime W (Q c) R ≤ exExPrime W (Q cStar) R) :
    primalPartitionExp P_V W t Q ≤
      ⨆ c : Fin m, ⨅ R : ℝ, ((t : EReal) * sourceExponent (R / t) P_V + exEx W (Q c) R) := by
  rw [primalPartitionExp_eq_of_const_maximizer P_V W t Q hmax]
  exact iSup_mono fun c ↦ iInf_mono fun R ↦ add_le_add le_rfl (exExPrime_le_exEx W (Q c) R)

/-- **Remark `eq-remark-primal` (comparison with Csiszár's first expurgated exponent)**: under the
uniform maximizer hypothesis, `primalPartitionExp P_V W t Q ≤ csiszarFirstExp P_V W t`. -/
theorem primalPartitionExp_le_csiszarFirstExp_of_const_maximizer
    {V X Y : Type*} [Fintype V] [Fintype X] [Fintype Y]
    (P_V : PMF V) (W : DiscreteChannel X Y) (t : ℝ) {m : ℕ} (Q : Fin m → PMF X)
    (hmax : ∃ cStar : Fin m, ∀ R : ℝ, ∀ c : Fin m,
      exExPrime W (Q c) R ≤ exExPrime W (Q cStar) R) :
    primalPartitionExp P_V W t Q ≤ csiszarFirstExp P_V W t := by
  refine (primalPartitionExp_le_singleComp_exEx_of_const_maximizer P_V W t Q hmax).trans ?_
  rw [csiszarFirstExp_def]
  exact iSup_le fun c ↦ le_iSup (fun Q' : PMF X ↦
    ⨅ R : ℝ, ((t : EReal) * sourceExponent (R / t) P_V + exEx W Q' R)) (Q c)

/-- **Remark `eq-remark-primal` (single-composition achievability without partitioning)**:
when `Q cStar` maximizes `exExPrime W (Q c) R` uniformly over `R : ℝ`,
`primalPartitionExp P_V W t Q` is achievable by single-composition codes drawing every codeword
from a single type class `typeClassFin (hn r) (Q_seq r)` tracking `Q cStar`. -/
theorem exists_single_composition_code_of_const_maximizer
    {V X Y : Type*} [Fintype V] [Nonempty V] [Fintype X] [Nonempty X] [Fintype Y]
    (P_V : PMF V) (W : DiscreteChannel X Y) {t : ℝ} (ht : 0 < t)
    {m : ℕ} (Q : Fin m → PMF X) (cStar : Fin m)
    (hcStar : ∀ R : ℝ, ∀ c : Fin m, exExPrime W (Q c) R ≤ exExPrime W (Q cStar) R)
    {k n : ℕ → ℕ} (hk : ∀ r, 0 < k r) (hn : ∀ r, 0 < n r)
    (hn_top : Filter.Tendsto n Filter.atTop Filter.atTop)
    (hrate : Filter.Tendsto (fun r ↦ (k r : ℝ) / (n r : ℝ)) Filter.atTop (nhds t)) :
    ∃ (C : ∀ r, JSCCCode V X Y (k r) (n r)) (Q_seq : ℕ → PMF X),
      (∀ r, Q_seq r ∈ empTypes X (n r)) ∧
      (∀ r, (Q_seq r).support ⊆ (Q cStar).support) ∧
      (∀ x, Filter.Tendsto (fun r ↦ (Q_seq r x).toReal) Filter.atTop
        (nhds (Q cStar x).toReal)) ∧
      (∀ r v, (C r).encoder v ∈ typeClassFin (hn r) (Q_seq r)) ∧
      ∀ E' : ℝ, (E' : EReal) < primalPartitionExp P_V W t Q →
        ∀ᶠ r in Filter.atTop, jsccAvgErrProb P_V W (C r) ≤ Real.exp (-(n r : ℝ) * E') := by
  classical
  obtain ⟨Q_seq, hQ_mem, hQ_supp, _, hQ_tend⟩ := exists_empTypes_seq_approx (Q cStar) hn hn_top
  let Q₁ : Fin 1 → PMF X := fun _ ↦ Q cStar
  have hprimal_eq : primalPartitionExp P_V W t Q = primalPartitionExp P_V W t Q₁ := by
    rw [primalPartitionExp_def, primalPartitionExp_def]; refine iInf_congr fun R ↦ ?_; congr 1
    have hsup1 : (⨆ _ : Fin 1, exExPrime W (Q cStar) R) = exExPrime W (Q cStar) R :=
      le_antisymm (iSup_le fun _ ↦ le_rfl) (le_iSup (fun _ : Fin 1 ↦ exExPrime W (Q cStar) R) 0)
    rw [hsup1]
    exact le_antisymm (iSup_le fun c ↦ hcStar R c)
      (le_iSup (fun c : Fin m ↦ exExPrime W (Q c) R) cStar)
  let P_code : ∀ r, JSCCCode V X Y (k r) (n r) → Prop := fun r C₀ ↦
    ∀ v, C₀.encoder v ∈ typeClassFin (hn r) (Q_seq r)
  have hne : ∀ r, ∃ c₀, P_code r c₀ := fun r ↦ by
    obtain ⟨x_vec, hx_vec⟩ := (mem_empTypes_iff (hn r) (Q_seq r)).1 (hQ_mem r)
    exact ⟨⟨fun _ ↦ x_vec, fun _ _ ↦ Classical.arbitrary V⟩, fun _ ↦
      (mem_typeClassFin_iff (hn r) (Q_seq r) x_vec).2 hx_vec⟩
  obtain ⟨C, hC_code, hC_err⟩ := exists_achievable_code_of_forall_lt P_V W P_code hne
    (primalPartitionExp P_V W t Q) fun E' hE' ↦ by
    rw [hprimal_eq] at hE'
    obtain ⟨C', _, hC'_supp, hC'_err⟩ := two_class_threshold_step_for_family P_V W ht Nat.one_pos
      Q₁ hk hn hn_top hrate (fun r _ ↦ Q_seq r) (fun r _ ↦ hQ_mem r) (fun r _ ↦ hQ_supp r)
      (fun _ x ↦ hQ_tend x) hE'
    exact ⟨C', fun r v ↦ hC'_supp r v, hC'_err⟩
  exact ⟨C, Q_seq, hQ_mem, hQ_supp, hQ_tend, hC_code, hC_err⟩

end PrimalBestPartitionAndRemark

end Papers.arxiv_2507_03481

end
