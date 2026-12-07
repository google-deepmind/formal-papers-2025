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

public import Papers.arxiv_2507_03481.CsiszarDual

/-!
# Zero-Bhattacharyya Asymptotic Counterexample for `cor-csiszar-dual` (`arXiv:2507.03481v3`)

Constructs an explicit counterexample showing that without positive Bhattacharyya overlap
(`∀ x x', bhattacharyyaCoeff W x x' ≠ 0`), even the asymptotic type-wise equality
`dualPartitionExp P_V W t (Q_k k) → csiszarSecondExp P_V W t` in `cor-csiszar-dual` fails
in general (`cor_csiszar_dual_asymp_zero_bhatt_counterexample`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter Finset InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2507_03481

section ZeroBhattAsympCounterexample

private lemma bool_entropy_lt_log_two_of_ne_half (P : PMF Bool) (hne : (P true).toReal ≠ 1 / 2) :
    pmfShannonEntropyReal P < Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let p : ℝ := (P true).toReal
  have hp_nn : 0 ≤ p := ENNReal.toReal_nonneg
  have h1mp_eq : (P false).toReal = 1 - p := by
    have hs := P.sum_toReal_eq_one; rw [Fintype.sum_bool] at hs; dsimp [p]; linarith
  have h1mp_nn : 0 ≤ 1 - p := h1mp_eq ▸ ENNReal.toReal_nonneg
  rw [pmfShannonEntropyReal_def, Fintype.sum_bool, h1mp_eq]
  change Real.negMulLog p + Real.negMulLog (1 - p) < Real.log 2
  rcases hp_nn.eq_or_lt with hp0 | hp_pos
  · rw [← hp0, sub_zero, Real.negMulLog_zero, Real.negMulLog_one, add_zero]; exact hlog2
  rcases h1mp_nn.eq_or_lt with h1mp0 | h1mp_pos
  · have hp1 : p = 1 := by linarith
    rw [hp1, sub_self, Real.negMulLog_zero, Real.negMulLog_one, add_zero]; exact hlog2
  have hne1 : 1 / (2 * p) ≠ 1 := fun h ↦ by
    apply hne; linarith [(div_eq_one_iff_eq (by positivity : 2 * p ≠ 0)).1 h]
  have h1 := Real.log_lt_sub_one_of_pos (by positivity : 0 < 1 / (2 * p)) hne1
  have h2 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 / (2 * (1 - p)))
  have hm1 := mul_lt_mul_of_pos_left h1 hp_pos
  have hm2 := mul_le_mul_of_nonneg_left h2 h1mp_pos.le
  rw [one_div, Real.log_inv, Real.log_mul (by norm_num) hp_pos.ne'] at hm1
  rw [one_div, Real.log_inv, Real.log_mul (by norm_num) h1mp_pos.ne'] at hm2
  have hr1 : p * (2 * p)⁻¹ = 1 / 2 := by field_simp
  have hr2 : (1 - p) * (2 * (1 - p))⁻¹ = 1 / 2 := by field_simp
  rw [mul_sub, mul_one, hr1] at hm1
  rw [mul_sub, mul_one, hr2] at hm2
  rw [Real.negMulLog, Real.negMulLog]
  linarith

private lemma pure_fin3_bhattacharyyaCoeff {x x' : Fin 3} (h : x ≠ x') :
    InformationTheory.bhattacharyyaCoeff (PMF.pure : DiscreteChannel (Fin 3) (Fin 3)) x x' = 0 := by
  rw [InformationTheory.bhattacharyyaCoeff_def]
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  by_cases hyx : y = x
  · subst hyx; simp [PMF.pure_apply, h]
  · simp [PMF.pure_apply, hyx]

private lemma fin3_map_fst (J : PMF (Fin 3 × Fin 3)) (x : Fin 3) :
    J.map Prod.fst x = ∑ x' : Fin 3, J (x, x') := by
  classical
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  exact (Finset.sum_eq_single x (fun a _ ha ↦ by simp [ha.symm]) (by simp)).trans (by simp)

private lemma fin3_map_snd (J : PMF (Fin 3 × Fin 3)) (x : Fin 3) :
    J.map Prod.snd x = ∑ x' : Fin 3, J (x', x) := by
  classical
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  exact (Finset.sum_eq_single x (fun b _ hb ↦ by simp [hb.symm]) (by simp)).trans (by simp)

private lemma diag_of_admissible_pure_fin3 {Q : PMF (Fin 3)} {J : PMF (Fin 3 × Fin 3)}
    (hJ : J ∈ admissibleJointSet (PMF.pure : DiscreteChannel (Fin 3) (Fin 3)) Q) :
    (∀ x x' : Fin 3, x ≠ x' → J (x, x') = 0) ∧
    J.map Prod.snd = Q ∧
    pmfMutualInfo J = pmfShannonEntropyReal Q := by
  obtain ⟨hfst, hadm⟩ := hJ
  have hdiag : ∀ x x' : Fin 3, x ≠ x' → J (x, x') = 0 := fun x x' hne ↦ by
    by_contra hnz
    exact hadm x x' hnz (pure_fin3_bhattacharyyaCoeff hne)
  have hsnd_eq_fst : ∀ x : Fin 3, J.map Prod.snd x = J.map Prod.fst x := fun x ↦ by
    rw [fin3_map_fst, fin3_map_snd,
      Finset.sum_eq_single x (fun b _ hb ↦ hdiag b x hb)
        (fun hx ↦ False.elim (hx (Finset.mem_univ _))),
      Finset.sum_eq_single x (fun b _ hb ↦ hdiag x b hb.symm)
        (fun hx ↦ False.elim (hx (Finset.mem_univ _)))]
  have hsnd : J.map Prod.snd = Q := PMF.ext fun x ↦ (hsnd_eq_fst x).trans (congrArg (· x) hfst)
  have hmi : pmfMutualInfo J = pmfShannonEntropyReal Q := by
    rw [pmfMutualInfo_def, discreteKLDiv_eq_sum, pmfShannonEntropyReal_def, Fintype.sum_prod_type,
      hfst, hsnd]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_eq_single x]
    · by_cases hqx : Q x = 0
      · have hjx : J (x, x) = 0 := by
          by_contra hne
          have hpos : 0 < J.map Prod.fst x := by
            rw [fin3_map_fst]
            exact lt_of_lt_of_le (pos_iff_ne_zero.2 hne)
              (Finset.single_le_sum (f := fun b ↦ J (x, b)) (fun _ _ ↦ bot_le) (Finset.mem_univ x))
          exact hpos.ne' (congrArg (· x) hfst |>.trans hqx)
        simp [hqx, hjx]
      · have hqx_pos : 0 < (Q x).toReal := ENNReal.toReal_pos hqx (Q.apply_ne_top x)
        have hfst_sum : Q x = ∑ x' : Fin 3, J (x, x') := by rw [← hfst, fin3_map_fst]
        have hjx : J (x, x) = Q x := by
          rw [hfst_sum, Finset.sum_eq_single x]
          · intro b _ hb; exact hdiag x b hb.symm
          · intro hx; exact False.elim (hx (Finset.mem_univ x))
        rw [hjx, div_mul_eq_div_div, div_self hqx_pos.ne', one_div, Real.log_inv, Real.negMulLog]
        ring
    · intro x' _ hx'; simp [hdiag x x' hx'.symm]
    · intro hx; exact False.elim (hx (Finset.mem_univ x))
  exact ⟨hdiag, hsnd, hmi⟩

private lemma exExPrime_pure_fin3_eq_top {Q : PMF (Fin 3)} {R : ℝ}
    (hR : R < pmfShannonEntropyReal Q) :
    exExPrime (PMF.pure : DiscreteChannel (Fin 3) (Fin 3)) Q R = ⊤ := by
  rw [exExPrime_def, iInf_eq_top]
  rintro ⟨J, hJ_adm, hJ_mi⟩
  have hmi := (diag_of_admissible_pure_fin3 hJ_adm).2.2
  exact False.elim (hR.not_ge (hmi ▸ hJ_mi))

private lemma dualRatewiseObj_eq_top_of_exExPrime_eq_top {V X Y : Type*}
    [Fintype V] [Fintype X] [Fintype Y] (P_V : PMF V) (W : DiscreteChannel X Y)
    {t : ℝ} (ht : 0 < t) (Q' : PMF X) {R : ℝ} (htop : exExPrime W Q' R = ⊤) :
    dualRatewiseObj P_V W t Q' R = ⊤ := by
  rw [dualRatewiseObj_eq P_V W ht Q' R, htop]
  have hbot : (t : EReal) * sourceExponent (R / t) P_V ≠ ⊥ :=
    (lt_of_lt_of_le (EReal.bot_lt_coe 0)
      (mul_nonneg (EReal.coe_nonneg.2 ht.le) (sourceExponent_nonneg _ P_V))).ne'
  exact EReal.add_top_of_ne_bot hbot

/-- Asymptotic counterexample showing that without positive Bhattacharyya overlap
(`∀ x x', bhattacharyyaCoeff W x x' ≠ 0`), even the asymptotic type-wise statement of Corollary
`cor-csiszar-dual` fails in general: for `V = Bool`, `P_V = uniformFintype Bool`, `t = 1`,
`X = Y = Fin 3`, `W x = PMF.pure x`, every `k`-type `P ∈ empTypes Bool k` occurs in `P_enum k`
and `Q_k k i` maximizes `dualRatewiseObj` at `R_i = 1 * H(P_enum k i)`, yet along all odd
blocklengths `k = 2 * r + 1`, `H(P_enum k i) < log 2` forces `Q_k k i = Q₀₁` with
`dualPartitionExp P_V W 1 (Q_k (2 * r + 1)) = 0`, whereas `csiszarSecondExp P_V W 1 = ⊤`,
refuting `Tendsto (fun k ↦ dualPartitionExp P_V W 1 (Q_k k)) atTop` convergence to
`csiszarSecondExp P_V W 1`. -/
theorem cor_csiszar_dual_asymp_zero_bhatt_counterexample :
    let P_V : PMF Bool := PMF.uniformFintype Bool
    let W : DiscreteChannel (Fin 3) (Fin 3) := PMF.pure
    let Q₀₁ : PMF (Fin 3) := (PMF.uniformFintype Bool).map (fun b ↦ if b then (0 : Fin 3) else 1)
    let Q_unif3 : PMF (Fin 3) := PMF.uniformFintype (Fin 3)
    let m : ℕ → ℕ := fun k ↦ k + 1
    let P_enum : ∀ k, Fin (m k) → PMF Bool := fun k i ↦
      if hk : 0 < k then empType hk (fun j : Fin k ↦ decide (j.1 < i.1))
      else PMF.uniformFintype Bool
    let Q_k : ∀ k, Fin (m k) → PMF (Fin 3) := fun k i ↦
      if pmfShannonEntropyReal (P_enum k i) < Real.log 2 then Q₀₁ else Q_unif3
    (∀ k, 0 < m k) ∧
    (∀ k, 0 < k → ∀ P ∈ empTypes Bool k, P.support ⊆ P_V.support →
      ∃ i : Fin (m k), P_enum k i = P) ∧
    (∀ k (i : Fin (m k)) (Q' : PMF (Fin 3)),
      dualRatewiseObj P_V W 1 Q' (1 * pmfShannonEntropyReal (P_enum k i)) ≤
        dualRatewiseObj P_V W 1 (Q_k k i) (1 * pmfShannonEntropyReal (P_enum k i))) ∧
    (∀ r : ℕ, dualPartitionExp P_V W 1 (Q_k (2 * r + 1)) = 0) ∧
    csiszarSecondExp P_V W 1 = ⊤ ∧
    ¬ Filter.Tendsto (fun k ↦ dualPartitionExp P_V W 1 (Q_k k))
        Filter.atTop (nhds (csiszarSecondExp P_V W 1)) := by
  classical
  intro P_V W Q₀₁ Q_unif3 m P_enum Q_k
  have hm : ∀ k, 0 < m k := fun k ↦ Nat.succ_pos k
  have hQ01_val : Q₀₁ 0 = (2 : ℝ≥0∞)⁻¹ ∧ Q₀₁ 1 = (2 : ℝ≥0∞)⁻¹ ∧ Q₀₁ 2 = 0 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
      simp [PMF.uniformFintype_apply]
    · rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
      simp [PMF.uniformFintype_apply]
    · rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
      simp
  have hQ01_H : pmfShannonEntropyReal Q₀₁ = Real.log 2 := by
    rw [pmfShannonEntropyReal_def, Fin.sum_univ_three, hQ01_val.1, hQ01_val.2.1, hQ01_val.2.2]
    simp [ENNReal.toReal_inv, Real.negMulLog, Real.log_inv]; ring
  have hQu3_H : pmfShannonEntropyReal Q_unif3 = Real.log 3 := by
    rw [pmfShannonEntropyReal_def]
    have ht : ∀ x : Fin 3, Real.negMulLog (Q_unif3 x).toReal = Real.log 3 / 3 := fun x ↦ by
      simp [Q_unif3, PMF.uniformFintype_apply, Real.negMulLog, Real.log_inv]; ring
    simp_rw [ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hPV_H : pmfShannonEntropyReal P_V = Real.log 2 := by
    rw [pmfShannonEntropyReal_def, Fintype.sum_bool]
    simp [P_V, PMF.uniformFintype_apply, Real.negMulLog, Real.log_inv]; ring
  have hcov : ∀ k, 0 < k → ∀ P ∈ empTypes Bool k, P.support ⊆ P_V.support →
      ∃ i : Fin (m k), P_enum k i = P := fun k hk P hP _ ↦ by
    obtain ⟨v, rfl⟩ := (mem_empTypes_iff hk P).1 hP
    let c : ℕ := (Finset.univ.filter fun j : Fin k ↦ v j = true).card
    have hc_le : c ≤ k := (Finset.card_filter_le _ _).trans_eq (Finset.card_fin k)
    refine ⟨⟨c, Nat.lt_succ_of_le hc_le⟩, PMF.ext fun b ↦ ?_⟩
    refine (ENNReal.toReal_eq_toReal_iff' ((P_enum k ⟨c, Nat.lt_succ_of_le hc_le⟩).apply_ne_top b)
      ((empType hk v).apply_ne_top b)).1 ?_
    have htrue : (P_enum k ⟨c, Nat.lt_succ_of_le hc_le⟩ true).toReal =
        (empType hk v true).toReal := by
      dsimp only [P_enum]; rw [dite_eq_left hk, toReal_empType_apply, toReal_empType_apply]
      congr 1; norm_cast
      have hcard : (Finset.univ.filter fun j : Fin k ↦ decide (j.1 < c) = true).card = c := by
        refine (Finset.card_bij (fun (t : Fin c) _ ↦ (⟨t.1, lt_of_lt_of_le t.2 hc_le⟩ : Fin k))
          (fun t _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [t.2]⟩)
          (fun t₁ _ t₂ _ h ↦ Fin.ext (congrArg (Fin.val : Fin k → ℕ) h)) fun j hj ↦ ?_).symm.trans
          (Finset.card_fin c)
        have hjc : j.1 < c := by simpa using (Finset.mem_filter.1 hj).2
        exact ⟨⟨j.1, hjc⟩, Finset.mem_univ _, Fin.ext rfl⟩
      exact hcard
    cases b
    · have hs1 := (P_enum k ⟨c, Nat.lt_succ_of_le hc_le⟩).sum_toReal_eq_one
      have hs2 := (empType hk v).sum_toReal_eq_one
      rw [Fintype.sum_bool] at hs1 hs2; linarith
    · exact htrue
  have hopt : ∀ k (i : Fin (m k)) (Q' : PMF (Fin 3)),
      dualRatewiseObj P_V W 1 Q' (1 * pmfShannonEntropyReal (P_enum k i)) ≤
        dualRatewiseObj P_V W 1 (Q_k k i) (1 * pmfShannonEntropyReal (P_enum k i)) :=
    fun k i Q' ↦ by
    dsimp only [Q_k]
    split_ifs with hlt
    · have htop : exExPrime W Q₀₁ (1 * pmfShannonEntropyReal (P_enum k i)) = ⊤ :=
        exExPrime_pure_fin3_eq_top (by rw [hQ01_H, one_mul]; exact hlt)
      rw [dualRatewiseObj_eq_top_of_exExPrime_eq_top P_V W one_pos Q₀₁ htop]; exact le_top
    · have hle2 : pmfShannonEntropyReal (P_enum k i) ≤ Real.log 2 := by
        simpa [Fintype.card_bool] using pmfShannonEntropyReal_le_log_card (P_enum k i)
      have hlt3 : 1 * pmfShannonEntropyReal (P_enum k i) < pmfShannonEntropyReal Q_unif3 := by
        rw [one_mul, hQu3_H]
        exact hle2.trans_lt (Real.log_lt_log (by norm_num) (by norm_num))
      have htop : exExPrime W Q_unif3 (1 * pmfShannonEntropyReal (P_enum k i)) = ⊤ :=
        exExPrime_pure_fin3_eq_top hlt3
      rw [dualRatewiseObj_eq_top_of_exExPrime_eq_top P_V W one_pos Q_unif3 htop]; exact le_top
  have hodd_lt : ∀ r : ℕ, ∀ i : Fin (m (2 * r + 1)),
      pmfShannonEntropyReal (P_enum (2 * r + 1) i) < Real.log 2 := fun r i ↦ by
    apply bool_entropy_lt_log_two_of_ne_half
    have hk_pos : 0 < 2 * r + 1 := Nat.succ_pos _
    dsimp only [P_enum]; rw [dite_eq_left hk_pos, toReal_empType_apply]
    let c := min i.1 (2 * r + 1)
    have hc_le : c ≤ 2 * r + 1 := min_le_right _ _
    have hcard : (Finset.univ.filter fun j : Fin (2 * r + 1) ↦ decide (j.1 < i.1) = true).card =
        c := by
      refine (Finset.card_bij
        (fun (t : Fin c) _ ↦ (⟨t.1, lt_of_lt_of_le t.2 hc_le⟩ : Fin (2 * r + 1)))
        (fun t _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _,
          by simp [lt_of_lt_of_le t.2 (min_le_left _ _)]⟩)
        (fun t₁ _ t₂ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (2 * r + 1) → ℕ) h))
        fun j hj ↦ ?_).symm.trans (Finset.card_fin c)
      have hji : j.1 < i.1 := by simpa using (Finset.mem_filter.1 hj).2
      exact ⟨⟨j.1, lt_min hji j.2⟩, Finset.mem_univ _, Fin.ext rfl⟩
    rw [hcard]; intro hhalf
    have hk_ne : ((2 * r + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk_pos.ne'
    have heq : (2 * c : ℝ) = ((2 * r + 1 : ℕ) : ℝ) := by
      linarith [(div_eq_iff hk_ne).1 hhalf]
    have hnat : 2 * c = 2 * r + 1 := by exact_mod_cast heq
    omega
  have hQ01_const : ∀ r : ℕ, dualPartitionExp P_V W 1 (Q_k (2 * r + 1)) = 0 := fun r ↦ by
    have hQeq : Q_k (2 * r + 1) = fun _ ↦ Q₀₁ := funext fun i ↦ by
      dsimp only [Q_k]; rw [ite_eq_left (hodd_lt r i)]
    rw [hQeq, ← primalPartitionExp_eq_dualPartitionExp P_V W one_pos (hm _) (fun _ ↦ Q₀₁),
      primalPartitionExp_def]
    let P_diag : PMF (Fin 3 × Fin 3) :=
      PMF.ofFintype (fun z ↦ if z.1 = z.2 then Q₀₁ z.1 else 0) (by
        rw [Fintype.sum_prod_type]
        have heq : ∑ x : Fin 3, ∑ x' : Fin 3,
            (if (x, x').1 = (x, x').2 then Q₀₁ (x, x').1 else 0) = ∑ x : Fin 3, Q₀₁ x :=
          Finset.sum_congr rfl fun x _ ↦ by
            rw [Finset.sum_eq_single x]
            · simp
            · intro b _ hb; simp [hb.symm]
            · simp
        rw [heq]; exact (tsum_fintype _).symm.trans Q₀₁.tsum_coe)
    have hdiag_fst : P_diag.map Prod.fst = Q₀₁ := PMF.ext fun x ↦ by
      rw [fin3_map_fst, Finset.sum_eq_single x]
      · simp [P_diag]
      · intro b _ hb; simp [P_diag, hb.symm]
      · intro hx; exact False.elim (hx (Finset.mem_univ x))
    have hdiag_adm : P_diag ∈ admissibleJointSet W Q₀₁ := ⟨hdiag_fst, fun x x' hne ↦ by
      by_cases hxx : x = x'
      · subst hxx; rw [InformationTheory.bhattacharyyaCoeff_self]; exact one_ne_zero
      · exact False.elim (hne (by simp [P_diag, hxx]))⟩
    have hdiag_mi : pmfMutualInfo P_diag = Real.log 2 :=
      hQ01_H ▸ (diag_of_admissible_pure_fin3 hdiag_adm).2.2
    have hex_le0 : exExPrime W Q₀₁ (Real.log 2) ≤ 0 := by
      rw [exExPrime_def]
      refine (iInf_le (fun P' : {P' : PMF (Fin 3 × Fin 3) //
          P' ∈ admissibleJointSet W Q₀₁ ∧ pmfMutualInfo P' ≤ Real.log 2} ↦
        (((∑ x : Fin 3, ∑ x' : Fin 3, (P'.1 (x, x')).toReal * bhattacharyyaDist W x x') +
          pmfMutualInfo P'.1 - Real.log 2 : ℝ) : EReal))
        ⟨P_diag, hdiag_adm, hdiag_mi.le⟩).trans_eq ?_
      dsimp only
      have hsum0 : ∑ x : Fin 3, ∑ x' : Fin 3,
          (P_diag (x, x')).toReal * bhattacharyyaDist W x x' = 0 :=
        Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun x' _ ↦ by
          by_cases hxx : x = x'
          · subst hxx; simp
          · simp [P_diag, hxx]
      rw [hsum0, zero_add, hdiag_mi, sub_self, EReal.coe_zero]
    have hex_ge0 : ∀ R ≤ Real.log 2, (0 : EReal) ≤ exExPrime W Q₀₁ R := fun R hR ↦ by
      rw [exExPrime_def]; refine le_iInf fun ⟨J, hJ_adm, _⟩ ↦ ?_
      dsimp only; rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
      have hmi := (diag_of_admissible_pure_fin3 hJ_adm).2.2
      have hsum_nn : 0 ≤ ∑ x : Fin 3, ∑ x' : Fin 3,
          (J (x, x')).toReal * bhattacharyyaDist W x x' :=
        Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun x' _ ↦
          mul_nonneg ENNReal.toReal_nonneg (bhattacharyyaDist_nonneg W x x')
      linarith [hQ01_H ▸ hmi]
    have hsrc0 : sourceExponent (Real.log 2 / 1) P_V = 0 := by
      rw [div_one]; refine le_antisymm ?_ (sourceExponent_nonneg _ P_V)
      rw [sourceExponent_def]
      exact (iInf_le (fun Q : {Q : PMF Bool // Real.log 2 ≤ pmfShannonEntropyReal Q} ↦
        klDivPMF Q.1 P_V) ⟨P_V, hPV_H.ge⟩).trans_eq (klDivPMF_self P_V)
    refine le_antisymm ?_ (le_iInf fun R ↦ ?_)
    · refine (iInf_le _ (Real.log 2)).trans ?_
      rw [hsrc0, EReal.coe_one, one_mul, zero_add,
        show (⨆ _ : Fin (m (2 * r + 1)), exExPrime W Q₀₁ (Real.log 2)) =
          exExPrime W Q₀₁ (Real.log 2) from iSup_const]
      exact hex_le0
    · rcases le_or_gt R (Real.log 2) with hR_le | hR_gt
      · have hsup_ge : (0 : EReal) ≤ ⨆ _ : Fin (m (2 * r + 1)), exExPrime W Q₀₁ R :=
          (hex_ge0 R hR_le).trans (le_iSup (fun _ : Fin (m (2 * r + 1)) ↦ exExPrime W Q₀₁ R)
            ⟨0, hm _⟩)
        simpa using add_le_add
          (mul_nonneg (EReal.coe_nonneg.2 zero_le_one) (sourceExponent_nonneg _ P_V)) hsup_ge
      · have hPV_ncard : P_V.support.ncard = 2 := by
          have hs : P_V.support = Set.univ := Set.eq_univ_of_forall fun b ↦ by
            rw [PMF.mem_support_iff]; simp [P_V, PMF.uniformFintype_apply]
          rw [hs, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_bool]
        have htop_src := sourceExponent_eq_top_of_gt P_V
          (show Real.log (P_V.support.ncard : ℝ) < R / 1 by
            rw [div_one, hPV_ncard]; exact_mod_cast hR_gt)
        have hsup_bot : (⨆ _ : Fin (m (2 * r + 1)), exExPrime W Q₀₁ R) ≠ ⊥ := by
          have h1 : ((exPrime W Q₀₁ 1 - 1 * R : ℝ) : EReal) ≤ exExPrime W Q₀₁ R :=
            (exExPrime_eq_dual W Q₀₁ R).symm ▸ le_iSup (fun ρ : {ρ : ℝ // 1 ≤ ρ} ↦
              ((exPrime W Q₀₁ ρ.1 - ρ.1 * R : ℝ) : EReal)) ⟨1, le_rfl⟩
          exact (lt_of_lt_of_le (EReal.bot_lt_coe _)
            (h1.trans (le_iSup (fun _ : Fin (m (2 * r + 1)) ↦ exExPrime W Q₀₁ R)
              ⟨0, hm _⟩))).ne'
        rw [htop_src, EReal.coe_one, one_mul, EReal.top_add_of_ne_bot hsup_bot]; exact le_top
  have hcs_top : csiszarSecondExp P_V W 1 = ⊤ := by
    rw [csiszarSecondExp_def, iInf_eq_top]; intro R
    rcases le_or_gt R (Real.log 2) with hR_le | hR_gt
    · have hlt3 : R < pmfShannonEntropyReal Q_unif3 := by
        rw [hQu3_H]; exact hR_le.trans_lt (Real.log_lt_log (by norm_num) (by norm_num))
      have htop_ex : (⨆ Q : PMF (Fin 3), exExPrime W Q R) = ⊤ :=
        eq_top_iff.2 ((exExPrime_pure_fin3_eq_top hlt3).symm.trans_le
          (le_iSup (fun Q : PMF (Fin 3) ↦ exExPrime W Q R) Q_unif3))
      have hbot_src : ((1 : ℝ) : EReal) * sourceExponent (R / 1) P_V ≠ ⊥ :=
        (lt_of_lt_of_le (EReal.bot_lt_coe 0)
          (mul_nonneg (EReal.coe_nonneg.2 zero_le_one) (sourceExponent_nonneg _ P_V))).ne'
      rw [htop_ex, EReal.add_top_of_ne_bot hbot_src]
    · have hPV_ncard : P_V.support.ncard = 2 := by
        have hs : P_V.support = Set.univ := Set.eq_univ_of_forall fun b ↦ by
          rw [PMF.mem_support_iff]; simp [P_V, PMF.uniformFintype_apply]
        rw [hs, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_bool]
      have htop_src := sourceExponent_eq_top_of_gt P_V
        (show Real.log (P_V.support.ncard : ℝ) < R / 1 by
          rw [div_one, hPV_ncard]; exact_mod_cast hR_gt)
      have hsup_bot : (⨆ Q : PMF (Fin 3), exExPrime W Q R) ≠ ⊥ := by
        have h1 : ((exPrime W Q₀₁ 1 - 1 * R : ℝ) : EReal) ≤ exExPrime W Q₀₁ R :=
          (exExPrime_eq_dual W Q₀₁ R).symm ▸ le_iSup (fun ρ : {ρ : ℝ // 1 ≤ ρ} ↦
            ((exPrime W Q₀₁ ρ.1 - ρ.1 * R : ℝ) : EReal)) ⟨1, le_rfl⟩
        exact (lt_of_lt_of_le (EReal.bot_lt_coe _)
          (h1.trans (le_iSup (fun Q : PMF (Fin 3) ↦ exExPrime W Q R) Q₀₁))).ne'
      rw [htop_src, EReal.coe_one, one_mul, EReal.top_add_of_ne_bot hsup_bot]
  have hnot_tend : ¬ Filter.Tendsto (fun k ↦ dualPartitionExp P_V W 1 (Q_k k))
      Filter.atTop (nhds (csiszarSecondExp P_V W 1)) := by
    intro hT; rw [hcs_top] at hT
    have hev := (tendsto_order.1 hT).1 (1 : EReal) (EReal.coe_lt_top 1)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
    have hlt := hN (2 * N + 1) (by omega)
    rw [hQ01_const N] at hlt
    exact ((by simp : (0 : EReal) < 1).trans hlt).false
  exact ⟨hm, hcov, hopt, hQ01_const, hcs_top, hnot_tend⟩

end ZeroBhattAsympCounterexample

end Papers.arxiv_2507_03481

end
