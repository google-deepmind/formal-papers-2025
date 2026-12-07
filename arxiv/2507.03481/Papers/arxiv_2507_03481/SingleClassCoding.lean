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

import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Single-Class Expurgated JSCC Coding and BSC Non-Vacuity (`arXiv:2507.03481v3`)

Single-composition (unpartitioned) expurgation bounds, comparison with Csiszár's first expurgated
exponent, and concrete BSC non-vacuity checks for Moeini and Guillén i Fàbregas,
*Class-Based Expurgation Attains Csiszár's Expurgated Source-Channel Exponent*
(`arXiv:2507.03481v3`, Section IV):
* `lem_primal_nopart_opt_nonasymp`, `lem_primal_nopart_opt` (Lemma `lem-primal-nopart-opt`)
* `cor_primal_nopart_opt` (Corollary `cor-primal-nopart-opt`, `eq-no-part-best-dual`)
* `gallagerNoPartDualExp_le_csiszarFirstExp`
* `bsc_jscc_nonvacuity`
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter Finset InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2507_03481

/-! ### Single-Class Coding (`lem-primal-nopart-opt` & `cor-primal-nopart-opt`) -/

section SingleClass

/-- Finite-blocklength single-composition expurgation bound (`lem-primal-nopart-opt`, finite
$n$): for `Q ∈ empTypes X n` and `1 ≤ ρ₀`, there exists a single-composition codebook `C`
using `typeClassFin hn Q` satisfying the `ex W Q ρ` error bound simultaneously for all
`ρ ∈ [1, ρ₀]`. -/
theorem lem_primal_nopart_opt_nonasymp
    {V X Y : Type*} [Fintype V] [Nonempty V] [Fintype X] [Nonempty X] [Fintype Y]
    (P_V : PMF V) (W : DiscreteChannel X Y) {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    {Q : PMF X} (hQ : Q ∈ empTypes X n) {ρ₀ : ℝ} (hρ₀ : 1 ≤ ρ₀) :
    ∃ C : JSCCCode V X Y k n,
      (∀ v : Fin k → V, C.encoder v ∈ typeClassFin hn Q) ∧
      ∀ ρ : ℝ, 1 ≤ ρ → ρ ≤ ρ₀ →
        jsccAvgErrProb P_V W C ≤
          (12 * ((empTypes V k).card : ℝ) ^ 2) ^ ρ₀ * ((empTypes V k).card : ℝ) ^ 2 *
            (n + 1 : ℝ) ^ (ρ * Fintype.card X) *
            Real.exp (-(n : ℝ) * (ex W Q ρ - ((k : ℝ) / (n : ℝ)) * sourceExpGallager ρ P_V)) := by
  let q : PMF V → (Fin n → X) → (Fin n → Y) → ℝ :=
    fun P x y ↦ (InformationTheory.dmcExtend n W x y).toReal * mapTypeWeight P_V k P
  let P_X : PMF V → PMF (Fin n → X) := fun _ ↦ uniformTypeClassPMF hn hQ
  obtain ⟨C, hC_supp, hC_bound⟩ := lem_expurgation_jscc_nonasymp W hk q P_X hρ₀
  refine ⟨C, fun v ↦ by simpa [P_X, uniformTypeClassPMF_support] using hC_supp v,
    fun ρ h1ρ hρ_le ↦ ?_⟩
  have hρ_pos : 0 < ρ := by linarith
  let dKL : PMF V → ℝ := fun P ↦ discreteKLDiv (fun u ↦ (P u).toReal) (fun u ↦ (P_V u).toReal)
  have hobj_bound : ∀ a : X → ℝ, jsccAvgErrProb P_V W C ≤
      (12 * ((empTypes V k).card : ℝ) ^ 2) ^ ρ₀ * ((empTypes V k).card : ℝ) ^ 2 *
        (n + 1 : ℝ) ^ (ρ * Fintype.card X) *
        Real.exp (-(n : ℝ) * (exObj W Q a ρ -
          ((k : ℝ) / (n : ℝ)) * sourceExpGallager ρ P_V)) := fun a ↦ by
    let wPos : PMF V → ℝ := fun P ↦
      @ite ℝ (P.support ⊆ P_V.support) (Classical.propDecidable _) (mapTypeWeight P_V k P) 1
    have hwPos_pos : ∀ P, 0 < wPos P := fun P ↦ by
      dsimp only [wPos]; split_ifs with hP
      · rw [mapTypeWeight_def, ite_eq_left hP]; exact Real.exp_pos _
      · exact zero_lt_one
    let rhs : ℝ := (n + 1 : ℝ) ^ (ρ * Fintype.card X) *
      Real.exp (-(n : ℝ) * (exObj W Q a ρ - ((k : ℝ) / (n : ℝ)) * sourceExpGallager ρ P_V))
    have hterm_le : ∀ (P_i P_j : PMF V), P_i.support ⊆ P_V.support →
        ∀ {v : Fin k → V}, v ∈ typeClassFin hk P_i →
        (expectedTypewiseErrProbRpow W hk q P_X v P_j ρ) ^ ρ ≤
          (1 / Real.exp (-(k : ℝ) * dKL P_i)) * rhs := by
      intro P_i P_j hPi_supp v hv
      have hv_type : empType hk v = P_i := (mem_typeClassFin_iff hk P_i v).1 hv
      by_cases hPj_supp : P_j.support ⊆ P_V.support
      · have hexp_eq : expectedTypewiseErrProbRpow W hk q P_X v P_j ρ =
            expectedTypewiseErrProbRpow W hk
              (fun P x y ↦ (InformationTheory.dmcExtend n W x y).toReal * wPos P)
              P_X v P_j ρ := by
          rw [expectedTypewiseErrProbRpow_def, expectedTypewiseErrProbRpow_def]
          refine tsum_congr fun c ↦ ?_; congr 2
          rw [typewiseMetricErrProb_def, typewiseMetricErrProb_def]
          refine sum_congr rfl fun y _ ↦ ?_
          have hPi_eq : wPos (empType hk v) = mapTypeWeight P_V k (empType hk v) := by
            rw [hv_type]; dsimp only [wPos]; exact ite_eq_left hPi_supp
          have hPj_eq : wPos P_j = mapTypeWeight P_V k P_j := by
            dsimp only [wPos]; exact ite_eq_left hPj_supp
          have hcond : (∃ v' ∈ typeClassFin hk P_j, v' ≠ v ∧
              q (empType hk v) (c v) y ≤ q P_j (c v') y) ↔
            (∃ v' ∈ typeClassFin hk P_j, v' ≠ v ∧
              (InformationTheory.dmcExtend n W (c v) y).toReal * wPos (empType hk v) ≤
                (InformationTheory.dmcExtend n W (c v') y).toReal * wPos P_j) := by
            dsimp only [q]; rw [hPi_eq, hPj_eq]
          by_cases h1 : ∃ v' ∈ typeClassFin hk P_j, v' ≠ v ∧
              q (empType hk v) (c v) y ≤ q P_j (c v') y
          · rw [ite_eq_left h1, ite_eq_left (hcond.1 h1)]
          · rw [ite_eq_right h1, ite_eq_right (fun h2 ↦ h1 (hcond.2 h2))]
        rw [hexp_eq]
        have hrpow := Real.rpow_le_rpow (expectedTypewiseErrProbRpow_nonneg W hk _ P_X v P_j ρ)
          (expectedTypewiseErrProbRpow_le_bhattacharyya W hk hwPos_pos P_X hv P_j h1ρ) hρ_pos.le
        let pairZ : ℝ := ∑ x : Fin n → X, ∑ x' : Fin n → X,
          (uniformTypeClassPMF hn hQ x).toReal * (uniformTypeClassPMF hn hQ x').toReal *
            (InformationTheory.bhattacharyyaCoeff (InformationTheory.dmcExtend n W) x x') ^ (1 / ρ)
        have hpairZ_nn : 0 ≤ pairZ := sum_nonneg fun x _ ↦ sum_nonneg fun x' _ ↦
          mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
            (Real.rpow_nonneg (InformationTheory.bhattacharyyaCoeff_nonneg _ x x') _)
        have hsqrt_nn : 0 ≤ (Real.sqrt (wPos P_j / wPos P_i)) ^ (1 / ρ) :=
          Real.rpow_nonneg (Real.sqrt_nonneg _) _
        have hcard_nn : (0 : ℝ) ≤ ((typeClassFin hk P_j).card : ℝ) := Nat.cast_nonneg _
        rw [Real.mul_rpow (mul_nonneg hsqrt_nn hcard_nn) hpairZ_nn,
          Real.mul_rpow hsqrt_nn hcard_nn, ← Real.rpow_mul (Real.sqrt_nonneg _),
          one_div_mul_cancel hρ_pos.ne', Real.rpow_one] at hrpow
        have hsqrt_eq : Real.sqrt (wPos P_j / wPos P_i) =
            (1 / Real.exp (-(k : ℝ) * dKL P_i)) * Real.exp (-(k : ℝ) * dKL P_j) := by
          have hwj : wPos P_j = Real.exp (-2 * (k : ℝ) * dKL P_j) := by
            dsimp only [wPos, dKL]
            rw [ite_eq_left hPj_supp, mapTypeWeight_def, ite_eq_left hPj_supp]
          have hwi : wPos P_i = Real.exp (-2 * (k : ℝ) * dKL P_i) := by
            dsimp only [wPos, dKL]
            rw [ite_eq_left hPi_supp, mapTypeWeight_def, ite_eq_left hPi_supp]
          rw [hwj, hwi, ← Real.exp_sub, show -2 * (k : ℝ) * dKL P_j - -2 * (k : ℝ) * dKL P_i =
              (2 : ℕ) * (-(k : ℝ) * dKL P_j - -(k : ℝ) * dKL P_i) by push_cast; ring,
            Real.exp_nat_mul, Real.sqrt_sq (Real.exp_pos _).le, Real.exp_sub, div_eq_mul_inv,
            one_div, mul_comm]
        have hcard_le : ((typeClassFin hk P_j).card : ℝ) ^ ρ ≤
            Real.exp ((k : ℝ) * (ρ * pmfShannonEntropyReal P_j)) := by
          have hc := Real.rpow_le_rpow hcard_nn (card_typeClassFin_le_exp hk P_j) hρ_pos.le
          rw [← Real.exp_mul] at hc; exact hc.trans_eq (by congr 1; ring)
        have hsrc_le : Real.exp (-(k : ℝ) * dKL P_j) *
            Real.exp ((k : ℝ) * (ρ * pmfShannonEntropyReal P_j)) ≤
            Real.exp ((n : ℝ) * (((k : ℝ) / (n : ℝ)) * sourceExpGallager ρ P_V)) := by
          rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
          have hmul := mul_le_mul_of_nonneg_left
            (mul_entropy_sub_klDiv_le_sourceExpGallager hρ_pos.le P_V P_j hPj_supp)
            (Nat.cast_nonneg k)
          have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.2 hn).ne'
          rw [show (n : ℝ) * ((k : ℝ) / (n : ℝ) * sourceExpGallager ρ P_V) =
              (k : ℝ) * sourceExpGallager ρ P_V by field_simp]
          dsimp only [dKL]; linarith
        have hpair := sum_uniformTypeClass_same_bhattacharyya_rpow_le_exObj hn W hQ a hρ_pos
        calc _ ≤ Real.sqrt (wPos P_j / wPos P_i) * ((typeClassFin hk P_j).card : ℝ) ^ ρ *
                pairZ ^ ρ := hrpow
          _ ≤ ((1 / Real.exp (-(k : ℝ) * dKL P_i)) * Real.exp (-(k : ℝ) * dKL P_j)) *
                Real.exp ((k : ℝ) * (ρ * pmfShannonEntropyReal P_j)) *
                (((n + 1 : ℝ) ^ (ρ * Fintype.card X)) * Real.exp (-(n : ℝ) * exObj W Q a ρ)) := by
              rw [hsqrt_eq]; exact mul_le_mul (mul_le_mul_of_nonneg_left hcard_le (by positivity))
                hpair (Real.rpow_nonneg hpairZ_nn _) (by positivity)
          _ ≤ (1 / Real.exp (-(k : ℝ) * dKL P_i)) * rhs := by
              rw [show ∀ A B C D E : ℝ, A * B * C * (D * E) = A * (D * ((B * C) * E)) by
                intros; ring]
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
                (by positivity)
              exact (mul_le_mul_of_nonneg_right hsrc_le (Real.exp_pos _).le).trans_eq
                (by rw [← Real.exp_add]; congr 1; ring)
      · have hw_Pj0 : mapTypeWeight P_V k P_j = 0 := by
          rw [mapTypeWeight_def, ite_eq_right hPj_supp]
        have htw_zero : ∀ c : (Fin k → V) → (Fin n → X),
            typewiseMetricErrProb W hk q c v P_j = 0 := fun c ↦ by
          rw [typewiseMetricErrProb_def]; refine sum_eq_zero fun y _ ↦ ?_
          split_ifs with hex
          · obtain ⟨v', _, _, hq_le⟩ := hex
            dsimp only [q] at hq_le; rw [hv_type, hw_Pj0, mul_zero] at hq_le
            have hnn : 0 ≤ (InformationTheory.dmcExtend n W (c v) y).toReal :=
              ENNReal.toReal_nonneg
            have hw_pos : 0 < mapTypeWeight P_V k P_i := by
              rw [mapTypeWeight_def, ite_eq_left hPi_supp]; exact Real.exp_pos _
            nlinarith
          · rfl
        have hexp_zero : expectedTypewiseErrProbRpow W hk q P_X v P_j ρ = 0 := by
          classical rw [expectedTypewiseErrProbRpow_def, tsum_fintype]
          exact sum_eq_zero fun c _ ↦ by
            rw [htw_zero c, Real.zero_rpow (one_div_ne_zero hρ_pos.ne'), mul_zero]
        rw [hexp_zero, Real.zero_rpow hρ_pos.ne']; positivity
    rw [jsccAvgErrProb_def,
      sum_fiberwise_empTypes hk (fun v ↦ (PMF.iidPMF k P_V v).toReal * jsccCodewordErrProb W C v)]
    let B : ℝ := (12 * ((empTypes V k).card : ℝ) ^ 2) ^ ρ₀ * ((empTypes V k).card : ℝ) * rhs
    have houter : ∀ P_i ∈ empTypes V k,
        (∑ v ∈ typeClassFin hk P_i, (PMF.iidPMF k P_V v).toReal * jsccCodewordErrProb W C v) ≤
          B :=
      fun P_i hPi ↦ by
        by_cases hPi_supp : P_i.support ⊆ P_V.support
        · let E_i : ℝ := Real.exp (-(k : ℝ) * dKL P_i)
          have hEi_pos : 0 < E_i := Real.exp_pos _
          have hv_le : ∀ v ∈ typeClassFin hk P_i, jsccCodewordErrProb W C v ≤ (1 / E_i) * B :=
            fun v hv ↦ by
              have h1 := hC_bound P_i hPi v hv (fun _ _ ↦ ρ) fun _ _ ↦ ⟨hρ_pos, hρ_le⟩
              have hsum_j : (∑ P_j ∈ empTypes V k,
                  (expectedTypewiseErrProbRpow W hk q P_X v P_j ρ) ^ ρ) ≤
                  ((empTypes V k).card : ℝ) * ((1 / E_i) * rhs) := by
                refine (sum_le_sum fun P_j _ ↦ hterm_le P_i P_j hPi_supp hv).trans_eq ?_
                rw [Finset.sum_const, nsmul_eq_mul]
              exact h1.trans ((mul_le_mul_of_nonneg_left hsum_j (by positivity)).trans_eq
                (by dsimp only [B]; ring))
          calc (∑ v ∈ typeClassFin hk P_i,
                  (PMF.iidPMF k P_V v).toReal * jsccCodewordErrProb W C v)
              ≤ (∑ v ∈ typeClassFin hk P_i, (PMF.iidPMF k P_V v).toReal) * ((1 / E_i) * B) := by
                rw [Finset.sum_mul]
                exact sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left (hv_le v hv)
                  ENNReal.toReal_nonneg
            _ ≤ E_i * ((1 / E_i) * B) :=
                mul_le_mul_of_nonneg_right (sum_iidPMF_typeClassFin_le P_V hk hPi_supp)
                  (by positivity)
            _ = B := by field_simp [hEi_pos.ne']
        · have hall0 := (sum_eq_zero_iff_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg).1
            (sum_iidPMF_typeClassFin_eq_zero_of_not_support_subset P_V hk hPi_supp)
          rw [sum_eq_zero fun v hv ↦ by rw [hall0 v hv, zero_mul]]; positivity
    exact (sum_le_sum houter).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul]; dsimp only [B]; ring)
  let Target : ℝ := (12 * ((empTypes V k).card : ℝ) ^ 2) ^ ρ₀ *
    ((empTypes V k).card : ℝ) ^ 2 * (n + 1 : ℝ) ^ (ρ * Fintype.card X) *
    Real.exp (-(n : ℝ) * (ex W Q ρ - ((k : ℝ) / (n : ℝ)) * sourceExpGallager ρ P_V))
  have hε_bound : ∀ ε > 0, jsccAvgErrProb P_V W C ≤ Target * Real.exp ε := fun ε hε ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
    have hlt : ex W Q ρ - ε / (n : ℝ) < sSup (Set.range fun a : X → ℝ ↦ exObj W Q a ρ) := by
      rw [← show ex W Q ρ = sSup (Set.range fun a : X → ℝ ↦ exObj W Q a ρ) by
        rw [ex_def, ite_eq_right (not_le.2 hρ_pos)]]
      exact sub_lt_self _ (div_pos hε hn_pos)
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ :=
      exists_lt_of_lt_csSup ⟨_, Set.mem_range.2 ⟨0, rfl⟩⟩ hlt
    have hexp_le : Real.exp (-(n : ℝ) * (exObj W Q a ρ -
          ((k : ℝ) / (n : ℝ)) * sourceExpGallager ρ P_V)) ≤
        Real.exp (-(n : ℝ) * (ex W Q ρ -
          ((k : ℝ) / (n : ℝ)) * sourceExpGallager ρ P_V)) * Real.exp ε := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
      have h1 : (n : ℝ) * (ex W Q ρ - exObj W Q a ρ) ≤ ε :=
        (mul_lt_mul_of_pos_left (by linarith) hn_pos).le.trans_eq (mul_div_cancel₀ ε hn_pos.ne')
      linarith
    refine (hobj_bound a).trans ?_
    dsimp only [Target]; rw [mul_assoc (_ * _ * _)]
    exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
  have hlim : Tendsto (fun ε : ℝ ↦ Target * Real.exp ε) (nhdsWithin 0 (Set.Ioi 0))
      (nhds Target) := by
    simpa using (tendsto_const_nhds.mul (Real.continuous_exp.continuousAt (x := 0))).mono_left
      nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall hε_bound)

private lemma lem_primal_nopart_witness
    {V X Y : Type*} [Fintype V] [Nonempty V] [Fintype X] [Nonempty X] [Fintype Y]
    (P_V : PMF V) (W : DiscreteChannel X Y) {t : ℝ} (_ht : 0 < t) (Q : PMF X)
    (k n : ℕ → ℕ) (hk : ∀ r, 0 < k r) (hn : ∀ r, 0 < n r)
    (hn_top : Filter.Tendsto n Filter.atTop Filter.atTop)
    (hrate : Filter.Tendsto (fun r ↦ (k r : ℝ) / (n r : ℝ)) Filter.atTop (nhds t)) :
    ∃ (Q_r : ℕ → PMF X) (C : ∀ r, JSCCCode V X Y (k r) (n r)),
      (∀ r, Q_r r ∈ empTypes X (n r)) ∧ (∀ r, (Q_r r).support ⊆ Q.support) ∧
      (∀ x, Filter.Tendsto (fun r ↦ (Q_r r x).toReal) Filter.atTop (nhds (Q x).toReal)) ∧
      (∀ r v, (C r).encoder v ∈ typeClassFin (hn r) (Q_r r)) ∧
      ∀ E' : ℝ, (E' : EReal) < ⨆ ρ : {ρ : ℝ // 1 ≤ ρ},
          ((ex W Q ρ.1 - t * sourceExpGallager ρ.1 P_V : ℝ) : EReal) →
        ∀ᶠ r in Filter.atTop,
          jsccAvgErrProb P_V W (C r) ≤ Real.exp (-(n r : ℝ) * E') := by
  obtain ⟨Q_r, hQ_mem, hQ_supp, _, hQ_tend⟩ := exists_empTypes_seq_approx Q hn hn_top
  let P_code : ∀ r, JSCCCode V X Y (k r) (n r) → Prop := fun r C' ↦
    ∀ v, C'.encoder v ∈ typeClassFin (hn r) (Q_r r)
  have hne : ∀ r, ∃ c₀, P_code r c₀ := fun r ↦
    let ⟨x₀, hx₀⟩ := (typeClassFin_nonempty_iff (hn r) (Q_r r)).2 (hQ_mem r)
    ⟨⟨fun _ ↦ x₀, fun _ _ ↦ P_V.support_nonempty.choose⟩, fun _ ↦ hx₀⟩
  obtain ⟨C, hC_code, hC_ach⟩ := exists_achievable_code_of_forall_lt P_V W P_code hne
    (⨆ ρ : {ρ : ℝ // 1 ≤ ρ}, ((ex W Q ρ.1 - t * sourceExpGallager ρ.1 P_V : ℝ) : EReal))
    fun E' hE' ↦ by
      rw [lt_iSup_iff] at hE'; obtain ⟨⟨ρ, hρ⟩, hρ_gt⟩ := hE'; rw [EReal.coe_lt_coe_iff] at hρ_gt
      have hρ_pos : 0 < ρ := by linarith
      have hlt_ex : E' + t * sourceExpGallager ρ P_V <
          sSup (Set.range fun a : X → ℝ ↦ exObj W Q a ρ) := by
        rw [← show ex W Q ρ = sSup (Set.range fun a : X → ℝ ↦ exObj W Q a ρ) by
          rw [ex_def, ite_eq_right (not_le.2 hρ_pos)]]
        linarith
      obtain ⟨_, ⟨a, rfl⟩, ha⟩ :=
        exists_lt_of_lt_csSup ⟨_, Set.mem_range.2 ⟨0, rfl⟩⟩ hlt_ex
      let η : ℝ := exObj W Q a ρ - t * sourceExpGallager ρ P_V - E'
      have hη : 0 < η := by dsimp only [η]; linarith
      choose C' hC'_supp hC'_bound using fun r ↦
        lem_primal_nopart_opt_nonasymp P_V W (hk r) (hn r) (hQ_mem r) hρ
      refine ⟨C', hC'_supp, ?_⟩
      have hobj_ev : ∀ᶠ r in atTop, exObj W Q a ρ - η / 4 ≤ exObj W (Q_r r) a ρ :=
        ((tendsto_exObj_of_support_subset W a hQ_supp hQ_tend).eventually
          (lt_mem_nhds (by linarith : exObj W Q a ρ - η / 4 < exObj W Q a ρ))).mono fun _ h ↦ h.le
      have hrate_ev : ∀ᶠ r in atTop,
          ((k r : ℝ) / (n r : ℝ)) * sourceExpGallager ρ P_V ≤
            t * sourceExpGallager ρ P_V + η / 4 :=
        ((hrate.mul_const _).eventually (gt_mem_nhds (by linarith :
          t * sourceExpGallager ρ P_V < t * sourceExpGallager ρ P_V + η / 4))).mono fun _ h ↦ h.le
      have hpoly_ev : ∀ᶠ r in atTop, Real.log ((12 * ((empTypes V (k r)).card : ℝ) ^ 2) ^ ρ *
          ((empTypes V (k r)).card : ℝ) ^ 2 *
          ((n r : ℝ) + 1) ^ (ρ * (Fintype.card X : ℝ))) / (n r : ℝ) ≤ η / 2 := by
        let C_pref : ℝ := ρ * Real.log 12
        have hlim : Tendsto (fun r ↦ C_pref * ((n r : ℝ))⁻¹ +
            (2 * ρ + 2) * (Real.log ((empTypes V (k r)).card : ℝ) / (n r : ℝ)) +
            Real.log (((n r : ℝ) + 1) ^ (ρ * (Fintype.card X : ℝ))) / (n r : ℝ))
            atTop (nhds 0) := by
          have hn_real := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hn_top
          simpa using (((tendsto_inv_atTop_zero.comp hn_real).const_mul C_pref).add
            ((tendsto_log_card_empTypes_div V hn hn_top hrate).const_mul (2 * ρ + 2))).add
            (tendsto_log_pow_add_one_div hn_top (ρ * (Fintype.card X : ℝ)))
        filter_upwards [hlim.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < η / 2))] with r hr
        have hcard_pos : (0 : ℝ) < ((empTypes V (k r)).card : ℝ) :=
          Nat.cast_pos.2 (empTypes_nonempty (hk r)).card_pos
        have h12_pos : (0 : ℝ) < 12 * ((empTypes V (k r)).card : ℝ) ^ 2 := by positivity
        have hpow1_pos : (0 : ℝ) < (12 * ((empTypes V (k r)).card : ℝ) ^ 2) ^ ρ := by positivity
        have hpow2_pos : (0 : ℝ) < ((n r : ℝ) + 1) ^ (ρ * (Fintype.card X : ℝ)) := by positivity
        have hn_pos : (0 : ℝ) < (n r : ℝ) := Nat.cast_pos.2 (hn r)
        rw [Real.log_mul (mul_pos hpow1_pos (pow_pos hcard_pos 2)).ne' hpow2_pos.ne',
          Real.log_mul hpow1_pos.ne' (pow_pos hcard_pos 2).ne',
          Real.log_rpow h12_pos, Real.log_mul (by norm_num) (pow_pos hcard_pos 2).ne', Real.log_pow]
        calc _ = C_pref * ((n r : ℝ))⁻¹ +
              (2 * ρ + 2) * (Real.log ((empTypes V (k r)).card : ℝ) / (n r : ℝ)) +
              Real.log (((n r : ℝ) + 1) ^ (ρ * (Fintype.card X : ℝ))) / (n r : ℝ) := by
              dsimp only [C_pref]; field_simp; ring
          _ ≤ η / 2 := hr.le
      filter_upwards [hobj_ev, hrate_ev, hpoly_ev] with r hobj hrat hpoly
      have hcard_pos : (0 : ℝ) < ((empTypes V (k r)).card : ℝ) :=
        Nat.cast_pos.2 (empTypes_nonempty (hk r)).card_pos
      have hpos_pref : 0 < (12 * ((empTypes V (k r)).card : ℝ) ^ 2) ^ ρ *
          ((empTypes V (k r)).card : ℝ) ^ 2 *
          ((n r : ℝ) + 1) ^ (ρ * (Fintype.card X : ℝ)) := by positivity
      have hn_pos : (0 : ℝ) < (n r : ℝ) := Nat.cast_pos.2 (hn r)
      have hpref_exp : (12 * ((empTypes V (k r)).card : ℝ) ^ 2) ^ ρ *
            ((empTypes V (k r)).card : ℝ) ^ 2 *
            ((n r : ℝ) + 1) ^ (ρ * (Fintype.card X : ℝ)) ≤ Real.exp ((n r : ℝ) * (η / 2)) := by
        rw [← Real.exp_log hpos_pref]; exact Real.exp_le_exp.2 ((div_le_iff₀' hn_pos).1 hpoly)
      have hex_lb : E' + η / 2 ≤ ex W (Q_r r) ρ -
          ((k r : ℝ) / (n r : ℝ)) * sourceExpGallager ρ P_V := by
        have := exObj_le_ex W (Q_r r) a hρ_pos; dsimp only [η] at hobj hrat ⊢; linarith
      calc jsccAvgErrProb P_V W (C' r)
          ≤ _ := by simpa using hC'_bound r ρ hρ le_rfl
        _ ≤ Real.exp ((n r : ℝ) * (η / 2)) * Real.exp (-(n r : ℝ) * (E' + η / 2)) :=
            mul_le_mul hpref_exp (Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left hex_lb
              (neg_nonpos.2 hn_pos.le))) (Real.exp_pos _).le (by positivity)
        _ = Real.exp (-(n r : ℝ) * E') := by rw [← Real.exp_add]; congr 1; ring
  exact ⟨Q_r, C, hQ_mem, hQ_supp, hQ_tend, hC_code, hC_ach⟩

/-- **Lemma `lem-primal-nopart-opt`**: for any `Q : PMF X` and `0 < t`, single-composition
coding achieves `⨆ ρ ≥ 1, (ex W Q ρ - t * sourceExpGallager ρ P_V)`, witnessed along every
blocklength sequence `(k r, n r)` by quantized `Q_r r ∈ empTypes X (n r)` converging to `Q`. -/
theorem lem_primal_nopart_opt
    {V X Y : Type*} [Fintype V] [Nonempty V] [Fintype X] [Nonempty X] [Fintype Y]
    (P_V : PMF V) (W : DiscreteChannel X Y) {t : ℝ} (ht : 0 < t) (Q : PMF X) :
    IsAchievableJSCCExponent P_V W t
      (⨆ ρ : {ρ : ℝ // 1 ≤ ρ}, ((ex W Q ρ.1 - t * sourceExpGallager ρ.1 P_V : ℝ) : EReal)) ∧
    ∀ (k n : ℕ → ℕ) (_hk : ∀ r, 0 < k r) (hn : ∀ r, 0 < n r),
      Filter.Tendsto n Filter.atTop Filter.atTop →
      Filter.Tendsto (fun r ↦ (k r : ℝ) / (n r : ℝ)) Filter.atTop (nhds t) →
      ∃ (Q_r : ℕ → PMF X) (C : ∀ r, JSCCCode V X Y (k r) (n r)),
        (∀ r, Q_r r ∈ empTypes X (n r)) ∧ (∀ r, (Q_r r).support ⊆ Q.support) ∧
        (∀ x, Filter.Tendsto (fun r ↦ (Q_r r x).toReal) Filter.atTop (nhds (Q x).toReal)) ∧
        (∀ r v, (C r).encoder v ∈ typeClassFin (hn r) (Q_r r)) ∧
        ∀ E' : ℝ, (E' : EReal) < ⨆ ρ : {ρ : ℝ // 1 ≤ ρ},
            ((ex W Q ρ.1 - t * sourceExpGallager ρ.1 P_V : ℝ) : EReal) →
          ∀ᶠ r in Filter.atTop,
            jsccAvgErrProb P_V W (C r) ≤ Real.exp (-(n r : ℝ) * E') :=
  ⟨(isAchievableJSCCExponent_def P_V W t _).mpr fun k n hk hn hn_top hrate ↦
    let ⟨_, C, _, _, _, _, h⟩ := lem_primal_nopart_witness P_V W ht Q k n hk hn hn_top hrate
    ⟨C, h⟩,
   lem_primal_nopart_witness P_V W ht Q⟩

/-- Exchange of suprema in `gallagerNoPartDualExp`:
`gallagerNoPartDualExp P_V W t = ⨆ Q, ⨆ ρ ≥ 1, (ex W Q ρ - t * sourceExpGallager ρ P_V)`. -/
theorem gallagerNoPartDualExp_eq_iSup_Q
    {V X Y : Type*} [Fintype V] [Fintype X] [Nonempty X] [Fintype Y]
    (P_V : PMF V) (W : DiscreteChannel X Y) (t : ℝ) :
    gallagerNoPartDualExp P_V W t =
      ⨆ Q : PMF X, ⨆ ρ : {ρ : ℝ // 1 ≤ ρ},
        ((ex W Q ρ.1 - t * sourceExpGallager ρ.1 P_V : ℝ) : EReal) := by
  rw [gallagerNoPartDualExp_def, iSup_comm]
  refine iSup_congr fun ρ ↦ ?_
  set S : EReal := ⨆ Q : PMF X, ((ex W Q ρ.1 - t * sourceExpGallager ρ.1 P_V : ℝ) : EReal)
  have hS_ub : S ≤ ((exGlobal W ρ.1 - t * sourceExpGallager ρ.1 P_V : ℝ) : EReal) :=
    iSup_le fun Q ↦ EReal.coe_le_coe_iff.2 (by linarith [ex_le_exGlobal W Q ρ.1])
  have hS_lb : ((ex W (PMF.uniformFintype X) ρ.1 - t * sourceExpGallager ρ.1 P_V : ℝ) : EReal) ≤
      S := le_iSup (fun Q : PMF X ↦ ((ex W Q ρ.1 - t * sourceExpGallager ρ.1 P_V : ℝ) : EReal))
    (PMF.uniformFintype X)
  obtain ⟨s, hs⟩ : ∃ s : ℝ, S = (s : EReal) := ⟨S.toReal, (EReal.coe_toReal
    (hS_ub.trans_lt (EReal.coe_lt_top _)).ne (lt_of_lt_of_le (EReal.bot_lt_coe _) hS_lb).ne').symm⟩
  refine le_antisymm ?_ hS_ub; rw [hs, EReal.coe_le_coe_iff]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hlt : exGlobal W ρ.1 - ε < sSup (Set.range fun Q : PMF X ↦ ex W Q ρ.1) := by
    rw [← exGlobal_def]; linarith
  obtain ⟨_, ⟨Q, rfl⟩, hQ⟩ :=
    exists_lt_of_lt_csSup ⟨_, Set.mem_range.2 ⟨PMF.uniformFintype X, rfl⟩⟩ hlt
  have hQs := EReal.coe_le_coe_iff.1 ((le_iSup (fun Q' : PMF X ↦
    ((ex W Q' ρ.1 - t * sourceExpGallager ρ.1 P_V : ℝ) : EReal)) Q).trans_eq hs)
  linarith

/-- **Corollary `cor-primal-nopart-opt` (`eq-no-part-best-dual`)**: single-composition coding
achieves Gallager's single-class dual exponent `gallagerNoPartDualExp P_V W t`, witnessed by
constant-composition codes; moreover, any `QStar : PMF X` maximizing
`⨆ ρ ≥ 1, (ex W Q ρ - t * sourceExpGallager ρ P_V)` attains `gallagerNoPartDualExp P_V W t`. -/
theorem cor_primal_nopart_opt
    {V X Y : Type*} [Fintype V] [Fintype X] [Nonempty X] [Fintype Y]
    (P_V : PMF V) (W : DiscreteChannel X Y) {t : ℝ} (ht : 0 < t) :
    IsAchievableJSCCExponent P_V W t (gallagerNoPartDualExp P_V W t) ∧
    (∀ (k n : ℕ → ℕ) (_hk : ∀ r, 0 < k r) (hn : ∀ r, 0 < n r),
      Filter.Tendsto n Filter.atTop Filter.atTop →
      Filter.Tendsto (fun r ↦ (k r : ℝ) / (n r : ℝ)) Filter.atTop (nhds t) →
      ∃ C : ∀ r, JSCCCode V X Y (k r) (n r),
        (∀ r, ∃ Q_r ∈ empTypes X (n r), ∀ v, (C r).encoder v ∈ typeClassFin (hn r) Q_r) ∧
        ∀ E' : ℝ, (E' : EReal) < gallagerNoPartDualExp P_V W t →
          ∀ᶠ r in Filter.atTop,
            jsccAvgErrProb P_V W (C r) ≤ Real.exp (-(n r : ℝ) * E')) ∧
    (∀ QStar : PMF X,
      (∀ Q : PMF X,
        (⨆ ρ : {ρ : ℝ // 1 ≤ ρ}, ((ex W Q ρ.1 - t * sourceExpGallager ρ.1 P_V : ℝ) : EReal)) ≤
        (⨆ ρ : {ρ : ℝ // 1 ≤ ρ}, ((ex W QStar ρ.1 - t * sourceExpGallager ρ.1 P_V : ℝ) : EReal))) →
      (⨆ ρ : {ρ : ℝ // 1 ≤ ρ}, ((ex W QStar ρ.1 - t * sourceExpGallager ρ.1 P_V : ℝ) : EReal)) =
        gallagerNoPartDualExp P_V W t ∧
      ∀ (k n : ℕ → ℕ) (_hk : ∀ r, 0 < k r) (hn : ∀ r, 0 < n r),
        Filter.Tendsto n Filter.atTop Filter.atTop →
        Filter.Tendsto (fun r ↦ (k r : ℝ) / (n r : ℝ)) Filter.atTop (nhds t) →
        ∃ (Q_r : ℕ → PMF X) (C : ∀ r, JSCCCode V X Y (k r) (n r)),
          (∀ r, Q_r r ∈ empTypes X (n r)) ∧ (∀ r, (Q_r r).support ⊆ QStar.support) ∧
          (∀ x, Filter.Tendsto (fun r ↦ (Q_r r x).toReal) Filter.atTop (nhds (QStar x).toReal)) ∧
          (∀ r v, (C r).encoder v ∈ typeClassFin (hn r) (Q_r r)) ∧
          ∀ E' : ℝ, (E' : EReal) < gallagerNoPartDualExp P_V W t →
            ∀ᶠ r in Filter.atTop,
              jsccAvgErrProb P_V W (C r) ≤ Real.exp (-(n r : ℝ) * E')) := by
  have hV : Nonempty V := ⟨P_V.support_nonempty.choose⟩
  have hwit : ∀ (k n : ℕ → ℕ) (hk : ∀ r, 0 < k r) (hn : ∀ r, 0 < n r),
      Filter.Tendsto n Filter.atTop Filter.atTop →
      Filter.Tendsto (fun r ↦ (k r : ℝ) / (n r : ℝ)) Filter.atTop (nhds t) →
      ∃ C : ∀ r, JSCCCode V X Y (k r) (n r),
        (∀ r, ∃ Q_r ∈ empTypes X (n r), ∀ v, (C r).encoder v ∈ typeClassFin (hn r) Q_r) ∧
        ∀ E' : ℝ, (E' : EReal) < gallagerNoPartDualExp P_V W t →
          ∀ᶠ r in Filter.atTop,
            jsccAvgErrProb P_V W (C r) ≤ Real.exp (-(n r : ℝ) * E') := by
    intro k n hk hn hn_top hrate
    let P_code : ∀ r, JSCCCode V X Y (k r) (n r) → Prop := fun r C' ↦
      ∃ Q_r ∈ empTypes X (n r), ∀ v, C'.encoder v ∈ typeClassFin (hn r) Q_r
    have hne : ∀ r, ∃ c₀, P_code r c₀ := fun r ↦ by
      obtain ⟨Q₀, hQ₀⟩ := empTypes_nonempty (α := X) (hn r)
      obtain ⟨x₀, hx₀⟩ := (typeClassFin_nonempty_iff (hn r) Q₀).2 hQ₀
      exact ⟨⟨fun _ ↦ x₀, fun _ _ ↦ P_V.support_nonempty.choose⟩, Q₀, hQ₀, fun _ ↦ hx₀⟩
    exact exists_achievable_code_of_forall_lt P_V W P_code hne (gallagerNoPartDualExp P_V W t)
      fun E' hE' ↦ by
        rw [gallagerNoPartDualExp_eq_iSup_Q P_V W t, lt_iSup_iff] at hE'
        obtain ⟨Q, hQ⟩ := hE'
        obtain ⟨Q_r, C', hQ_mem, _, _, hC'_supp, hC'_bound⟩ :=
          (@lem_primal_nopart_opt V X Y _ hV _ _ _ P_V W t ht Q).2 k n hk hn hn_top hrate
        exact ⟨C', fun r ↦ ⟨Q_r r, hQ_mem r, hC'_supp r⟩, hC'_bound E' hQ⟩
  refine ⟨(isAchievableJSCCExponent_def P_V W t _).mpr fun k n hk hn hn_top hrate ↦
    let ⟨C, _, h⟩ := hwit k n hk hn hn_top hrate; ⟨C, h⟩, hwit, ?_⟩
  intro QStar hmax
  have hEq : (⨆ ρ : {ρ : ℝ // 1 ≤ ρ}, ((ex W QStar ρ.1 - t * sourceExpGallager ρ.1 P_V : ℝ) :
        EReal)) = gallagerNoPartDualExp P_V W t := by
    rw [gallagerNoPartDualExp_eq_iSup_Q P_V W t]
    exact le_antisymm (le_iSup (fun Q : PMF X ↦ ⨆ ρ : {ρ : ℝ // 1 ≤ ρ},
      ((ex W Q ρ.1 - t * sourceExpGallager ρ.1 P_V : ℝ) : EReal)) QStar) (iSup_le hmax)
  refine ⟨hEq, fun k n hk hn hn_top hrate ↦ ?_⟩
  obtain ⟨Q_r, C, h1, h2, h3, h4, h5⟩ :=
    (@lem_primal_nopart_opt V X Y _ hV _ _ _ P_V W t ht QStar).2 k n hk hn hn_top hrate
  exact ⟨Q_r, C, h1, h2, h3, h4, fun E' hE' ↦ h5 E' (hE'.trans_eq hEq.symm)⟩

/-- Gallager's single-class dual exponent is bounded above by Csiszár's first JSCC expurgated
exponent: `gallagerNoPartDualExp P_V W t ≤ csiszarFirstExp P_V W t` for `0 < t`. -/
theorem gallagerNoPartDualExp_le_csiszarFirstExp
    {V X Y : Type*} [Fintype V] [Fintype X] [Nonempty X] [Fintype Y]
    (P_V : PMF V) (W : DiscreteChannel X Y) {t : ℝ} (ht : 0 < t) :
    gallagerNoPartDualExp P_V W t ≤ csiszarFirstExp P_V W t := by
  rw [gallagerNoPartDualExp_eq_iSup_Q P_V W t, csiszarFirstExp_def]
  refine iSup_mono fun Q ↦ iSup_le fun ⟨ρ, hρ⟩ ↦ le_iInf fun R ↦ ?_
  have h1 : ((ex W Q ρ - ρ * R : ℝ) : EReal) ≤ exEx W Q R := coe_ex_sub_le_exEx W Q R hρ
  have h2 : ((ρ * R - t * sourceExpGallager ρ P_V : ℝ) : EReal) ≤
      (t : EReal) * sourceExponent (R / t) P_V := by
    have hsrc : ((ρ * (R / t) - sourceExpGallager ρ P_V : ℝ) : EReal) ≤
        sourceExponent (R / t) P_V := by
      rw [sourceExponent_eq_dual (R / t) P_V]
      exact le_iSup (fun u : {u : ℝ // 0 ≤ u} ↦
        ((u.1 * (R / t) - sourceExpGallager u.1 P_V : ℝ) : EReal)) ⟨ρ, by linarith⟩
    refine (mul_le_mul_of_nonneg_left hsrc (EReal.coe_nonneg.2 ht.le)).trans_eq' ?_
    rw [← EReal.coe_mul]; congr 1; field_simp
  refine (add_le_add h2 h1).trans_eq' ?_
  rw [← EReal.coe_add]; congr 1; ring

end SingleClass

/-! ### Concrete Non-Vacuity Witness on Biased Bernoulli Source and BSC -/

section NonVacuity

private lemma bsc_exObj_le_log10
    {W : DiscreteChannel Bool Bool}
    (hZ_lb : ∀ x x' : Bool, (1 / 10 : ℝ) ≤ InformationTheory.bhattacharyyaCoeff W x x')
    (Q : PMF Bool) (a : Bool → ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    exObj W Q a ρ ≤ Real.log 10 := by
  rw [exObj_def]
  let T : ℝ := ∑ x' : Bool, (Q x').toReal * Real.exp (a x' / ρ)
  have hT_pos : 0 < T := by
    obtain ⟨x₀, hx₀⟩ := Q.support_nonempty
    exact lt_of_lt_of_le (mul_pos (ENNReal.toReal_pos ((Q.mem_support_iff x₀).1 hx₀)
        (Q.apply_ne_top x₀)) (Real.exp_pos _))
      (single_le_sum (fun x' _ ↦ mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)
        (mem_univ x₀))
  have hjensen : ∑ x : Bool, (Q x).toReal * (a x / ρ) ≤ Real.log T := by
    have hc := convexOn_exp.map_sum_le (t := (univ : Finset Bool)) (w := fun x ↦ (Q x).toReal)
      (p := fun x ↦ a x / ρ) (fun _ _ ↦ ENNReal.toReal_nonneg) Q.sum_toReal_eq_one
      (fun _ _ ↦ mem_univ _)
    simp only [smul_eq_mul] at hc
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hc
  have hlog_pt : ∀ x : Bool, -Real.log 10 / ρ - a x / ρ + Real.log T ≤
      Real.log (∑ x' : Bool, (Q x').toReal *
        (InformationTheory.bhattacharyyaCoeff W x x') ^ (1 / ρ) *
          Real.exp ((a x' - a x) / ρ)) := fun x ↦ by
    have hpow : ∀ x' : Bool,
        Real.exp (-Real.log 10 / ρ) ≤ (InformationTheory.bhattacharyyaCoeff W x x') ^ (1 / ρ) :=
      fun x' ↦ by
        have hexp : Real.exp (-Real.log 10 / ρ) = (1 / 10 : ℝ) ^ (1 / ρ) := by
          rw [Real.rpow_def_of_pos (by norm_num), one_div, Real.log_inv]
          congr 1; ring
        exact hexp ▸ Real.rpow_le_rpow (by norm_num) (hZ_lb x x') (by positivity)
    have hpt : Real.exp (-Real.log 10 / ρ) * Real.exp (-a x / ρ) * T ≤
        ∑ x' : Bool, (Q x').toReal * (InformationTheory.bhattacharyyaCoeff W x x') ^ (1 / ρ) *
          Real.exp ((a x' - a x) / ρ) := by
      dsimp only [T]; rw [Finset.mul_sum]; refine sum_le_sum fun x' _ ↦ ?_
      rw [show Real.exp (-Real.log 10 / ρ) * Real.exp (-a x / ρ) *
          ((Q x').toReal * Real.exp (a x' / ρ)) =
          (Q x').toReal * Real.exp (-Real.log 10 / ρ) * Real.exp ((a x' - a x) / ρ) by
        rw [show (a x' - a x) / ρ = a x' / ρ + (-a x / ρ) by ring, Real.exp_add]; ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hpow x') ENNReal.toReal_nonneg) (Real.exp_pos _).le
    have hle := Real.log_le_log (mul_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) hT_pos) hpt
    rw [Real.log_mul (mul_pos (Real.exp_pos _) (Real.exp_pos _)).ne' hT_pos.ne',
      Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne',
      Real.log_exp, Real.log_exp] at hle
    linarith [hle, show (-Real.log 10 / ρ + -a x / ρ) = -Real.log 10 / ρ - a x / ρ by ring]
  have hsum_le : -Real.log 10 / ρ - ∑ x : Bool, (Q x).toReal * (a x / ρ) + Real.log T ≤
      ∑ x : Bool, (Q x).toReal * Real.log (∑ x' : Bool, (Q x').toReal *
        (InformationTheory.bhattacharyyaCoeff W x x') ^ (1 / ρ) *
          Real.exp ((a x' - a x) / ρ)) := by
    have hconst : -Real.log 10 / ρ - ∑ x : Bool, (Q x).toReal * (a x / ρ) + Real.log T =
        ∑ x : Bool, (Q x).toReal * (-Real.log 10 / ρ - a x / ρ + Real.log T) := by
      simp_rw [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ← Finset.sum_mul,
        Q.sum_toReal_eq_one, one_mul]
    rw [hconst]
    exact sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hlog_pt x) ENNReal.toReal_nonneg
  have hmul := mul_le_mul_of_nonpos_left hsum_le (neg_nonpos.2 hρ.le)
  have hJ := mul_nonpos_of_nonneg_of_nonpos hρ.le (sub_nonpos.2 hjensen)
  calc -ρ * ∑ x : Bool, (Q x).toReal * Real.log (∑ x' : Bool, (Q x').toReal *
          (InformationTheory.bhattacharyyaCoeff W x x') ^ (1 / ρ) *
            Real.exp ((a x' - a x) / ρ))
      ≤ -ρ * (-Real.log 10 / ρ - ∑ x : Bool, (Q x).toReal * (a x / ρ) + Real.log T) := hmul
    _ = Real.log 10 + ρ * (∑ x : Bool, (Q x).toReal * (a x / ρ) - Real.log T) := by
        field_simp; ring
    _ ≤ Real.log 10 := by linarith

/-- Concrete non-vacuity check: for a biased binary Bernoulli source `P_V` (`1/16` vs `15/16`),
the binary symmetric channel `W = BSC(1/100)`, and transmission rate `t = 1`, all Bhattacharyya
coefficients are strictly positive and both `csiszarSecondExp P_V W 1` and
`gallagerNoPartDualExp P_V W 1` lie strictly inside `(0, ⊤)`. -/
theorem bsc_jscc_nonvacuity :
    let P_V : PMF Bool :=
      PMF.ofFintype (fun b : Bool ↦ ENNReal.ofReal (if b then 1 / 16 else 15 / 16))
        (by rw [Fintype.sum_bool, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num)
    let W : DiscreteChannel Bool Bool :=
      InformationTheory.binarySymmetricChannel (1 / 100) (by norm_num) (by norm_num)
    (∀ x x' : Bool, InformationTheory.bhattacharyyaCoeff W x x' ≠ 0) ∧
    (0 < csiszarSecondExp P_V W 1 ∧ csiszarSecondExp P_V W 1 < ⊤) ∧
    (0 < gallagerNoPartDualExp P_V W 1 ∧ gallagerNoPartDualExp P_V W 1 < ⊤) := by
  intro P_V W
  have hsq100 : Real.sqrt 10000 = 100 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]; norm_num
  have hZ_lb : ∀ x x' : Bool, (1 / 10 : ℝ) ≤ InformationTheory.bhattacharyyaCoeff W x x' := by
    intro x x'
    rcases eq_or_ne x x' with rfl | hne
    · rw [InformationTheory.bhattacharyyaCoeff_self]; norm_num
    · have h5 : (5 : ℝ) < Real.sqrt 99 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
      have hdiv : Real.sqrt (99 / 10000) = Real.sqrt 99 / 100 := by
        rw [Real.sqrt_div (by norm_num), hsq100]
      cases x <;> cases x' <;> simp only [ne_eq, Bool.false_eq_true, not_false_eq_true,
        not_true_eq_false] at hne ⊢ <;>
        simp only [InformationTheory.bhattacharyyaCoeff_def, Fintype.sum_bool, W,
          InformationTheory.toReal_binarySymmetricChannel_apply] <;> norm_num <;>
        rw [hsq100] <;> linarith
  have hZ : ∀ x x' : Bool, InformationTheory.bhattacharyyaCoeff W x x' ≠ 0 := fun x x' ↦
    (lt_of_lt_of_le (by norm_num) (hZ_lb x x')).ne'
  have hZ_lt : InformationTheory.bhattacharyyaCoeff W true false < 1 / 5 := by
    rw [InformationTheory.bhattacharyyaCoeff_def, Fintype.sum_bool]
    simp only [W, InformationTheory.toReal_binarySymmetricChannel_apply]; norm_num
    have hsq : Real.sqrt 99 / Real.sqrt 10000 < 1 / 10 := by
      rw [hsq100, div_lt_iff₀ (by norm_num)]
      linarith [(Real.sqrt_lt' (by norm_num)).2 (by norm_num : (99 : ℝ) < 10 ^ 2)]
    linarith
  have hZ_symm : InformationTheory.bhattacharyyaCoeff W false true < 1 / 5 := by
    rwa [InformationTheory.bhattacharyyaCoeff_comm]
  have hex_ub : ∀ (Q : PMF Bool) (ρ : ℝ), ex W Q ρ ≤ Real.log 10 := fun Q ρ ↦ by
    by_cases hρ : ρ ≤ 0
    · rw [ex_def, ite_eq_left hρ]; exact Real.log_nonneg (by norm_num)
    · push Not at hρ; rw [ex_def, ite_eq_right (not_le.2 hρ)]
      exact csSup_le ⟨exObj W Q 0 ρ, ⟨0, rfl⟩⟩ fun _ ⟨a, ha⟩ ↦
        ha ▸ bsc_exObj_le_log10 hZ_lb Q a hρ
  have hexGlobal_ub : ∀ ρ : ℝ, exGlobal W ρ ≤ Real.log 10 := fun ρ ↦
    exGlobal_def W ρ ▸ csSup_le ⟨_, PMF.uniformFintype Bool, rfl⟩ fun _ ⟨Q, hQ⟩ ↦
      hQ ▸ hex_ub Q ρ
  have hexPrimeGlobal_ub : ∀ ρ : ℝ, exPrimeGlobal W ρ ≤ Real.log 10 := fun ρ ↦
    exPrimeGlobal_def W ρ ▸ csSup_le ⟨_, PMF.uniformFintype Bool, rfl⟩ fun _ ⟨Q, hQ⟩ ↦
      hQ ▸ (exPrime_le_ex W Q ρ).trans (hex_ub Q ρ)
  let Q₀ : PMF Bool := PMF.uniformFintype Bool
  have hex_lb : Real.log (5 / 3) ≤ exPrime W Q₀ 1 := by
    rw [← EReal.coe_le_coe_iff, coe_exPrime_eq_iInf W Q₀ zero_lt_one]
    refine le_iInf fun Q' ↦ ?_
    have hpos : ∀ x ∈ Q₀.support, 0 < ∑ x' : Bool, (Q' x').toReal *
        (InformationTheory.bhattacharyyaCoeff W x x') ^ (1 / (1 : ℝ)) := fun x _ ↦ by
      have h1 : (1 / 10 : ℝ) ≤ ∑ x' : Bool, (Q' x').toReal *
          InformationTheory.bhattacharyyaCoeff W x x' := by
        rw [show (1 / 10 : ℝ) = ∑ x' : Bool, (Q' x').toReal * (1 / 10 : ℝ) by
          rw [← Finset.sum_mul, Q'.sum_toReal_eq_one, one_mul]]
        exact Finset.sum_le_sum fun x' _ ↦ mul_le_mul_of_nonneg_left (hZ_lb x x')
          ENNReal.toReal_nonneg
      simp only [div_one, Real.rpow_one]; linarith
    rw [exPrimeAux_of_pos W Q₀ Q' 1 hpos, EReal.coe_le_coe_iff]
    let q : ℝ := (Q' true).toReal
    have hq_nn : 0 ≤ q := ENNReal.toReal_nonneg
    have hqf_eq : (Q' false).toReal = 1 - q := by
      have h := Q'.sum_toReal_eq_one; rw [Fintype.sum_bool] at h; linarith
    have h1mq : 0 ≤ 1 - q := by rw [← hqf_eq]; exact ENNReal.toReal_nonneg
    let u : ℝ := ∑ x' : Bool, (Q' x').toReal * InformationTheory.bhattacharyyaCoeff W true x'
    let v : ℝ := ∑ x' : Bool, (Q' x').toReal * InformationTheory.bhattacharyyaCoeff W false x'
    have hu_pos : 0 < u := by
      have hzb := lt_of_le_of_ne (InformationTheory.bhattacharyyaCoeff_nonneg W true false)
        (Ne.symm (hZ true false))
      have h1 : 0 < q * 1 + (1 - q) * InformationTheory.bhattacharyyaCoeff W true false := by
        rcases hq_nn.eq_or_lt with hq0 | hq_pos <;> nlinarith [h1mq]
      simpa [u, Fintype.sum_bool, q, hqf_eq] using h1
    have hv_pos : 0 < v := by
      have hzb := lt_of_le_of_ne (InformationTheory.bhattacharyyaCoeff_nonneg W false true)
        (Ne.symm (hZ false true))
      have h1 : 0 < q * InformationTheory.bhattacharyyaCoeff W false true + (1 - q) * 1 := by
        rcases hq_nn.eq_or_lt with hq0 | hq_pos <;> nlinarith [h1mq]
      simpa [v, Fintype.sum_bool, q, hqf_eq] using h1
    have hu_ub : u ≤ q + (1 - q) * (1 / 5) := by
      dsimp only [u]; rw [Fintype.sum_bool, InformationTheory.bhattacharyyaCoeff_self, hqf_eq]
      change q * 1 + (1 - q) * InformationTheory.bhattacharyyaCoeff W true false ≤ _
      nlinarith [hZ_lt, h1mq]
    have hv_ub : v ≤ q * (1 / 5) + (1 - q) := by
      dsimp only [v]; rw [Fintype.sum_bool, InformationTheory.bhattacharyyaCoeff_self, hqf_eq]
      change q * InformationTheory.bhattacharyyaCoeff W false true + (1 - q) * 1 ≤ _
      nlinarith [hZ_symm, h1mq]
    have huv_prod : u * v ≤ (3 / 5) ^ 2 := by
      have h1 : 4 * ((q + (1 - q) * (1 / 5)) * (q * (1 / 5) + (1 - q))) ≤
          ((q + (1 - q) * (1 / 5)) + (q * (1 / 5) + (1 - q))) ^ 2 := by
        nlinarith [sq_nonneg ((q + (1 - q) * (1 / 5)) - (q * (1 / 5) + (1 - q)))]
      have h2 : (q + (1 - q) * (1 / 5)) + (q * (1 / 5) + (1 - q)) = 6 / 5 := by ring
      rw [h2] at h1
      exact (mul_le_mul hu_ub hv_ub hv_pos.le (by nlinarith)).trans (by linarith)
    have hlog_uv : Real.log u + Real.log v ≤ 2 * Real.log (3 / 5) := by
      rw [← Real.log_mul hu_pos.ne' hv_pos.ne']
      exact (Real.log_le_log (mul_pos hu_pos hv_pos) huv_prod).trans_eq
        (by rw [Real.log_pow]; norm_num)
    have hsum_eq : -1 * ∑ x : Bool, (Q₀ x).toReal * Real.log (∑ x' : Bool, (Q' x').toReal *
          (InformationTheory.bhattacharyyaCoeff W x x') ^ (1 / (1 : ℝ))) =
        -(1 / 2 : ℝ) * (Real.log u + Real.log v) := by
      rw [Fintype.sum_bool]
      have hQ0 : ∀ b : Bool, (Q₀ b).toReal = 1 / 2 := fun b ↦ by
        simp [Q₀, PMF.uniformFintype_apply, ENNReal.toReal_inv]
      simp only [div_one, Real.rpow_one, hQ0 true, hQ0 false]; dsimp only [u, v]; ring
    rw [hsum_eq, show Real.log (5 / 3 : ℝ) = -Real.log (3 / 5) by rw [← Real.log_inv]; norm_num]
    linarith
  have hEs_lt : sourceExpGallager 1 P_V < Real.log (5 / 3) := by
    rw [sourceExpGallager_def, Fintype.sum_bool]
    have hPt : (P_V true).toReal = 1 / 16 := by simp [P_V]
    have hPf : (P_V false).toReal = 15 / 16 := by simp [P_V]; norm_num
    rw [hPt, hPf]
    have hsum_lt : (1 / 16 : ℝ) ^ (1 / (1 + (1 : ℝ))) + (15 / 16 : ℝ) ^ (1 / (1 + (1 : ℝ))) <
        5 / 4 := by
      norm_num [← Real.sqrt_eq_rpow]
      have hsq16 : Real.sqrt 16 = 4 := by
        rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]; norm_num
      rw [hsq16]; linarith [(Real.sqrt_lt' (by norm_num)).2 (by norm_num : (15 : ℝ) < 4 ^ 2)]
    have hsum_pos : 0 < (1 / 16 : ℝ) ^ (1 / (1 + (1 : ℝ))) +
        (15 / 16 : ℝ) ^ (1 / (1 + (1 : ℝ))) := by positivity
    calc (1 + (1 : ℝ)) * Real.log ((1 / 16 : ℝ) ^ (1 / (1 + (1 : ℝ))) +
          (15 / 16 : ℝ) ^ (1 / (1 + (1 : ℝ))))
        < 2 * Real.log (5 / 4) := by linarith [Real.log_lt_log hsum_pos hsum_lt]
      _ = Real.log (25 / 16) := by
          rw [show (2 : ℝ) * Real.log (5 / 4) = Real.log ((5 / 4 : ℝ) ^ 2) by
            rw [Real.log_pow]; norm_num]; norm_num
      _ < Real.log (5 / 3) := Real.log_lt_log (by norm_num) (by norm_num)
  have hdiff_pos : 0 < exPrime W Q₀ 1 - 1 * sourceExpGallager 1 P_V := by linarith
  refine ⟨hZ, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [csiszarSecondExp_eq_dual P_V W zero_lt_one]
    have h1 : ((exPrime W Q₀ 1 - 1 * sourceExpGallager 1 P_V : ℝ) : EReal) ≤
        concaveHullIciOne (exPrimeGlobal W) 1 - ((1 * sourceExpGallager 1 P_V : ℝ) : EReal) := by
      rw [EReal.coe_sub]
      exact EReal.sub_le_sub ((EReal.coe_le_coe_iff.2 (exPrime_le_exPrimeGlobal W Q₀ 1)).trans
        (concaveHullIciOne_ge_self (exPrimeGlobal W) le_rfl)) le_rfl
    exact (EReal.coe_lt_coe_iff.2 hdiff_pos).trans_le (h1.trans (le_iSup (fun l : {l : ℝ // 1 ≤ l} ↦
      concaveHullIciOne (exPrimeGlobal W) l.1 - ((1 * sourceExpGallager l.1 P_V : ℝ) : EReal))
      ⟨1, le_rfl⟩))
  · rw [csiszarSecondExp_eq_dual P_V W zero_lt_one]
    refine lt_of_le_of_lt (iSup_le fun ⟨lam, _⟩ ↦ ?_) (EReal.coe_lt_top (Real.log 10))
    have hch : concaveHullIciOne (exPrimeGlobal W) lam ≤ (Real.log 10 : EReal) := by
      rw [concaveHullIciOne_def]
      refine iSup_le fun ⟨⟨r, w, ρ⟩, hw, hsw, _, _⟩ ↦ EReal.coe_le_coe_iff.2 ?_
      calc ∑ k : Fin r, w k * exPrimeGlobal W (ρ k)
          ≤ ∑ k : Fin r, w k * Real.log 10 :=
            sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hexPrimeGlobal_ub (ρ k)) (hw k)
        _ = Real.log 10 := by rw [← Finset.sum_mul, hsw, one_mul]
    have hEs := mul_nonneg zero_le_one (sourceExpGallager_nonneg (by linarith) P_V)
    exact (EReal.sub_le_sub hch (EReal.coe_nonneg.2 hEs)).trans_eq (sub_zero _)
  · rw [gallagerNoPartDualExp_def]
    have h0 : ((0 : ℝ) : EReal) < ((exGlobal W 1 - 1 * sourceExpGallager 1 P_V : ℝ) : EReal) :=
      EReal.coe_lt_coe_iff.2 (by linarith [(exPrime_le_ex W Q₀ 1).trans (ex_le_exGlobal W Q₀ 1)])
    exact h0.trans_le (le_iSup (fun ρ : {ρ : ℝ // 1 ≤ ρ} ↦
      ((exGlobal W ρ.1 - 1 * sourceExpGallager ρ.1 P_V : ℝ) : EReal)) ⟨1, le_rfl⟩)
  · rw [gallagerNoPartDualExp_def]
    refine lt_of_le_of_lt (iSup_le fun ⟨ρ, _⟩ ↦ EReal.coe_le_coe_iff.2 ?_)
      (EReal.coe_lt_top (Real.log 10))
    have hEs := mul_nonneg zero_le_one (sourceExpGallager_nonneg (by linarith) P_V)
    linarith [hexGlobal_ub ρ]

end NonVacuity

end Papers.arxiv_2507_03481

end
