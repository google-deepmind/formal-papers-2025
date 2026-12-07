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

/-!
# Dual-Domain Partitioned JSCC Expurgation Bounds (`arXiv:2507.03481v3`)

Dual-domain error-exponent bounds and partitioned achievability for Moeini and Guillén i Fàbregas
(`arXiv:2507.03481v3`, Secs. III.B, VI.A):
* `lem_dual_given_nonasymp`, `lem_dual_given_asymp`: Lemma `lem-dual-given` (`eq-exp-given-dual`).
* `classSourceExp`, `cor_es_nonasymp`, `cor_es_asymp`, `cor_es_spurious_t_counterexample`:
  Corollary `cor-es` (with repaired class-source exponent scaling).
* `thm_dual_best_partition_witness`, `thm_dual_best_partition`: Theorem `thm-dual-best-partition`
  (`eq-exp-dual`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter Finset InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2507_03481

private lemma support_ncard_pos {V : Type*} [Finite V] (P_V : PMF V) :
    0 < P_V.support.ncard :=
  (Set.ncard_pos (Set.toFinite P_V.support)).2 P_V.support_nonempty

/-! ### Dual-Domain Given-Partition Bounds (`lem-dual-given`) -/

section DualGiven

private lemma tendsto_log_add_one_sq_div {n : ℕ → ℕ}
    (hn_top : Filter.Tendsto n Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun r ↦ (Real.log ((n r : ℝ) + 1)) ^ 2 / (n r : ℝ))
      Filter.atTop (nhds 0) := by
  have hsq_top : Tendsto (fun r ↦ Real.sqrt (n r : ℝ)) atTop atTop :=
    tendsto_atTop_atTop.2 fun b ↦ by
      obtain ⟨N₀, hN₀⟩ := tendsto_atTop_atTop.1
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hn_top) (max 0 b ^ 2)
      exact ⟨N₀, fun r hr ↦ (le_max_right 0 b).trans
        ((Real.sqrt_sq (le_max_left 0 b)).symm.trans_le (Real.sqrt_le_sqrt (hN₀ r hr)))⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (tendsto_inv_atTop_zero.comp hsq_top).const_mul (16 * Real.sqrt 2))
    (Eventually.of_forall fun _ ↦ div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) ?_
  filter_upwards [hn_top.eventually (eventually_ge_atTop 1)] with r hr
  have hn_pos : (0 : ℝ) < (n r : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hr
  have hx_pos : (0 : ℝ) < (n r : ℝ) + 1 := by linarith
  have hlog_le : Real.log ((n r : ℝ) + 1) ≤ 4 * Real.sqrt (Real.sqrt ((n r : ℝ) + 1)) := by
    rw [show Real.log ((n r : ℝ) + 1) =
        4 * Real.log (Real.sqrt (Real.sqrt ((n r : ℝ) + 1))) by
      rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt hx_pos.le]; ring]
    linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (Real.sqrt_pos.2 hx_pos))]
  have hsq_le : (Real.log ((n r : ℝ) + 1)) ^ 2 ≤ 16 * Real.sqrt ((n r : ℝ) + 1) :=
    (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog_le 2).trans_eq
      (by rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]; norm_num)
  have hsqrt_le : Real.sqrt ((n r : ℝ) + 1) ≤ Real.sqrt 2 * Real.sqrt (n r : ℝ) := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by linarith [show (1 : ℝ) ≤ (n r : ℝ) by exact_mod_cast hr])
  rw [div_le_iff₀ hn_pos]
  calc (Real.log ((n r : ℝ) + 1)) ^ 2
      ≤ 16 * Real.sqrt 2 * Real.sqrt (n r : ℝ) := by linarith
    _ = 16 * Real.sqrt 2 * (Real.sqrt (n r : ℝ))⁻¹ * (n r : ℝ) := by
        have hsqrt : (Real.sqrt (n r : ℝ))⁻¹ * (n r : ℝ) = Real.sqrt (n r : ℝ) := by
          calc (Real.sqrt (n r : ℝ))⁻¹ * (n r : ℝ)
              = (Real.sqrt (n r : ℝ))⁻¹ * (Real.sqrt (n r : ℝ) * Real.sqrt (n r : ℝ)) := by
                  rw [Real.mul_self_sqrt hn_pos.le]
            _ = Real.sqrt (n r : ℝ) := inv_mul_cancel_left₀ (Real.sqrt_pos.2 hn_pos).ne' _
        rw [mul_assoc (16 * Real.sqrt 2), hsqrt]

private lemma tendsto_log_add_one_atTop {n : ℕ → ℕ}
    (hn_top : Filter.Tendsto n Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun r ↦ Real.log ((n r : ℝ) + 1)) Filter.atTop Filter.atTop :=
  tendsto_atTop_atTop.2 fun b ↦ by
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge (Real.exp b)
    obtain ⟨R₀, hR₀⟩ := tendsto_atTop_atTop.1 hn_top N₀
    exact ⟨R₀, fun r hr ↦ by
      have h := hN₀.trans (Nat.cast_le.2 (hR₀ r hr))
      simpa using Real.log_le_log (Real.exp_pos b) (by linarith)⟩

private lemma tendsto_log_add_one_pow_log_div {n : ℕ → ℕ}
    (hn_top : Filter.Tendsto n Filter.atTop Filter.atTop) (C : ℝ) :
    Filter.Tendsto
      (fun r ↦ Real.log (((n r : ℝ) + 1) ^ (Real.log ((n r : ℝ) + 1) * C)) / (n r : ℝ))
      Filter.atTop (nhds 0) := by
  rw [show (fun r ↦ Real.log (((n r : ℝ) + 1) ^ (Real.log ((n r : ℝ) + 1) * C)) / (n r : ℝ)) =
      fun r ↦ C * ((Real.log ((n r : ℝ) + 1)) ^ 2 / (n r : ℝ)) from
    funext fun r ↦ by rw [Real.log_rpow (by positivity)]; ring]
  simpa using (tendsto_log_add_one_sq_div hn_top).const_mul C

/-- Finite-blocklength **Lemma `lem-dual-given`** (`eq-exp-given-dual`): for any partition
`part` and `Q : Fin m → PMF X` (`Q c ∈ empTypes X n`), produces ONE codebook `C` valid
simultaneously for all `0 < lam P_i c` and `1 ≤ ρ P_i c ≤ ρ₀`. -/
theorem lem_dual_given_nonasymp
    {V X Y : Type*} [Fintype V] [Nonempty V] [Fintype X] [Nonempty X] [Fintype Y]
    (P_V : PMF V) (W : DiscreteChannel X Y) {k n m : ℕ} (hk : 0 < k) (hn : 0 < n)
    (part : ClassPartition V k m) {Q : Fin m → PMF X} (hQ : ∀ c, Q c ∈ empTypes X n)
    {ρ₀ : ℝ} (hρ₀ : 1 ≤ ρ₀) :
    ∃ C : JSCCCode V X Y k n,
      (∀ v : Fin k → V, C.encoder v ∈ typeClassFin hn (Q (part.assign (empType hk v)))) ∧
      ∀ lam ρ : PMF V → Fin m → ℝ,
        (∀ P_i ∈ empTypes V k,
          0 < lam P_i (part.assign P_i) ∧
          1 ≤ ρ P_i (part.assign P_i) ∧ ρ P_i (part.assign P_i) ≤ ρ₀) →
        jsccAvgErrProb P_V W C ≤
          (12 * ((empTypes V k).card : ℝ) ^ 2) ^ ρ₀ * ((empTypes V k).card : ℝ) *
            ∑ c : Fin m, ∑ P_i ∈ part.types c,
              ((n + 1 : ℝ) ^ (ρ P_i c * Fintype.card X)) *
                Real.exp (-(n : ℝ) * (exPrime W (Q c) (ρ P_i c) +
                  (lam P_i c - ρ P_i c) * ((k : ℝ) / (n : ℝ) * pmfShannonEntropyReal P_i) -
                  ((k : ℝ) / (n : ℝ)) * sourceExpGallager (lam P_i c) P_V)) := by
  classical
  obtain ⟨C, hC_supp, hC_bound⟩ := jscc_partition_master_nonasymp P_V W hk hn part hQ hρ₀
  refine ⟨C, hC_supp, fun lam ρ hpar ↦ (hC_bound ρ fun P_j hPj ↦ (hpar P_j hPj).2).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum fun P_i hPi ↦ ?_)
      (by positivity))⟩
  split_ifs with hsupp
  · obtain ⟨hPi_mem, hPi_c⟩ := (mem_classPartition_types_iff part c P_i).1 hPi
    have hkl := mul_entropy_sub_klDiv_le_sourceExpGallager (hPi_c ▸ (hpar P_i hPi_mem).1).le
      P_V P_i hsupp
    have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.2 hn).ne'
    have h1 := mul_le_mul_of_nonneg_left hkl (Nat.cast_nonneg k)
    have h2 : (n : ℝ) * ((k : ℝ) / (n : ℝ) * pmfShannonEntropyReal P_i) =
        (k : ℝ) * pmfShannonEntropyReal P_i := by field_simp [hn_ne]
    have h3 : (n : ℝ) * ((k : ℝ) / (n : ℝ)) = (k : ℝ) := by field_simp [hn_ne]
    have hexp : Real.exp (-(k : ℝ) *
          discreteKLDiv (fun u ↦ (P_i u).toReal) (fun u ↦ (P_V u).toReal)) *
        Real.exp (-(n : ℝ) * (exPrime W (Q c) (ρ P_i c) -
          ρ P_i c * ((k : ℝ) / (n : ℝ) * pmfShannonEntropyReal P_i))) ≤
        Real.exp (-(n : ℝ) * (exPrime W (Q c) (ρ P_i c) + (lam P_i c - ρ P_i c) *
          ((k : ℝ) / (n : ℝ) * pmfShannonEntropyReal P_i) -
          ((k : ℝ) / (n : ℝ)) * sourceExpGallager (lam P_i c) P_V)) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
      have hlhs : -(n : ℝ) * (exPrime W (Q c) (ρ P_i c) -
            ρ P_i c * ((k : ℝ) / (n : ℝ) * pmfShannonEntropyReal P_i)) =
          -(n : ℝ) * exPrime W (Q c) (ρ P_i c) +
            ρ P_i c * ((k : ℝ) * pmfShannonEntropyReal P_i) := by
        linear_combination ρ P_i c * h2
      have hrhs : -(n : ℝ) * (exPrime W (Q c) (ρ P_i c) + (lam P_i c - ρ P_i c) *
            ((k : ℝ) / (n : ℝ) * pmfShannonEntropyReal P_i) -
            ((k : ℝ) / (n : ℝ)) * sourceExpGallager (lam P_i c) P_V) =
          -(n : ℝ) * exPrime W (Q c) (ρ P_i c) -
            (lam P_i c - ρ P_i c) * ((k : ℝ) * pmfShannonEntropyReal P_i) +
            (k : ℝ) * sourceExpGallager (lam P_i c) P_V := by
        linear_combination -(lam P_i c - ρ P_i c) * h2 + sourceExpGallager (lam P_i c) P_V * h3
      linarith
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hexp (by positivity)
  · positivity

/-- Asymptotic **Lemma `lem-dual-given`** (`eq-exp-given-dual`) along `(k r, n r)` with
`n r → ∞` and `k r / n r → t`: produces universal `(C r, A r)` with `Real.log (A r) / n r → 0`,
valid simultaneously for all eventually bounded `0 < lam ≤ lam_max` and `1 ≤ ρ ≤ ρ_max`. -/
theorem lem_dual_given_asymp
    {V X Y : Type*} [Fintype V] [Nonempty V] [Fintype X] [Nonempty X] [Fintype Y]
    (P_V : PMF V) (W : DiscreteChannel X Y) {t : ℝ} {k n : ℕ → ℕ} {m : ℕ → ℕ}
    (hk : ∀ r, 0 < k r) (hn : ∀ r, 0 < n r)
    (hn_top : Filter.Tendsto n Filter.atTop Filter.atTop)
    (hrate : Filter.Tendsto (fun r ↦ (k r : ℝ) / (n r : ℝ)) Filter.atTop (nhds t))
    (part : ∀ r, ClassPartition V (k r) (m r))
    {Q : ∀ r, Fin (m r) → PMF X} (hQ : ∀ r c, Q r c ∈ empTypes X (n r)) :
    ∃ (C : ∀ r, JSCCCode V X Y (k r) (n r)) (A : ℕ → ℝ),
      (∀ r v, (C r).encoder v ∈ typeClassFin (hn r) (Q r ((part r).assign (empType (hk r) v)))) ∧
      (∀ r, 1 ≤ A r) ∧
      Filter.Tendsto (fun r ↦ Real.log (A r) / (n r : ℝ)) Filter.atTop (nhds 0) ∧
      ∀ (lam ρ : ∀ r, PMF V → Fin (m r) → ℝ) (lam_max ρ_max : ℝ),
        (∀ᶠ r in Filter.atTop, ∀ P_i ∈ empTypes V (k r),
          0 < lam r P_i ((part r).assign P_i) ∧
          lam r P_i ((part r).assign P_i) ≤ lam_max ∧
          1 ≤ ρ r P_i ((part r).assign P_i) ∧
          ρ r P_i ((part r).assign P_i) ≤ ρ_max) →
        ∀ᶠ r in Filter.atTop,
          jsccAvgErrProb P_V W (C r) ≤ A r *
            ∑ c : Fin (m r), ∑ P_i ∈ (part r).types c,
              Real.exp (-(n r : ℝ) * (exPrime W (Q r c) (ρ r P_i c) +
                (lam r P_i c - ρ r P_i c) * (t * pmfShannonEntropyReal P_i) -
                t * sourceExpGallager (lam r P_i c) P_V)) := by
  classical
  obtain ⟨C, A₀, hC_supp, hA₀_ge1, hA₀_log, hC_bound⟩ :=
    jscc_partition_master_asymp P_V W hk hn hn_top hrate part hQ
  let A : ℕ → ℝ := fun r ↦ Real.exp ((n r : ℝ) * Real.sqrt |(k r : ℝ) / (n r : ℝ) - t|) *
    A₀ r * ((n r : ℝ) + 1) ^ (Real.log ((n r : ℝ) + 1) * (Fintype.card X : ℝ))
  have hA_ge1 : ∀ r, 1 ≤ A r := fun r ↦ by
    have hn1 : (1 : ℝ) ≤ (n r : ℝ) + 1 := by exact_mod_cast Nat.le_add_left 1 (n r)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))) (hA₀_ge1 r))
      (Real.one_le_rpow hn1 (mul_nonneg (Real.log_nonneg hn1) (Nat.cast_nonneg _)))
  have habs_zero : Tendsto (fun r ↦ |(k r : ℝ) / (n r : ℝ) - t|) atTop (nhds 0) := by
    simpa [sub_self, abs_zero] using (hrate.sub_const t).abs
  have hA_log : Tendsto (fun r ↦ Real.log (A r) / (n r : ℝ)) atTop (nhds 0) := by
    have hsqrt_zero : Tendsto (fun r ↦ Real.sqrt |(k r : ℝ) / (n r : ℝ) - t|) atTop (nhds 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp habs_zero
    have hsum : Tendsto (fun r ↦ Real.sqrt |(k r : ℝ) / (n r : ℝ) - t| +
        Real.log (A₀ r) / (n r : ℝ) + Real.log (((n r : ℝ) + 1) ^
          (Real.log ((n r : ℝ) + 1) * (Fintype.card X : ℝ))) / (n r : ℝ)) atTop (nhds 0) := by
      simpa only [add_zero] using
        (hsqrt_zero.add hA₀_log).add (tendsto_log_add_one_pow_log_div hn_top (Fintype.card X : ℝ))
    refine hsum.congr' (Eventually.of_forall fun r ↦ ?_)
    have hA₀_pos : 0 < A₀ r := by linarith [hA₀_ge1 r]
    have hp_pos : (0 : ℝ) <
        ((n r : ℝ) + 1) ^ (Real.log ((n r : ℝ) + 1) * (Fintype.card X : ℝ)) := by positivity
    dsimp only [A]
    rw [Real.log_mul (mul_pos (Real.exp_pos _) hA₀_pos).ne' hp_pos.ne',
      Real.log_mul (Real.exp_pos _).ne' hA₀_pos.ne', Real.log_exp]
    field_simp [(Nat.cast_pos.2 (hn r)).ne']
  refine ⟨C, A, hC_supp, hA_ge1, hA_log, fun lam ρ lam_max ρ_max hpar_ev ↦ ?_⟩
  have hC_ev := hC_bound ρ ρ_max (hpar_ev.mono fun r hr P_j hPj ↦ (hr P_j hPj).2.2)
  let K : ℝ := (|lam_max| + |ρ_max| + (1 + |lam_max|)) * Real.log (Fintype.card V : ℝ) + 1
  have hlogV_nn : 0 ≤ Real.log (Fintype.card V : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.2 Fintype.card_pos)
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  have hev_sqrt : ∀ᶠ r in atTop, K * |(k r : ℝ) / (n r : ℝ) - t| ≤
      Real.sqrt |(k r : ℝ) / (n r : ℝ) - t| := by
    filter_upwards [habs_zero.eventually (gt_mem_nhds (inv_pos.2 (pow_pos hK_pos 2)))] with r hr
    have h1 := mul_le_mul_of_nonneg_left hr.le (pow_pos hK_pos 2).le
    rw [mul_inv_cancel₀ (pow_pos hK_pos 2).ne'] at h1
    exact Real.le_sqrt_of_sq_le
      (by rw [mul_pow]; nlinarith [abs_nonneg ((k r : ℝ) / (n r : ℝ) - t)])
  filter_upwards [hC_ev, hpar_ev, hev_sqrt,
    (tendsto_log_add_one_atTop hn_top).eventually (eventually_ge_atTop ρ_max)]
    with r hCr hpar_r hsqrt_r hlog_r
  refine hCr.trans ?_; dsimp only [A]
  rw [show Real.exp ((n r : ℝ) * Real.sqrt |(k r : ℝ) / (n r : ℝ) - t|) * A₀ r *
      ((n r : ℝ) + 1) ^ (Real.log ((n r : ℝ) + 1) * (Fintype.card X : ℝ)) =
      A₀ r * (((n r : ℝ) + 1) ^ (Real.log ((n r : ℝ) + 1) * (Fintype.card X : ℝ)) *
        Real.exp ((n r : ℝ) * Real.sqrt |(k r : ℝ) / (n r : ℝ) - t|)) by ring, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith [hA₀_ge1 r])
  simp_rw [Finset.mul_sum]; refine Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum fun P_i hPi ↦ ?_
  split_ifs with hsupp
  · obtain ⟨hPi_mem, hPi_c⟩ := (mem_classPartition_types_iff (part r) c P_i).1 hPi
    obtain ⟨hlam_pos, hlam_le, hρ_ge, hρ_le⟩ := hpar_r P_i hPi_mem
    rw [hPi_c] at hlam_pos hlam_le hρ_ge hρ_le
    have hpow_le : ((n r + 1 : ℝ) ^ (ρ r P_i c * Fintype.card X)) ≤
        ((n r : ℝ) + 1) ^ (Real.log ((n r : ℝ) + 1) * (Fintype.card X : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.le_add_left 1 (n r))
        (mul_le_mul_of_nonneg_right (hρ_le.trans hlog_r) (Nat.cast_nonneg _))
    have hkl := mul_entropy_sub_klDiv_le_sourceExpGallager hlam_pos.le P_V P_i hsupp
    have hn_pos : (0 : ℝ) < (n r : ℝ) := Nat.cast_pos.2 (hn r)
    have hkn : (n r : ℝ) * ((k r : ℝ) / (n r : ℝ)) = (k r : ℝ) := mul_div_cancel₀ _ hn_pos.ne'
    have hEs_le : sourceExpGallager (lam r P_i c) P_V ≤
        (1 + |lam_max|) * Real.log (Fintype.card V : ℝ) :=
      (sourceExpGallager_le_mul_log_card_support hlam_pos.le P_V).trans (mul_le_mul
        (by linarith [le_abs_self lam_max])
        (Real.log_le_log (Nat.cast_pos.2 (support_ncard_pos P_V))
          (Nat.cast_le.2 ((Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans_eq
            (by rw [Set.ncard_univ, Nat.card_eq_fintype_card]))))
        (Real.log_nonneg (Nat.one_le_cast.2 (support_ncard_pos P_V))) (by positivity))
    have hdiff_abs : |(lam r P_i c - ρ r P_i c) * pmfShannonEntropyReal P_i -
        sourceExpGallager (lam r P_i c) P_V| ≤ K := by
      have hlr : |lam r P_i c - ρ r P_i c| ≤ |lam_max| + |ρ_max| := abs_le.2
        ⟨by linarith [le_abs_self ρ_max, abs_nonneg lam_max],
          by linarith [le_abs_self lam_max, abs_nonneg ρ_max]⟩
      have hm := mul_le_mul hlr (pmfShannonEntropyReal_le_log_card P_i)
        (pmfShannonEntropyReal_nonneg P_i) (by positivity)
      have hsub : |(lam r P_i c - ρ r P_i c) * pmfShannonEntropyReal P_i -
          sourceExpGallager (lam r P_i c) P_V| ≤
          |lam r P_i c - ρ r P_i c| * pmfShannonEntropyReal P_i +
            sourceExpGallager (lam r P_i c) P_V :=
        (abs_sub _ _).trans_eq (by
          rw [abs_mul, abs_of_nonneg (pmfShannonEntropyReal_nonneg P_i),
            abs_of_nonneg (sourceExpGallager_nonneg hlam_pos.le P_V)])
      dsimp only [K]; linarith
    have hshift : -(n r : ℝ) * Real.sqrt |(k r : ℝ) / (n r : ℝ) - t| ≤
        ((k r : ℝ) - (n r : ℝ) * t) * ((lam r P_i c - ρ r P_i c) *
          pmfShannonEntropyReal P_i - sourceExpGallager (lam r P_i c) P_V) := by
      have h1 : |((k r : ℝ) / (n r : ℝ) - t) * ((lam r P_i c - ρ r P_i c) *
          pmfShannonEntropyReal P_i - sourceExpGallager (lam r P_i c) P_V)| ≤
          Real.sqrt |(k r : ℝ) / (n r : ℝ) - t| := by
        rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hdiff_abs (abs_nonneg _)).trans
          (by rw [mul_comm]; exact hsqrt_r)
      have h2 := mul_le_mul_of_nonneg_left (abs_le.1 h1).1 hn_pos.le
      have hmul_eq : (n r : ℝ) * (((k r : ℝ) / (n r : ℝ) - t) * ((lam r P_i c - ρ r P_i c) *
            pmfShannonEntropyReal P_i - sourceExpGallager (lam r P_i c) P_V)) =
          ((k r : ℝ) - (n r : ℝ) * t) * ((lam r P_i c - ρ r P_i c) *
            pmfShannonEntropyReal P_i - sourceExpGallager (lam r P_i c) P_V) := by
        have hsub_kn : (n r : ℝ) * ((k r : ℝ) / (n r : ℝ) - t) = (k r : ℝ) - (n r : ℝ) * t := by
          rw [mul_sub, hkn]
        rw [← mul_assoc, hsub_kn]
      linarith
    have hexp_le : Real.exp (-(k r : ℝ) *
          discreteKLDiv (fun u ↦ (P_i u).toReal) (fun u ↦ (P_V u).toReal)) *
        Real.exp (-(n r : ℝ) * (exPrime W (Q r c) (ρ r P_i c) -
          ρ r P_i c * ((k r : ℝ) / (n r : ℝ) * pmfShannonEntropyReal P_i))) ≤
        Real.exp ((n r : ℝ) * Real.sqrt |(k r : ℝ) / (n r : ℝ) - t|) *
        Real.exp (-(n r : ℝ) * (exPrime W (Q r c) (ρ r P_i c) + (lam r P_i c - ρ r P_i c) *
          (t * pmfShannonEntropyReal P_i) - t * sourceExpGallager (lam r P_i c) P_V)) := by
      rw [← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.2 ?_
      have h1 := mul_le_mul_of_nonneg_left hkl (Nat.cast_nonneg (k r))
      have h4 : (n r : ℝ) * ((k r : ℝ) / (n r : ℝ) * pmfShannonEntropyReal P_i) =
          (k r : ℝ) * pmfShannonEntropyReal P_i := by rw [← mul_assoc, hkn]
      linarith [show -(n r : ℝ) * (exPrime W (Q r c) (ρ r P_i c) -
            ρ r P_i c * ((k r : ℝ) / (n r : ℝ) * pmfShannonEntropyReal P_i)) =
          -(n r : ℝ) * exPrime W (Q r c) (ρ r P_i c) +
            ρ r P_i c * ((k r : ℝ) * pmfShannonEntropyReal P_i) by
        linear_combination ρ r P_i c * h4]
    rw [mul_assoc ((n r + 1 : ℝ) ^ _), mul_assoc (((n r : ℝ) + 1) ^ _)]
    exact mul_le_mul hpow_le hexp_le (by positivity) (by positivity)
  · positivity

end DualGiven

/-! ### Corollary `cor-es` and Verified Scaling Erratum Counterexample -/

section CorollaryEsAndErratum

/-- Gallager-type source exponent restricted to class `c` of a partition `part` at blocklength `k`:
$E_s^{(c)}(\rho, P_V^k) = (1 + \rho) \log \sum_{\mathbf{v} \in \mathcal{A}_c}
P_V^k(\mathbf{v})^{1 / (1 + \rho)}$. -/
def classSourceExp {V : Type*} [Fintype V] {k m : ℕ}
    (part : ClassPartition V k m) (hk : 0 < k) (c : Fin m) (ρ : ℝ) (P_V : PMF V) : ℝ :=
  (1 + ρ) * Real.log (∑ v ∈ part.seqs hk c, (PMF.iidPMF k P_V v).toReal ^ (1 / (1 + ρ)))

/-- Definitional unfolding of `classSourceExp`. -/
lemma classSourceExp_def {V : Type*} [Fintype V] {k m : ℕ}
    (part : ClassPartition V k m) (hk : 0 < k) (c : Fin m) (ρ : ℝ) (P_V : PMF V) :
    classSourceExp part hk c ρ P_V =
      (1 + ρ) * Real.log (∑ v ∈ part.seqs hk c, (PMF.iidPMF k P_V v).toReal ^ (1 / (1 + ρ))) := by
  rfl

private lemma class_type_sum_rpow_bound {V X Y : Type*} [Fintype V] [Nonempty V]
    [Fintype X] [Fintype Y] (P_V : PMF V) {k n m : ℕ} (hk : 0 < k) (hn : 0 < n)
    (part : ClassPartition V k m) (Q : Fin m → PMF X) (W : DiscreteChannel X Y)
    (c : Fin m) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    (∑ P_j ∈ part.types c,
      @ite ℝ (P_j.support ⊆ P_V.support) (Classical.propDecidable _)
        (((n + 1 : ℝ) ^ (ρ * Fintype.card X)) *
          Real.exp (-(k : ℝ) *
            discreteKLDiv (fun u ↦ (P_j u).toReal) (fun u ↦ (P_V u).toReal)) *
          Real.exp (-(n : ℝ) * (exPrime W (Q c) ρ -
            ρ * ((k : ℝ) / (n : ℝ) * pmfShannonEntropyReal P_j)))) 0) ≤
      ((n + 1 : ℝ) ^ (ρ * Fintype.card X)) * ((k + 1 : ℝ) ^ ((1 + ρ) * Fintype.card V)) *
        (∑ v ∈ part.seqs hk c, (PMF.iidPMF k P_V v).toReal ^ (1 / (1 + ρ))) ^ (1 + ρ) *
        Real.exp (-(n : ℝ) * exPrime W (Q c) ρ) := by
  classical
  have h1ρ : 0 < 1 + ρ := by linarith
  let inner : PMF V → ℝ := fun P_j ↦
    ∑ v ∈ typeClassFin hk P_j, (PMF.iidPMF k P_V v).toReal ^ (1 / (1 + ρ))
  have hinner_nn : ∀ P_j, 0 ≤ inner P_j := fun P_j ↦
    Finset.sum_nonneg fun v _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hterm : ∀ P_j ∈ part.types c,
      @ite ℝ (P_j.support ⊆ P_V.support) (Classical.propDecidable _)
        (((n + 1 : ℝ) ^ (ρ * Fintype.card X)) * Real.exp (-(k : ℝ) *
            discreteKLDiv (fun u ↦ (P_j u).toReal) (fun u ↦ (P_V u).toReal)) *
          Real.exp (-(n : ℝ) * (exPrime W (Q c) ρ -
            ρ * ((k : ℝ) / (n : ℝ) * pmfShannonEntropyReal P_j)))) 0 ≤
      ((n + 1 : ℝ) ^ (ρ * Fintype.card X)) * Real.exp (-(n : ℝ) * exPrime W (Q c) ρ) *
        (((k + 1 : ℝ) ^ ((1 + ρ) * Fintype.card V)) * (inner P_j) ^ (1 + ρ)) := by
    intro P_j hPj; split_ifs with hsupp
    · have hPj_mem : P_j ∈ empTypes V k := (mem_classPartition_types_iff part c P_j).1 hPj |>.1
      obtain ⟨v₀, hv₀⟩ := (typeClassFin_nonempty_iff hk P_j).2 hPj_mem
      have hconst : ∀ v ∈ typeClassFin hk P_j,
          (PMF.iidPMF k P_V v).toReal = (PMF.iidPMF k P_V v₀).toReal := fun v hv ↦ by
        rw [iidPMF_eq_of_empType_eq P_V hk (((mem_typeClassFin_iff hk P_j v).1 hv).trans
          ((mem_typeClassFin_iff hk P_j v₀).1 hv₀).symm)]
      have hcard_pos : (0 : ℝ) < ((typeClassFin hk P_j).card : ℝ) :=
        Nat.cast_pos.2 ((typeClassFin_nonempty_iff hk P_j).2 hPj_mem).card_pos
      have hpv₀ : (PMF.iidPMF k P_V v₀).toReal = Real.exp (-(k : ℝ) * (pmfShannonEntropyReal P_j +
          discreteKLDiv (fun u ↦ (P_j u).toReal) (fun u ↦ (P_V u).toReal))) :=
        mul_left_cancel₀ hcard_pos.ne' (by
          rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_congr rfl hconst]
          exact sum_iidPMF_typeClassFin_eq_card_mul_exp P_V hk hsupp)
      have hinner_pow : (inner P_j) ^ (1 + ρ) = ((typeClassFin hk P_j).card : ℝ) ^ (1 + ρ) *
          Real.exp (-(k : ℝ) * (pmfShannonEntropyReal P_j +
            discreteKLDiv (fun u ↦ (P_j u).toReal) (fun u ↦ (P_V u).toReal))) := by
        have hinner_eq : inner P_j = ((typeClassFin hk P_j).card : ℝ) *
            (Real.exp (-(k : ℝ) * (pmfShannonEntropyReal P_j +
              discreteKLDiv (fun u ↦ (P_j u).toReal) (fun u ↦ (P_V u).toReal)))) ^
              (1 / (1 + ρ)) := by
          dsimp only [inner]; rw [Finset.sum_congr rfl (fun v hv ↦ by rw [hconst v hv, hpv₀]),
            Finset.sum_const, nsmul_eq_mul]
        rw [hinner_eq, Real.mul_rpow hcard_pos.le (Real.rpow_nonneg (Real.exp_pos _).le _),
          ← Real.rpow_mul (Real.exp_pos _).le, one_div_mul_cancel h1ρ.ne', Real.rpow_one]
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℝ) ^ Fintype.card V) := by positivity
      have hexp_H_le : Real.exp ((k : ℝ) * pmfShannonEntropyReal P_j) ≤
          (k + 1 : ℝ) ^ Fintype.card V * ((typeClassFin hk P_j).card : ℝ) := by
        have hm := mul_le_mul_of_nonneg_left (inv_pow_mul_exp_le_card_typeClassFin hk hPj_mem)
          hk1_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hk1_pos.ne', one_mul] at hm
      have hrpow_H := Real.rpow_le_rpow (Real.exp_pos _).le hexp_H_le h1ρ.le
      rw [← Real.exp_mul, Real.mul_rpow hk1_pos.le hcard_pos.le,
        ← Real.rpow_natCast (k + 1 : ℝ), ← Real.rpow_mul (by positivity),
        mul_comm (Fintype.card V : ℝ) (1 + ρ)] at hrpow_H
      have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.2 hn).ne'
      have hcore : Real.exp (-(k : ℝ) *
              discreteKLDiv (fun u ↦ (P_j u).toReal) (fun u ↦ (P_V u).toReal)) *
            Real.exp (-(n : ℝ) * (exPrime W (Q c) ρ -
              ρ * ((k : ℝ) / (n : ℝ) * pmfShannonEntropyReal P_j))) ≤
          Real.exp (-(n : ℝ) * exPrime W (Q c) ρ) *
            ((k + 1 : ℝ) ^ ((1 + ρ) * Fintype.card V) * (inner P_j) ^ (1 + ρ)) := by
        calc _ = Real.exp (-(n : ℝ) * exPrime W (Q c) ρ) *
              (Real.exp ((k : ℝ) * pmfShannonEntropyReal P_j * (1 + ρ)) *
                Real.exp (-(k : ℝ) * (pmfShannonEntropyReal P_j +
                  discreteKLDiv (fun u ↦ (P_j u).toReal) (fun u ↦ (P_V u).toReal)))) := by
              rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; field_simp [hn_ne]; ring
          _ ≤ Real.exp (-(n : ℝ) * exPrime W (Q c) ρ) *
                (((k + 1 : ℝ) ^ ((1 + ρ) * Fintype.card V) *
                  ((typeClassFin hk P_j).card : ℝ) ^ (1 + ρ)) *
                Real.exp (-(k : ℝ) * (pmfShannonEntropyReal P_j +
                  discreteKLDiv (fun u ↦ (P_j u).toReal) (fun u ↦ (P_V u).toReal)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrpow_H (Real.exp_pos _).le)
                (Real.exp_pos _).le
          _ = _ := by rw [hinner_pow]; ring
      rw [mul_assoc ((n + 1 : ℝ) ^ _), mul_assoc ((n + 1 : ℝ) ^ _)]
      exact mul_le_mul_of_nonneg_left hcore (by positivity)
    · positivity
  have hsum_rpow : (∑ P_j ∈ part.types c, (inner P_j) ^ (1 + ρ)) ≤
      (∑ v ∈ part.seqs hk c, (PMF.iidPMF k P_V v).toReal ^ (1 / (1 + ρ))) ^ (1 + ρ) := by
    have hr := rpow_sum_le_sum_rpow (part.types c)
      (fun P_j _ ↦ Real.rpow_nonneg (hinner_nn P_j) (1 + ρ)) (one_div_pos.2 h1ρ)
      (div_le_one_of_le₀ (by linarith) h1ρ.le)
    have hsum_inner : ∑ P_j ∈ part.types c, ((inner P_j) ^ (1 + ρ)) ^ (1 / (1 + ρ)) =
        ∑ v ∈ part.seqs hk c, (PMF.iidPMF k P_V v).toReal ^ (1 / (1 + ρ)) := by
      rw [← sum_classPartition_seqs part hk c
        (fun v ↦ (PMF.iidPMF k P_V v).toReal ^ (1 / (1 + ρ)))]
      refine Finset.sum_congr rfl fun P_j _ ↦ ?_
      rw [← Real.rpow_mul (hinner_nn P_j), mul_one_div_cancel h1ρ.ne', Real.rpow_one]
    rw [hsum_inner] at hr
    have hr2 := Real.rpow_le_rpow
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (hinner_nn _) _) _)
      hr h1ρ.le
    rwa [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (hinner_nn _) _),
      one_div_mul_cancel h1ρ.ne', Real.rpow_one] at hr2
  calc ∑ P_j ∈ part.types c, _
      ≤ ∑ P_j ∈ part.types c, ((n + 1 : ℝ) ^ (ρ * Fintype.card X)) *
          Real.exp (-(n : ℝ) * exPrime W (Q c) ρ) *
          (((k + 1 : ℝ) ^ ((1 + ρ) * Fintype.card V)) * (inner P_j) ^ (1 + ρ)) :=
        Finset.sum_le_sum hterm
    _ = ((n + 1 : ℝ) ^ (ρ * Fintype.card X)) * Real.exp (-(n : ℝ) * exPrime W (Q c) ρ) *
          (((k + 1 : ℝ) ^ ((1 + ρ) * Fintype.card V)) *
            ∑ P_j ∈ part.types c, (inner P_j) ^ (1 + ρ)) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ ((n + 1 : ℝ) ^ (ρ * Fintype.card X)) * Real.exp (-(n : ℝ) * exPrime W (Q c) ρ) *
          (((k + 1 : ℝ) ^ ((1 + ρ) * Fintype.card V)) *
            (∑ v ∈ part.seqs hk c, (PMF.iidPMF k P_V v).toReal ^ (1 / (1 + ρ))) ^ (1 + ρ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_rpow (by positivity))
          (by positivity)
    _ = _ := by ring

private lemma rpow_sum_le_exp_classSourceExp {V : Type*} [Fintype V] {k m : ℕ}
    (part : ClassPartition V k m) (hk : 0 < k) (c : Fin m) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (P_V : PMF V) :
    (∑ v ∈ part.seqs hk c, (PMF.iidPMF k P_V v).toReal ^ (1 / (1 + ρ))) ^ (1 + ρ) ≤
      Real.exp (classSourceExp part hk c ρ P_V) := by
  set S : ℝ := ∑ v ∈ part.seqs hk c, (PMF.iidPMF k P_V v).toReal ^ (1 / (1 + ρ))
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun v _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _
  rcases hS_nn.eq_or_lt with h0 | hpos
  · rw [← h0, Real.zero_rpow (by linarith)]; exact (Real.exp_pos _).le
  · rw [classSourceExp_def, mul_comm, Real.exp_mul, Real.exp_log hpos]

/-- Finite-blocklength **Corollary `cor-es`** (repaired scaling, free of the spurious factor `t`
on `classSourceExp`), giving both the multiplicative and exponential forms. -/
theorem cor_es_nonasymp
    {V X Y : Type*} [Fintype V] [Nonempty V] [Fintype X] [Nonempty X] [Fintype Y]
    (P_V : PMF V) (W : DiscreteChannel X Y) {k n m : ℕ} (hk : 0 < k) (hn : 0 < n)
    (part : ClassPartition V k m) {Q : Fin m → PMF X} (hQ : ∀ c, Q c ∈ empTypes X n)
    {ρ₀ : ℝ} (hρ₀ : 1 ≤ ρ₀) :
    ∃ C : JSCCCode V X Y k n,
      (∀ v : Fin k → V, C.encoder v ∈ typeClassFin hn (Q (part.assign (empType hk v)))) ∧
      ∀ ρ : Fin m → ℝ, (∀ c : Fin m, 1 ≤ ρ c ∧ ρ c ≤ ρ₀) →
        jsccAvgErrProb P_V W C ≤
          (12 * ((empTypes V k).card : ℝ) ^ 2) ^ ρ₀ * ((empTypes V k).card : ℝ) *
            ∑ c : Fin m, ((n + 1 : ℝ) ^ (ρ c * Fintype.card X)) *
              ((k + 1 : ℝ) ^ ((1 + ρ c) * Fintype.card V)) *
              (∑ v ∈ part.seqs hk c, (PMF.iidPMF k P_V v).toReal ^ (1 / (1 + ρ c))) ^
                (1 + ρ c) *
              Real.exp (-(n : ℝ) * exPrime W (Q c) (ρ c)) ∧
        jsccAvgErrProb P_V W C ≤
          (12 * ((empTypes V k).card : ℝ) ^ 2) ^ ρ₀ * ((empTypes V k).card : ℝ) *
            ∑ c : Fin m, ((n + 1 : ℝ) ^ (ρ c * Fintype.card X)) *
              ((k + 1 : ℝ) ^ ((1 + ρ c) * Fintype.card V)) *
              Real.exp (-((n : ℝ) * exPrime W (Q c) (ρ c) -
                classSourceExp part hk c (ρ c) P_V)) := by
  obtain ⟨C, hC_supp, hC_bound⟩ := jscc_partition_master_nonasymp P_V W hk hn part hQ hρ₀
  refine ⟨C, hC_supp, fun ρ hρ ↦ ?_⟩
  have hmult : jsccAvgErrProb P_V W C ≤
      (12 * ((empTypes V k).card : ℝ) ^ 2) ^ ρ₀ * ((empTypes V k).card : ℝ) *
        ∑ c : Fin m, ((n + 1 : ℝ) ^ (ρ c * Fintype.card X)) *
          ((k + 1 : ℝ) ^ ((1 + ρ c) * Fintype.card V)) *
          (∑ v ∈ part.seqs hk c, (PMF.iidPMF k P_V v).toReal ^ (1 / (1 + ρ c))) ^ (1 + ρ c) *
          Real.exp (-(n : ℝ) * exPrime W (Q c) (ρ c)) :=
    (hC_bound (fun _ c ↦ ρ c) fun P_j _ ↦ hρ (part.assign P_j)).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ ↦
        class_type_sum_rpow_bound P_V hk hn part Q W c (hρ c).1) (by positivity))
  refine ⟨hmult, hmult.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ ↦ ?_)
    (by positivity))⟩
  rw [mul_assoc _ _ (Real.exp (-(n : ℝ) * exPrime W (Q c) (ρ c)))]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
    (rpow_sum_le_exp_classSourceExp part hk c (zero_le_one.trans (hρ c).1) P_V)
    (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add]; congr 1; ring)) (by positivity)

/-- Asymptotic **Corollary `cor-es`** (repaired scaling, without spurious `t` on
`classSourceExp`): produces universal `(C r, A r)` with `Real.log (A r) / n r → 0`, valid for
all eventually bounded `ρ r c ∈ [1, ρ_max]` in both multiplicative and exponential forms. -/
theorem cor_es_asymp
    {V X Y : Type*} [Fintype V] [Nonempty V] [Fintype X] [Nonempty X] [Fintype Y]
    (P_V : PMF V) (W : DiscreteChannel X Y) {t : ℝ} {k n : ℕ → ℕ} {m : ℕ → ℕ}
    (hk : ∀ r, 0 < k r) (hn : ∀ r, 0 < n r)
    (hn_top : Filter.Tendsto n Filter.atTop Filter.atTop)
    (hrate : Filter.Tendsto (fun r ↦ (k r : ℝ) / (n r : ℝ)) Filter.atTop (nhds t))
    (part : ∀ r, ClassPartition V (k r) (m r))
    {Q : ∀ r, Fin (m r) → PMF X} (hQ : ∀ r c, Q r c ∈ empTypes X (n r)) :
    ∃ (C : ∀ r, JSCCCode V X Y (k r) (n r)) (A : ℕ → ℝ),
      (∀ r v, (C r).encoder v ∈ typeClassFin (hn r) (Q r ((part r).assign (empType (hk r) v)))) ∧
      (∀ r, 1 ≤ A r) ∧
      Filter.Tendsto (fun r ↦ Real.log (A r) / (n r : ℝ)) Filter.atTop (nhds 0) ∧
      ∀ (ρ : ∀ r, Fin (m r) → ℝ) (ρ_max : ℝ),
        (∀ᶠ r in Filter.atTop, ∀ c : Fin (m r), 1 ≤ ρ r c ∧ ρ r c ≤ ρ_max) →
        ∀ᶠ r in Filter.atTop,
          jsccAvgErrProb P_V W (C r) ≤ A r *
            ∑ c : Fin (m r),
              (∑ v ∈ (part r).seqs (hk r) c,
                (PMF.iidPMF (k r) P_V v).toReal ^ (1 / (1 + ρ r c))) ^ (1 + ρ r c) *
              Real.exp (-(n r : ℝ) * exPrime W (Q r c) (ρ r c)) ∧
          jsccAvgErrProb P_V W (C r) ≤ A r *
            ∑ c : Fin (m r),
              Real.exp (-((n r : ℝ) * exPrime W (Q r c) (ρ r c) -
                classSourceExp (part r) (hk r) c (ρ r c) P_V)) := by
  obtain ⟨C, A₀, hC_supp, hA₀_ge1, hA₀_log, hC_bound⟩ :=
    jscc_partition_master_asymp P_V W hk hn hn_top hrate part hQ
  let A : ℕ → ℝ := fun r ↦ A₀ r *
    ((n r : ℝ) + 1) ^ (Real.log ((n r : ℝ) + 1) * (Fintype.card X : ℝ)) *
    ((k r : ℝ) + 1) ^ (Real.log ((n r : ℝ) + 1) * (Fintype.card V : ℝ))
  have hA_ge1 : ∀ r, 1 ≤ A r := fun r ↦ by
    have hn1 : (1 : ℝ) ≤ (n r : ℝ) + 1 := by exact_mod_cast Nat.le_add_left 1 (n r)
    have hk1 : (1 : ℝ) ≤ (k r : ℝ) + 1 := by exact_mod_cast Nat.le_add_left 1 (k r)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (hA₀_ge1 r)
      (Real.one_le_rpow hn1 (mul_nonneg (Real.log_nonneg hn1) (Nat.cast_nonneg _))))
      (Real.one_le_rpow hk1 (mul_nonneg (Real.log_nonneg hn1) (Nat.cast_nonneg _)))
  have hA_log : Tendsto (fun r ↦ Real.log (A r) / (n r : ℝ)) atTop (nhds 0) := by
    have hlog_k : Tendsto (fun r ↦ Real.log (((k r : ℝ) + 1) ^
        (Real.log ((n r : ℝ) + 1) * (Fintype.card V : ℝ))) / (n r : ℝ)) atTop (nhds 0) := by
      have hup : Tendsto (fun r ↦
          (Fintype.card V : ℝ) * Real.log (|t| + 2) * (Real.log ((n r : ℝ) + 1) / (n r : ℝ)) +
            (Fintype.card V : ℝ) * ((Real.log ((n r : ℝ) + 1)) ^ 2 / (n r : ℝ)))
          atTop (nhds 0) := by
        simpa using ((tendsto_log_add_one_div hn_top).const_mul
          ((Fintype.card V : ℝ) * Real.log (|t| + 2))).add
          ((tendsto_log_add_one_sq_div hn_top).const_mul (Fintype.card V : ℝ))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
        (Eventually.of_forall fun r ↦ by
          have hk1 : (1 : ℝ) ≤ (k r : ℝ) + 1 := by exact_mod_cast Nat.le_add_left 1 (k r)
          have hn1 : (1 : ℝ) ≤ (n r : ℝ) + 1 := by exact_mod_cast Nat.le_add_left 1 (n r)
          rw [Real.log_rpow (by linarith)]
          exact div_nonneg (mul_nonneg (mul_nonneg (Real.log_nonneg hn1) (Nat.cast_nonneg _))
            (Real.log_nonneg hk1)) (Nat.cast_nonneg _)) ?_
      filter_upwards [hrate.eventually (gt_mem_nhds (show t < |t| + 1 by linarith [le_abs_self t])),
        hn_top.eventually (eventually_ge_atTop 1)] with r hr_lt hn1
      have hn_pos : (0 : ℝ) < (n r : ℝ) := Nat.cast_pos.2 (hn r)
      have hn1' : (1 : ℝ) ≤ (n r : ℝ) + 1 := by exact_mod_cast Nat.le_add_left 1 (n r)
      have hk_le : (k r : ℝ) + 1 ≤ (|t| + 2) * (n r : ℝ) := by
        have : (1 : ℝ) ≤ (n r : ℝ) := Nat.one_le_cast.2 hn1
        linarith [(div_lt_iff₀ hn_pos).1 hr_lt]
      have hlog1 : Real.log ((k r : ℝ) + 1) ≤ Real.log (|t| + 2) + Real.log ((n r : ℝ) + 1) := by
        have hle := Real.log_le_log (by positivity) hk_le
        rw [Real.log_mul (by positivity) hn_pos.ne'] at hle
        linarith [Real.log_le_log hn_pos (by linarith : (n r : ℝ) ≤ (n r : ℝ) + 1)]
      rw [Real.log_rpow (by positivity)]
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog1
        (mul_nonneg (Real.log_nonneg hn1') (Nat.cast_nonneg _))) hn_pos.le).trans_eq (by ring)
    have hsum : Tendsto (fun r ↦ Real.log (A₀ r) / (n r : ℝ) + Real.log (((n r : ℝ) + 1) ^
          (Real.log ((n r : ℝ) + 1) * (Fintype.card X : ℝ))) / (n r : ℝ) +
        Real.log (((k r : ℝ) + 1) ^ (Real.log ((n r : ℝ) + 1) * (Fintype.card V : ℝ))) /
          (n r : ℝ)) atTop (nhds 0) := by
      simpa only [add_zero] using (hA₀_log.add
        (tendsto_log_add_one_pow_log_div hn_top (Fintype.card X : ℝ))).add hlog_k
    refine hsum.congr' (Eventually.of_forall fun r ↦ ?_)
    have hA₀_pos : 0 < A₀ r := by linarith [hA₀_ge1 r]
    have hp1 : (0 : ℝ) < ((n r : ℝ) + 1) ^ (Real.log ((n r : ℝ) + 1) * (Fintype.card X : ℝ)) := by
      positivity
    have hp2 : (0 : ℝ) < ((k r : ℝ) + 1) ^ (Real.log ((n r : ℝ) + 1) * (Fintype.card V : ℝ)) := by
      positivity
    dsimp only [A]
    rw [Real.log_mul (mul_pos hA₀_pos hp1).ne' hp2.ne', Real.log_mul hA₀_pos.ne' hp1.ne']; ring
  refine ⟨C, A, hC_supp, hA_ge1, hA_log, fun ρ ρ_max hρ_ev ↦ ?_⟩
  have hC_ev := hC_bound (fun r _ c ↦ ρ r c) ρ_max
    (hρ_ev.mono fun r hr P_j _ ↦ hr ((part r).assign P_j))
  filter_upwards [hC_ev, hρ_ev,
    (tendsto_log_add_one_atTop hn_top).eventually (eventually_ge_atTop (1 + ρ_max))]
    with r hCr hρ_r hlog_r
  have hA₀_nn : 0 ≤ A₀ r := by linarith [hA₀_ge1 r]
  have hmult : jsccAvgErrProb P_V W (C r) ≤ A r * ∑ c : Fin (m r),
      (∑ v ∈ (part r).seqs (hk r) c, (PMF.iidPMF (k r) P_V v).toReal ^ (1 / (1 + ρ r c))) ^
        (1 + ρ r c) * Real.exp (-(n r : ℝ) * exPrime W (Q r c) (ρ r c)) := by
    refine hCr.trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ ↦
      class_type_sum_rpow_bound P_V (hk r) (hn r) (part r) (Q r) W c (hρ_r c).1) hA₀_nn).trans
      ?_)
    have hA_eq : A r = A₀ r * (((n r : ℝ) + 1) ^ (Real.log ((n r : ℝ) + 1) * (Fintype.card X : ℝ)) *
        ((k r : ℝ) + 1) ^ (Real.log ((n r : ℝ) + 1) * (Fintype.card V : ℝ))) := by
      dsimp only [A]; ring
    rw [hA_eq, mul_assoc (A₀ r)]
    refine mul_le_mul_of_nonneg_left ?_ hA₀_nn
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun c _ ↦ ?_
    have hpx : ((n r : ℝ) + 1) ^ (ρ r c * (Fintype.card X : ℝ)) ≤
        ((n r : ℝ) + 1) ^ (Real.log ((n r : ℝ) + 1) * (Fintype.card X : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_left (Nat.cast_nonneg (n r)))
        (mul_le_mul_of_nonneg_right (by linarith [(hρ_r c).2]) (Nat.cast_nonneg (Fintype.card X)))
    have hpk : ((k r : ℝ) + 1) ^ ((1 + ρ r c) * (Fintype.card V : ℝ)) ≤
        ((k r : ℝ) + 1) ^ (Real.log ((n r : ℝ) + 1) * (Fintype.card V : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_left (Nat.cast_nonneg (k r)))
        (mul_le_mul_of_nonneg_right (by linarith [(hρ_r c).2]) (Nat.cast_nonneg (Fintype.card V)))
    rw [mul_assoc (((n r : ℝ) + 1) ^ (ρ r c * (Fintype.card X : ℝ)) *
      ((k r : ℝ) + 1) ^ ((1 + ρ r c) * (Fintype.card V : ℝ)))]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hpx hpk (by positivity) (by positivity))
      (by positivity)
  refine ⟨hmult, hmult.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ ↦ ?_)
    (by linarith [hA_ge1 r]))⟩
  exact (mul_le_mul_of_nonneg_right (rpow_sum_le_exp_classSourceExp (part r) (hk r) c
    (zero_le_one.trans (hρ_r c).1) P_V) (Real.exp_pos _).le).trans_eq
    (by rw [← Real.exp_add]; congr 1; ring)

private lemma bhattacharyya_pureFst (x x' : Bool × Fin 4) :
    InformationTheory.bhattacharyyaCoeff (fun z : Bool × Fin 4 ↦ PMF.pure z.1) x x' =
      if x.1 = x'.1 then 1 else 0 := by
  rw [InformationTheory.bhattacharyyaCoeff_def, Fintype.sum_bool]
  rcases x with ⟨a, _⟩; rcases x' with ⟨b, _⟩
  cases a <;> cases b <;> simp [PMF.pure_apply]

/-- Concrete counterexample demonstrating the scaling erratum in Corollary `cor-es`: on
`V = Fin 8`, `P_V = uniformFintype (Fin 8)`, `X = Bool × Fin 4`, `Y = Bool`,
`W x = PMF.pure x.1`, `Q 0 = uniformFintype (Bool × Fin 4)`, `k r = 4 * (r + 1)`,
`n r = 8 * (r + 1)` (`t = 1/2`), all standing cardinality conditions hold (`|(part r).seqs 0| ≤
|typeClassFin (Q 0)|`), every JSCC code has `1/2 ≤ jsccAvgErrProb P_V W C`, whereas the literal
expression with spurious `t` on `classSourceExp` equals `exp(-(2 * (r + 1) * log 2))` and
tends to `0`. -/
theorem cor_es_spurious_t_counterexample :
    let V := Fin 8
    let P_V : PMF V := PMF.uniformFintype V
    let W : DiscreteChannel (Bool × Fin 4) Bool := fun x ↦ PMF.pure x.1
    let t : ℝ := 1 / 2
    let Q : Fin 1 → PMF (Bool × Fin 4) := fun _ ↦ PMF.uniformFintype (Bool × Fin 4)
    let k : ℕ → ℕ := fun r ↦ 4 * (r + 1)
    let n : ℕ → ℕ := fun r ↦ 8 * (r + 1)
    let part : ∀ r, ClassPartition V (k r) 1 := fun _ ↦ ⟨fun _ ↦ 0⟩
    have hk : ∀ r, 0 < k r := fun r ↦ by dsimp only [k]; omega
    have hn : ∀ r, 0 < n r := fun r ↦ by dsimp only [n]; omega
    (∀ r, Q 0 ∈ empTypes (Bool × Fin 4) (n r)) ∧
    (∀ r, ((part r).seqs (hk r) 0).card ≤ (typeClassFin (hn r) (Q 0)).card) ∧
    (∀ r : ℕ, ((k r : ℝ) / (n r : ℝ)) = t) ∧
    (∀ r (C : JSCCCode V (Bool × Fin 4) Bool (k r) (n r)),
      1 / 2 ≤ jsccAvgErrProb P_V W C) ∧
    (∀ r, Real.exp (-((n r : ℕ) * exPrime W (Q 0) 1 -
      t * classSourceExp (part r) (hk r) 0 1 P_V)) =
        Real.exp (-(2 * ((r : ℝ) + 1) * Real.log 2))) ∧
    Filter.Tendsto (fun r ↦ Real.exp (-((n r : ℕ) * exPrime W (Q 0) 1 -
      t * classSourceExp (part r) (hk r) 0 1 P_V))) Filter.atTop (nhds 0) := by
  classical
  dsimp only
  set P_V : PMF (Fin 8) := PMF.uniformFintype (Fin 8)
  set W : DiscreteChannel (Bool × Fin 4) Bool := fun x ↦ PMF.pure x.1
  set Q : Fin 1 → PMF (Bool × Fin 4) := fun _ ↦ PMF.uniformFintype (Bool × Fin 4)
  let k : ℕ → ℕ := fun r ↦ 4 * (r + 1)
  let n : ℕ → ℕ := fun r ↦ 8 * (r + 1)
  let part : ∀ r, ClassPartition (Fin 8) (k r) 1 := fun _ ↦ ⟨fun _ ↦ 0⟩
  have hk : ∀ r, 0 < k r := fun r ↦ by dsimp only [k]; omega
  have hn : ∀ r, 0 < n r := fun r ↦ by dsimp only [n]; omega
  have hQ_mem : ∀ r, Q 0 ∈ empTypes (Bool × Fin 4) (n r) := fun r ↦ by
    let e : Fin (r + 1) × (Bool × Fin 4) ≃ Fin (n r) :=
      Fintype.equivFinOfCardEq (by simp [n, Fintype.card_bool, Fintype.card_fin]; ring)
    let x₀ : Fin (n r) → Bool × Fin 4 := Prod.snd ∘ e.symm
    refine (mem_empTypes_iff (hn r) (Q 0)).2 ⟨x₀, PMF.ext fun z ↦ ?_⟩
    refine (ENNReal.toReal_eq_toReal_iff' ((empType (hn r) x₀).apply_ne_top z)
      ((Q 0).apply_ne_top z)).1 ?_
    rw [toReal_empType_apply]
    have hcard : (Finset.univ.filter fun i : Fin (n r) ↦ x₀ i = z).card = r + 1 := by
      rw [← Finset.card_map e.symm.toEmbedding]
      have himg : (Finset.univ.filter fun i : Fin (n r) ↦ x₀ i = z).map e.symm.toEmbedding =
          Finset.univ.image (fun j : Fin (r + 1) ↦ (j, z)) := by
        ext ⟨j, w⟩; simp [x₀, eq_comm]
      rw [himg, Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.ext_iff.1 h).1, Finset.card_fin]
    have hn_c : (n r : ℝ) = 8 * ((r : ℝ) + 1) := by dsimp only [n]; push_cast; ring
    rw [hcard]; simp only [Q, PMF.uniformFintype_apply, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast, hn_c]
    have hne : (r : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hne]; push_cast; ring
  have hcard_tc :
      ∀ r, ((part r).seqs (hk r) 0).card ≤ (typeClassFin (hn r) (Q 0)).card := fun r ↦ by
    let e8 : Bool × Fin 4 ≃ Fin 8 := Fintype.equivFinOfCardEq (by simp)
    let e8m : Fin (r + 1) × Fin 8 ≃ Fin (n r) :=
      Fintype.equivFinOfCardEq (by simp [n, mul_comm])
    let seq : (Fin (r + 1) → Equiv.Perm (Fin 8)) → Fin (n r) → Bool × Fin 4 :=
      fun σ i ↦ e8.symm (σ (e8m.symm i).1 (e8m.symm i).2)
    have hle : (Finset.univ : Finset (Fin (r + 1) → Equiv.Perm (Fin 8))).card ≤
        (typeClassFin (hn r) (Q 0)).card := by
      refine Finset.card_le_card_of_injOn seq (fun σ _ ↦ ?_) fun σ₁ _ σ₂ _ h ↦ ?_
      · rw [Finset.mem_coe, mem_typeClassFin_iff]; ext z
        refine (ENNReal.toReal_eq_toReal_iff' ((empType (hn r) (seq σ)).apply_ne_top z)
          ((Q 0).apply_ne_top z)).1 ?_
        rw [toReal_empType_apply]
        have hcnt : (Finset.univ.filter fun i : Fin (n r) ↦ seq σ i = z).card = r + 1 := by
          let φ : Fin (r + 1) → Fin (n r) := fun j ↦ e8m (j, (σ j).symm (e8 z))
          refine (Finset.card_bij (fun j _ ↦ φ j)
            (fun j _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [seq, φ]⟩)
            (fun j₁ _ j₂ _ hj ↦ (Prod.ext_iff.1 (e8m.injective hj)).1) fun i hi ↦ ?_).symm.trans
            (Finset.card_fin (r + 1))
          refine ⟨(e8m.symm i).1, Finset.mem_univ _, ?_⟩
          have h2 : (e8m.symm i).2 = (σ (e8m.symm i).1).symm (e8 z) := by
            apply (σ (e8m.symm i).1).injective
            simpa [seq] using congrArg e8 (Finset.mem_filter.1 hi).2
          change e8m ((e8m.symm i).1, (σ (e8m.symm i).1).symm (e8 z)) = i
          rw [← h2, e8m.apply_symm_apply]
        have hn_c : (n r : ℝ) = 8 * ((r : ℝ) + 1) := by dsimp only [n]; push_cast; ring
        rw [hcnt]; simp only [Q, PMF.uniformFintype_apply, Fintype.card_prod, Fintype.card_bool,
          Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast, hn_c]
        have hne : (r : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hne]; push_cast; ring
      · funext j; ext l
        have hjl := congrFun h (e8m (j, l))
        simp only [seq, e8m.symm_apply_apply] at hjl
        exact congrArg Fin.val (e8.symm.injective hjl)
    have hseqs : ((part r).seqs (hk r) 0).card ≤ 4096 ^ (r + 1) := by
      rw [show (part r).seqs (hk r) 0 = Finset.univ by
        ext v; simp [mem_classPartition_seqs_iff, part]]
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      exact le_of_eq (by dsimp only [k]; rw [pow_mul]; norm_num)
    have hperm_card : (Finset.univ : Finset (Fin (r + 1) → Equiv.Perm (Fin 8))).card =
        40320 ^ (r + 1) := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_perm, Fintype.card_fin]
      norm_num [Nat.factorial]
    exact hseqs.trans ((Nat.pow_le_pow_left (by norm_num : 4096 ≤ 40320) (r + 1)).trans
      (hperm_card ▸ hle))
  have hrate : ∀ r : ℕ, ((k r : ℝ) / (n r : ℝ)) = 1 / 2 := fun r ↦ by
    have hne : (r : ℝ) + 1 ≠ 0 := by positivity
    dsimp only [k, n]; push_cast; field_simp [hne]; norm_num
  have hpv_unif : ∀ r (v : Fin (k r) → Fin 8),
      (PMF.iidPMF (k r) P_V v).toReal = ((8 ^ (k r) : ℕ) : ℝ)⁻¹ := fun r v ↦ by
    rw [toReal_iidPMF_apply]
    simp_rw [show ∀ a : Fin 8, (P_V a).toReal = (8 : ℝ)⁻¹ from fun _ ↦ by
      simp [P_V, PMF.uniformFintype_apply], Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast; rw [inv_pow]
  have hconverse : ∀ r (C : JSCCCode (Fin 8) (Bool × Fin 4) Bool (k r) (n r)),
      1 / 2 ≤ jsccAvgErrProb P_V W C := fun r C ↦ by
    rw [jsccAvgErrProb_def]; simp_rw [hpv_unif, ← Finset.mul_sum]
    have hcw : ∀ v, jsccCodewordErrProb W C v = 1 - ∑ y : Fin (n r) → Bool,
        if C.decoder y = v then (dmcExtend (n r) W (C.encoder v) y).toReal else 0 :=
      fun v ↦ by
        rw [jsccCodewordErrProb_def, ← (dmcExtend (n r) W (C.encoder v)).sum_toReal_eq_one,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> ring
    have hsum_err : (((8 ^ (k r) : ℕ) : ℝ) - ((2 ^ (n r) : ℕ) : ℝ)) ≤
        ∑ v : Fin (k r) → Fin 8, jsccCodewordErrProb W C v := by
      simp_rw [hcw, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one, Fintype.card_fun, Fintype.card_fin]
      rw [Finset.sum_comm]
      have hsum_y : (∑ y : Fin (n r) → Bool, ∑ v : Fin (k r) → Fin 8,
          if C.decoder y = v then (dmcExtend (n r) W (C.encoder v) y).toReal else 0) ≤
          ((2 ^ (n r) : ℕ) : ℝ) := by
        calc (∑ y : Fin (n r) → Bool, ∑ v : Fin (k r) → Fin 8,
              if C.decoder y = v then (dmcExtend (n r) W (C.encoder v) y).toReal else 0)
            ≤ ∑ _y : Fin (n r) → Bool, (1 : ℝ) := by
              refine Finset.sum_le_sum fun y _ ↦ ?_
              simp_rw [@eq_comm _ (C.decoder y)]
              rw [Finset.sum_ite_eq' Finset.univ (C.decoder y)]
              simp only [Finset.mem_univ, ↓reduceIte]
              exact ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)
          _ = ((2 ^ (n r) : ℕ) : ℝ) := by
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
                Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
      push_cast at hsum_y ⊢; linarith
    have hpow8 : (0 : ℝ) < ((8 ^ (k r) : ℕ) : ℝ) := by positivity
    have hle_r : 2 * ((2 ^ (n r) : ℕ) : ℝ) ≤ ((8 ^ (k r) : ℕ) : ℝ) := by
      exact_mod_cast (show 2 * 2 ^ (n r) ≤ 8 ^ (k r) by
        dsimp only [k, n]
        have h1 : 2 ^ (8 * (r + 1)) = 256 ^ (r + 1) := by rw [pow_mul]; norm_num
        have h2 : 8 ^ (4 * (r + 1)) = 4096 ^ (r + 1) := by rw [pow_mul]; norm_num
        rw [h1, h2, show (4096 : ℕ) = 16 * 256 by norm_num, mul_pow]
        exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) 16 |>.trans' (by decide)))
    have hdiv : ((2 ^ (n r) : ℕ) : ℝ) / ((8 ^ (k r) : ℕ) : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hpow8 (by norm_num)]; linarith
    calc (1 / 2 : ℝ) ≤ 1 - ((2 ^ (n r) : ℕ) : ℝ) / ((8 ^ (k r) : ℕ) : ℝ) := by linarith
      _ = ((8 ^ (k r) : ℕ) : ℝ)⁻¹ * (((8 ^ (k r) : ℕ) : ℝ) - ((2 ^ (n r) : ℕ) : ℝ)) := by
          field_simp [hpow8.ne']
      _ ≤ ((8 ^ (k r) : ℕ) : ℝ)⁻¹ * ∑ v : Fin (k r) → Fin 8, jsccCodewordErrProb W C v :=
          mul_le_mul_of_nonneg_left hsum_err (by positivity)
  have hex_eq : exPrime W (Q 0) 1 = Real.log 2 := by
    have hq : ∀ x : Bool × Fin 4, (Q 0 x).toReal = 1 / 8 := fun _ ↦ by
      simp [Q, PMF.uniformFintype_apply]
    refine le_antisymm ?_ ?_
    · rw [← EReal.coe_le_coe_iff, coe_exPrime_eq_iInf W (Q 0) zero_lt_one]
      refine (iInf_le _ (Q 0)).trans ?_
      have hsum_q : ∀ x : Bool × Fin 4, (∑ x' : Bool × Fin 4, (Q 0 x').toReal *
          (InformationTheory.bhattacharyyaCoeff W x x') ^ (1 / (1 : ℝ))) = 1 / 2 := fun x ↦ by
        simp_rw [show W = fun z : Bool × Fin 4 ↦ PMF.pure z.1 from rfl,
          bhattacharyya_pureFst, div_one, Real.rpow_one, hq, Fintype.sum_prod_type]
        cases x.1 <;> simp [Fintype.card_fin] <;> norm_num
      rw [exPrimeAux_of_pos W (Q 0) (Q 0) 1 (fun x _ ↦ by rw [hsum_q x]; norm_num),
        EReal.coe_le_coe_iff]
      have hval1 : -1 * ∑ x : Bool × Fin 4, (Q 0 x).toReal * Real.log (∑ x' : Bool × Fin 4,
          (Q 0 x').toReal * (InformationTheory.bhattacharyyaCoeff W x x') ^ (1 / (1 : ℝ))) =
          Real.log 2 := by
        simp_rw [hsum_q, hq, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
          Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, one_div,
          Real.log_inv]
        norm_num
      exact hval1.le
    · rw [← EReal.coe_le_coe_iff, coe_exPrime_eq_iInf W (Q 0) zero_lt_one]
      refine le_iInf fun Q' ↦ ?_; rw [exPrimeAux_def]; split_ifs with hpos
      · rw [EReal.coe_le_coe_iff]
        let q_fst : Bool → ℝ := fun b ↦ ∑ j : Fin 4, (Q' (b, j)).toReal
        have hsum_q : ∀ x : Bool × Fin 4, (∑ x' : Bool × Fin 4, (Q' x').toReal *
            (InformationTheory.bhattacharyyaCoeff W x x') ^ (1 / (1 : ℝ))) = q_fst x.1 :=
          fun x ↦ by
            simp_rw [show W = fun z : Bool × Fin 4 ↦ PMF.pure z.1 from rfl,
              bhattacharyya_pureFst, div_one, Real.rpow_one, Fintype.sum_prod_type,
              Fintype.sum_bool]
            cases x.1 <;> simp [q_fst]
        have hf_pos : 0 < q_fst false :=
          (hsum_q (false, 0)) ▸ hpos (false, 0) (by simp [Q])
        have ht_pos : 0 < q_fst true :=
          (hsum_q (true, 0)) ▸ hpos (true, 0) (by simp [Q])
        have hsum1 : q_fst false + q_fst true = 1 := by
          have h := Q'.sum_toReal_eq_one
          rw [Fintype.sum_prod_type, Fintype.sum_bool] at h
          simpa [q_fst, add_comm] using h
        have hlog_le := Real.log_le_log (mul_pos hf_pos ht_pos)
          (show q_fst false * q_fst true ≤ (1 / 2 : ℝ) ^ 2 by
            nlinarith [sq_nonneg (q_fst false - q_fst true), hsum1])
        rw [Real.log_mul hf_pos.ne' ht_pos.ne', one_div, inv_pow, Real.log_inv,
          Real.log_pow] at hlog_le
        push_cast at hlog_le; simp_rw [hsum_q]
        rw [Fintype.sum_prod_type, Fintype.sum_bool]
        simp_rw [hq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        linarith
      · exact le_top
  have hcs_eq : ∀ r, classSourceExp (part r) (hk r) 0 1 P_V =
      12 * ((r : ℝ) + 1) * Real.log 2 := fun r ↦ by
    rw [classSourceExp_def, show (part r).seqs (hk r) 0 = Finset.univ by
      ext v; simp [mem_classPartition_seqs_iff, part]]
    have hterm : ∀ v : Fin (k r) → Fin 8,
        (PMF.iidPMF (k r) P_V v).toReal ^ (1 / (1 + (1 : ℝ))) = (8 : ℝ) ^ (-(k r : ℝ) / 2) :=
      fun v ↦ by
        rw [hpv_unif, Nat.cast_pow, Nat.cast_ofNat, ← inv_pow,
          ← Real.rpow_natCast ((8 : ℝ)⁻¹) (k r), ← Real.rpow_mul (by norm_num),
          one_div, ← Real.rpow_neg_one (8 : ℝ), ← Real.rpow_mul (by norm_num)]
        congr 1; ring
    simp_rw [Finset.sum_congr rfl (fun v _ ↦ hterm v), Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin]
    rw [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (8 : ℝ) (k r),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 8),
      show (k r : ℝ) + (-(k r : ℝ) / 2) = (k r : ℝ) / 2 by ring,
      Real.log_rpow (by norm_num : (0 : ℝ) < 8),
      show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]
    have hkr_c : (k r : ℝ) = 4 * ((r : ℝ) + 1) := by dsimp only [k]; push_cast; ring
    rw [hkr_c]; push_cast; ring
  have hval : ∀ r, Real.exp (-((n r : ℕ) * exPrime W (Q 0) 1 -
      (1 / 2 : ℝ) * classSourceExp (part r) (hk r) 0 1 P_V)) =
      Real.exp (-(2 * ((r : ℝ) + 1) * Real.log 2)) := fun r ↦ by
    rw [hex_eq, hcs_eq r]; congr 1; dsimp only [n]; push_cast; ring
  refine ⟨hQ_mem, hcard_tc, hrate, hconverse, hval, ?_⟩
  rw [show (fun r ↦ Real.exp (-((n r : ℕ) * exPrime W (Q 0) 1 -
      (1 / 2 : ℝ) * classSourceExp (part r) (hk r) 0 1 P_V))) =
      fun r : ℕ ↦ Real.exp (-(2 * ((r : ℝ) + 1) * Real.log 2)) from funext hval]
  refine Real.tendsto_exp_atBot.comp (tendsto_atTop_atBot.2 fun b ↦ ?_)
  obtain ⟨N, hN⟩ := exists_nat_ge (-b / (2 * Real.log 2))
  exact ⟨N, fun r hr ↦ by
    have := (div_le_iff₀ (mul_pos two_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2)))).1
      (hN.trans (Nat.cast_le.2 hr))
    nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]⟩

end CorollaryEsAndErratum

/-! ### Dual Best Partition Achievability (`thm-dual-best-partition`, `eq-exp-dual`) -/

section DualBestPartition

/-- Explicit `m`-class partitioned achievability for **Theorem `thm-dual-best-partition`**
(`eq-exp-dual`): along any `(k r, n r)` with `n r → ∞` and `k r / n r → t > 0`, produces
codebooks `C r`, source-type partitions `part r`, and quantized codeword types `Q_r r c ∈
empTypes X (n r)` tracking `Q c` and achieving every real `E' < dualPartitionExp P_V W t Q`. -/
theorem thm_dual_best_partition_witness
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
      ∀ E' : ℝ, (E' : EReal) < dualPartitionExp P_V W t Q →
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
    (dualPartitionExp P_V W t Q) fun E' hE' ↦ by
    rw [dualPartitionExp_def, lt_iSup_iff] at hE'; obtain ⟨⟨lam, h1lam⟩, hlam⟩ := hE'
    rw [exPrimeOverline_eq_concaveHullIciOne W Q h1lam,
      concaveHullIciOne_eq_iSup_two_point (exPrimeFamily W Q) h1lam] at hlam
    have hlam_add := EReal.add_lt_add_right_coe hlam (t * sourceExpGallager lam P_V)
    rw [EReal.sub_add_cancel, ← EReal.coe_add, lt_iSup_iff] at hlam_add
    obtain ⟨⟨⟨⟨ρ₀, ρ₁⟩, θ⟩, h1ρ₀, hρ₀l, hlρ₁, hθ, hcomb⟩, hstrict⟩ := hlam_add
    rw [EReal.coe_lt_coe_iff] at hstrict
    have hex_max : ∀ ρ : ℝ, ∃ c : Fin m, exPrimeFamily W Q ρ = exPrime W (Q c) ρ := fun ρ ↦ by
      obtain ⟨c, _, hc⟩ := Finset.mem_image.1 (Finset.max'_mem _
        ((Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 hm)).image
          (fun c : Fin m ↦ exPrime W (Q c) ρ)))
      exact ⟨c, by rw [exPrimeFamily_def, dite_eq_left hm]; exact hc.symm⟩
    obtain ⟨c₀, hc₀⟩ := hex_max ρ₀; obtain ⟨c₁, hc₁⟩ := hex_max ρ₁
    rw [hc₀, hc₁] at hstrict
    let σ := twoClassThresholdPerm W (Q c₀) (Q c₁) ρ₀ ρ₁
    let f : Fin 2 → Fin m := fun b ↦ if σ b = 0 then c₀ else c₁
    have hf_eq : ∀ b : Fin 2, Q (f b) =
        (fun i : Fin 2 ↦ if i = 0 then Q c₀ else Q c₁) (σ b) := fun b ↦ by
      dsimp only [f]; split_ifs <;> rfl
    obtain ⟨C', hC'_supp, hC'_bound⟩ := two_class_threshold_step P_V W ht (Q c₀) (Q c₁)
      h1ρ₀ hρ₀l hlρ₁ hθ hcomb hk hn hn_top hrate (Q_r := fun r b ↦ Q_all (f b) r)
      (fun r b ↦ hQ_mem (f b) r) (fun r b ↦ by rw [← hf_eq b]; exact hQ_supp (f b) r)
      (fun b x ↦ by rw [← hf_eq b]; exact hQ_tend (f b) x)
    exact ⟨C', fun r ↦ ⟨⟨fun P ↦ f ((thresholdPartition V (k r) (n r) (hk r)
        (twoClassThresholdRate V W t (Q c₀) (Q c₁) ρ₀ ρ₁)).assign P)⟩,
      fun v ↦ hC'_supp r v⟩, hC'_bound E' (by linarith)⟩
  choose part hpart using hC_code
  exact ⟨C, part, fun r c ↦ Q_all c r, fun r c ↦ hQ_mem c r, fun r c ↦ hQ_supp c r, hQ_tend,
    hpart, hC_err⟩

/-- **Theorem `thm-dual-best-partition`** (`eq-exp-dual`): for `[Nonempty V] [Nonempty X]`,
`0 < t`, `0 < m`, and `Q : Fin m → PMF X`, `dualPartitionExp P_V W t Q` is achievable. -/
theorem thm_dual_best_partition
    {V X Y : Type*} [Fintype V] [Nonempty V] [Fintype X] [Nonempty X] [Fintype Y]
    (P_V : PMF V) (W : DiscreteChannel X Y) {t : ℝ} (ht : 0 < t)
    {m : ℕ} (hm : 0 < m) (Q : Fin m → PMF X) :
    IsAchievableJSCCExponent P_V W t (dualPartitionExp P_V W t Q) := by
  rw [isAchievableJSCCExponent_def]; intro k n hk hn hn_top hrate
  obtain ⟨C, _, _, _, _, _, _, hC⟩ :=
    thm_dual_best_partition_witness P_V W ht hm Q hk hn hn_top hrate
  exact ⟨C, hC⟩

end DualBestPartition

end Papers.arxiv_2507_03481

end
