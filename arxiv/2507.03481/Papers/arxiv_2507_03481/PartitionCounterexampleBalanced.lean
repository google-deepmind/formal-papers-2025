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

public import Papers.arxiv_2507_03481.PartitionCounterexampleModel

/-!
# Collision and Balanced-Rate Counterexample Subcases (`arXiv:2507.03481v3`)

Provides the deterministic `Sum.inl` collision lower bound, coordinate support lemmas, and
contradiction arguments for Subcases 1–4 of
`lem_partition_fixed_threshold_zero_bhatt_counterexample`:
* `R₀ > log 2` with `σ 0 = 1` (`balanced_subcases_contradiction`),
* `R₀ > log 2` with `σ 0 = 0` (`subcase2_contradiction`),
* `R₀ ≤ log 2` with `σ 1 = 1` (`balanced_subcases_contradiction`),
* `R₀ = log 2` with `σ 1 = 0` (`balanced_subcases_contradiction`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter Finset InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2507_03481

section CollisionAndRateHelpers

/-- Lower bound on `pcPV^(2m)(v)` for binary words of weight `c ≤ m`. -/
lemma iidPMF_pcPV_ge_balanced {m c : ℕ} (hk : 0 < 2 * m) (hc : c ≤ m)
    {v : Fin (2 * m) → Bool}
    (hv : v ∈ typeClassFin hk (empType hk (fun j : Fin (2 * m) ↦ decide (j.1 < c)))) :
    ((2 ^ (2 * m) : ℝ)⁻¹) * Real.exp (-(2 * m : ℝ) * pcDUnif) ≤
      (PMF.iidPMF (2 * m) pcPV v).toReal := by
  have hcm : c ≤ 2 * m := hc.trans (by omega)
  rw [toReal_iidPMF_pcPV hk hcm hv]
  have hsub : 2 * m - c = (m - c) + m := by omega
  have hpow_le : (1 / 1000 : ℝ) ^ (m - c) ≤ (999 / 1000 : ℝ) ^ (m - c) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hmid : (1 / 1000 : ℝ) ^ m * (999 / 1000 : ℝ) ^ m ≤
      (1 / 1000 : ℝ) ^ c * (999 / 1000 : ℝ) ^ (2 * m - c) := by
    rw [hsub, pow_add, ← mul_assoc,
      show (1 / 1000 : ℝ) ^ m = (1 / 1000 : ℝ) ^ c * (1 / 1000 : ℝ) ^ (m - c) by
        rw [← pow_add, Nat.add_sub_of_le hc]]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow_le (by positivity)) (by positivity)
  have hexp_eq : ((2 ^ (2 * m) : ℝ)⁻¹) * Real.exp (-(2 * m : ℝ) * pcDUnif) =
      (1 / 1000 : ℝ) ^ m * (999 / 1000 : ℝ) ^ m := by
    have h2 : ((2 ^ (2 * m) : ℝ)⁻¹) = Real.exp (-(2 * m : ℝ) * Real.log 2) := by
      rw [neg_mul, Real.exp_neg]; congr 1
      rw [show (2 : ℝ) * (m : ℝ) = ((2 * m : ℕ) : ℝ) by push_cast; ring,
        Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have hsum : 2 * Real.log 2 + 2 * pcDUnif = Real.log (1000000 / 999) := by
      rw [pcDUnif_def]
      rw [show 2 * Real.log 2 + 2 * ((1 / 2 : ℝ) * Real.log 500 +
          (1 / 2 : ℝ) * Real.log (500 / 999)) =
          Real.log (2 ^ 2) + Real.log 500 + Real.log (500 / 999) by
        rw [Real.log_pow]; norm_num; ring,
        ← Real.log_mul (by norm_num) (by norm_num),
        ← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    rw [h2, ← Real.exp_add]
    calc Real.exp (-(2 * m : ℝ) * Real.log 2 + -(2 * m : ℝ) * pcDUnif)
        = Real.exp ((m : ℝ) * (-(2 * Real.log 2 + 2 * pcDUnif))) := by
            congr 1; ring
      _ = Real.exp ((m : ℝ) * Real.log (999 / 1000000)) := by
            rw [hsum, show Real.log (999 / 1000000) = -Real.log (1000000 / 999) by
              rw [← Real.log_inv]; norm_num]
      _ = (999 / 1000000 : ℝ) ^ m := by
            rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      _ = (1 / 1000 : ℝ) ^ m * (999 / 1000 : ℝ) ^ m := by
            rw [← mul_pow]; norm_num
  exact hexp_eq ▸ hmid

/-- Any word in `typeClassFin hn Q₁` with `Q₁.support ⊆ (pcQ 1).support` takes values in
`Sum.inl`. -/
lemma support_inl_coord {n : ℕ} (hn : 0 < n) {Q₁ : PMF (Bool ⊕ (Fin 3 → Bool))}
    (hsupp : Q₁.support ⊆ (pcQ 1).support) {x : Fin n → Bool ⊕ (Fin 3 → Bool)}
    (hx : x ∈ typeClassFin hn Q₁) (l : Fin n) : ∃ b : Bool, x l = Sum.inl b := by
  rw [mem_typeClassFin_iff] at hx
  have hmem : x l ∈ Q₁.support := by
    rw [PMF.mem_support_iff, ← hx, empType_apply]
    simp only [ne_eq, ENNReal.div_eq_zero_iff, Nat.cast_eq_zero, Finset.card_eq_zero,
      ENNReal.natCast_ne_top, or_false]
    intro h0
    have hmem' := Finset.eq_empty_iff_forall_notMem.1 h0 l
    simp at hmem'
  have h1 := hsupp hmem
  rcases hx_eq : x l with b | u
  · exact ⟨b, rfl⟩
  · exfalso; rw [hx_eq] at h1; exact h1 (pcQ_one_inr u)

/-- Any word in `typeClassFin hn Q₀` with `Q₀.support ⊆ (pcQ 0).support` takes values in
`Sum.inr`. -/
lemma support_inr_coord {n : ℕ} (hn : 0 < n) {Q₀ : PMF (Bool ⊕ (Fin 3 → Bool))}
    (hsupp : Q₀.support ⊆ (pcQ 0).support) {x : Fin n → Bool ⊕ (Fin 3 → Bool)}
    (hx : x ∈ typeClassFin hn Q₀) (l : Fin n) : ∃ u : Fin 3 → Bool, x l = Sum.inr u := by
  rw [mem_typeClassFin_iff] at hx
  have hmem : x l ∈ Q₀.support := by
    rw [PMF.mem_support_iff, ← hx, empType_apply]
    simp only [ne_eq, ENNReal.div_eq_zero_iff, Nat.cast_eq_zero, Finset.card_eq_zero,
      ENNReal.natCast_ne_top, or_false]
    intro h0
    have hmem' := Finset.eq_empty_iff_forall_notMem.1 h0 l
    simp at hmem'
  have h1 := hsupp hmem
  rcases hx_eq : x l with b | u
  · exfalso; rw [hx_eq] at h1; exact h1 (pcQ_zero_inl b)
  · exact ⟨u, rfl⟩

/-- Deterministic pigeonhole collision lower bound when a source type class `S` of weight `c ≤ k`
is mapped into a noiseless `Sum.inl`-supported channel type class `T`. -/
lemma err_lower_bound_of_sum_inl_class {k n c : ℕ} (hk : 0 < k) (hn : 0 < n) (hc : c ≤ k)
    {Q₁ : PMF (Bool ⊕ (Fin 3 → Bool))} (hsupp : Q₁.support ⊆ (pcQ 1).support)
    (C : JSCCCode Bool (Bool ⊕ (Fin 3 → Bool)) (Bool ⊕ (Fin 3 → Option Bool)) k n)
    (hC : ∀ v ∈ typeClassFin hk (empType hk (fun j : Fin k ↦ decide (j.1 < c))),
      C.encoder v ∈ typeClassFin hn Q₁) :
    (((typeClassFin hk (empType hk (fun j : Fin k ↦ decide (j.1 < c)))).card : ℝ) -
      ((typeClassFin hn Q₁).card : ℝ)) *
      ((1 / 1000 : ℝ) ^ c * (999 / 1000 : ℝ) ^ (k - c)) ≤
      jsccAvgErrProb pcPV pcW C := by
  let S := typeClassFin hk (empType hk (fun j : Fin k ↦ decide (j.1 < c)))
  let T := typeClassFin hn Q₁
  let outOf : (Bool ⊕ (Fin 3 → Bool)) → (Bool ⊕ (Fin 3 → Option Bool))
    | Sum.inl b => Sum.inl b
    | Sum.inr _ => Sum.inl false
  let Good := S.filter fun v ↦ C.decoder (fun l ↦ outOf (C.encoder v l)) = v
  have hGood_le : Good.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn (fun v ↦ C.encoder v)
      (fun v hv ↦ Finset.mem_coe.2 (hC v (Finset.mem_filter.1 hv).1))
      fun v₁ hv₁ v₂ hv₂ heq ↦ ?_
    dsimp only at heq
    rw [← (Finset.mem_filter.1 hv₁).2, ← (Finset.mem_filter.1 hv₂).2, heq]
  have hcard_ge : ((S.card : ℝ) - (T.card : ℝ)) ≤ ((S \ Good).card : ℝ) := by
    have hsub_le : Good ⊆ S := Finset.filter_subset _ _
    rw [Finset.card_sdiff, Finset.inter_eq_left.2 hsub_le,
      Nat.cast_sub (Finset.card_le_card hsub_le)]
    have hle_r : (Good.card : ℝ) ≤ (T.card : ℝ) := Nat.cast_le.2 hGood_le
    linarith
  have herr_v : ∀ v ∈ S \ Good, (1 : ℝ) ≤ jsccCodewordErrProb pcW C v := fun v hv ↦ by
    have hvS : v ∈ S := (Finset.mem_sdiff.1 hv).1
    have hvG : v ∉ Good := (Finset.mem_sdiff.1 hv).2
    let y : Fin n → Bool ⊕ (Fin 3 → Option Bool) := fun l ↦ outOf (C.encoder v l)
    have hne : C.decoder y ≠ v := fun h ↦ hvG (Finset.mem_filter.2 ⟨hvS, h⟩)
    have hprob : (InformationTheory.dmcExtend n pcW (C.encoder v) y).toReal = 1 := by
      rw [InformationTheory.dmcExtend_apply, PMF.pi_apply]
      have hprod1 : ∏ l : Fin n, pcW (C.encoder v l) (y l) = 1 :=
        Finset.prod_eq_one fun l _ ↦ by
          obtain ⟨b, hb⟩ := support_inl_coord hn hsupp (hC v hvS) l
          simp [y, outOf, hb, pcW_inl_inl]
      rw [hprod1, ENNReal.toReal_one]
    rw [jsccCodewordErrProb_def]
    have hle := Finset.single_le_sum
      (f := fun y' : Fin n → Bool ⊕ (Fin 3 → Option Bool) ↦
        @ite ℝ (C.decoder y' = v) (Classical.propDecidable _) 0
          (InformationTheory.dmcExtend n pcW (C.encoder v) y').toReal)
      (fun _ _ ↦ by split_ifs <;> positivity) (Finset.mem_univ y)
    rwa [ite_eq_right hne, hprob] at hle
  rw [jsccAvgErrProb_def]
  have hsum_err : ((S \ Good).card : ℝ) *
      ((1 / 1000 : ℝ) ^ c * (999 / 1000 : ℝ) ^ (k - c)) =
      ∑ v ∈ S \ Good, (PMF.iidPMF k pcPV v).toReal * 1 := by
    have hterm : ∀ v ∈ S \ Good,
        (PMF.iidPMF k pcPV v).toReal * 1 =
          (1 / 1000 : ℝ) ^ c * (999 / 1000 : ℝ) ^ (k - c) := fun v hv ↦ by
      rw [toReal_iidPMF_pcPV hk hc (Finset.mem_sdiff.1 hv).1, mul_one]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  calc ((S.card : ℝ) - (T.card : ℝ)) * ((1 / 1000 : ℝ) ^ c * (999 / 1000 : ℝ) ^ (k - c))
      ≤ ((S \ Good).card : ℝ) * ((1 / 1000 : ℝ) ^ c * (999 / 1000 : ℝ) ^ (k - c)) :=
        mul_le_mul_of_nonneg_right hcard_ge (by positivity)
    _ = ∑ v ∈ S \ Good, (PMF.iidPMF k pcPV v).toReal * 1 := hsum_err
    _ ≤ ∑ v ∈ S \ Good, (PMF.iidPMF k pcPV v).toReal * jsccCodewordErrProb pcW C v :=
        Finset.sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left (herr_v v hv) ENNReal.toReal_nonneg
    _ ≤ ∑ v : Fin k → Bool, (PMF.iidPMF k pcPV v).toReal * jsccCodewordErrProb pcW C v :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ ↦ by
          refine mul_nonneg ENNReal.toReal_nonneg ?_
          rw [jsccCodewordErrProb_def]
          exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

end CollisionAndRateHelpers

section BalancedSequenceSubcases

/-- Channel blocklength sequence `4 * (r + 1)^2` for Subcases 1, 3, and 4. -/
def pcN (r : ℕ) : ℕ := 4 * (r + 1) ^ 2

/-- Source blocklength sequence `4 * (r + 1)^2 + 2 * (r + 1)` for Subcases 1, 3, and 4. -/
def pcK (r : ℕ) : ℕ := 4 * (r + 1) ^ 2 + 2 * (r + 1)

/-- Positivity of `pcN r`. -/
lemma pcN_pos (r : ℕ) : 0 < pcN r := by dsimp only [pcN]; positivity

/-- Positivity of `pcK r`. -/
lemma pcK_pos (r : ℕ) : 0 < pcK r := by dsimp only [pcK]; positivity

/-- Divergence `pcN r → ∞`. -/
lemma pcN_tendsto : Filter.Tendsto pcN Filter.atTop Filter.atTop :=
  tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun r hr ↦ by dsimp only [pcN]; nlinarith⟩

/-- Rate convergence `pcK r / pcN r → 1`. -/
lemma pcK_div_pcN_tendsto :
    Filter.Tendsto (fun r ↦ (pcK r : ℝ) / (pcN r : ℝ)) Filter.atTop (nhds 1) := by
  have h0 : Filter.Tendsto (fun r : ℕ ↦ (1 : ℝ) / (2 * ((r : ℝ) + 1))) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds).const_mul_atTop
        (by norm_num : (0 : ℝ) < 2))
  refine (by simpa using tendsto_const_nhds.add h0 :
    Filter.Tendsto (fun r : ℕ ↦ 1 + 1 / (2 * ((r : ℝ) + 1))) Filter.atTop (nhds 1)).congr
    fun r ↦ ?_
  have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  dsimp only [pcK, pcN]; push_cast; field_simp [hr1.ne']; ring

private lemma two_mul_pcK_add_one_mul_pow_le {r : ℕ} (hr : 3 ≤ r) :
    2 * (pcK r + 1) * 2 ^ (pcN r) ≤ 2 ^ (pcK r) := by
  have hbase : ∀ m : ℕ, 4 ≤ m → 2 * (4 * m ^ 2 + 2 * m + 1) ≤ 4 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      calc 2 * (4 * (m + 1) ^ 2 + 2 * (m + 1) + 1)
          ≤ 4 * (2 * (4 * m ^ 2 + 2 * m + 1)) := by nlinarith
        _ ≤ 4 * 4 ^ m := Nat.mul_le_mul_left 4 ih
        _ = 4 ^ (m + 1) := by rw [pow_succ']
  have h1 := hbase (r + 1) (by omega)
  have heq : 2 ^ (pcK r) = 4 ^ (r + 1) * 2 ^ (pcN r) := by
    dsimp only [pcK, pcN]
    rw [pow_add, mul_comm (2 ^ (4 * (r + 1) ^ 2)) _,
      show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]
  rw [heq]; exact Nat.mul_le_mul_right _ (by dsimp only [pcK]; omega)

private lemma mul_centralBinom_pcN_le {r : ℕ} :
    (2 * (r + 1)) * Nat.centralBinom (2 * (r + 1) ^ 2) ≤ 2 ^ (pcN r) := by
  have hsq : ((2 * (r + 1)) * Nat.centralBinom (2 * (r + 1) ^ 2)) ^ 2 ≤ (2 ^ (pcN r)) ^ 2 := by
    have h1 := sq_centralBinom_mul_le_pow (2 * (r + 1) ^ 2)
    have h2 : (2 * (r + 1)) ^ 2 ≤ 2 * (2 * (r + 1) ^ 2) + 1 := by nlinarith
    calc ((2 * (r + 1)) * Nat.centralBinom (2 * (r + 1) ^ 2)) ^ 2
        = (Nat.centralBinom (2 * (r + 1) ^ 2)) ^ 2 * (2 * (r + 1)) ^ 2 := by ring
      _ ≤ (Nat.centralBinom (2 * (r + 1) ^ 2)) ^ 2 * (2 * (2 * (r + 1) ^ 2) + 1) :=
          Nat.mul_le_mul_left _ h2
      _ ≤ 16 ^ (2 * (r + 1) ^ 2) := h1
      _ = (2 ^ (pcN r)) ^ 2 := by
          dsimp only [pcN]
          rw [show (16 : ℕ) = 2 ^ 4 by rfl, ← pow_mul, ← pow_mul]; congr 1; ring
  by_contra hlt; rw [not_le] at hlt
  exact absurd (Nat.pow_lt_pow_left hlt (by decide)) (not_lt.2 hsq)

private lemma balanced_inl_contradiction
    (Q_r : ℕ → Fin 2 → PMF (Bool ⊕ (Fin 3 → Bool)))
    (C : ∀ r, JSCCCode Bool (Bool ⊕ (Fin 3 → Bool)) (Bool ⊕ (Fin 3 → Option Bool)) (pcK r) (pcN r))
    (hC_ach : ∀ E' : ℝ, (E' : EReal) < dualPartitionExp pcPV pcW 1 pcQ →
      ∀ᶠ r in Filter.atTop, jsccAvgErrProb pcPV pcW (C r) ≤ Real.exp (-(pcN r : ℝ) * E'))
    (h_ev : ∀ᶠ r in Filter.atTop, ∃ (c_src : ℕ) (c_cls : Fin 2),
      c_src ≤ pcK r / 2 ∧
      (Q_r r c_cls).support ⊆ (pcQ 1).support ∧
      (∀ v ∈ typeClassFin (pcK_pos r)
          (empType (pcK_pos r) (fun j : Fin (pcK r) ↦ decide (j.1 < c_src))),
        (C r).encoder v ∈ typeClassFin (pcN_pos r) (Q_r r c_cls)) ∧
      (1 / 8 : ℝ) * (2 : ℝ) ^ (pcN r) ≤
        ((typeClassFin (pcK_pos r)
          (empType (pcK_pos r) (fun j : Fin (pcK r) ↦ decide (j.1 < c_src)))).card : ℝ) -
        ((typeClassFin (pcN_pos r) (Q_r r c_cls)).card : ℝ)) : False := by
  let E' : ℝ := (pcDUnif + pcETrue) / 2
  have hE'_lt : E' < pcETrue := by
    dsimp only [E']; rw [pcETrue_def]; linarith [Real.log_pos (by norm_num : (1 : ℝ) < 32 / 27)]
  have hD_lt_E' : pcDUnif < E' := by
    dsimp only [E']; rw [pcETrue_def]; linarith [Real.log_pos (by norm_num : (1 : ℝ) < 32 / 27)]
  have hach := hC_ach E' ((EReal.coe_lt_coe_iff.2 hE'_lt).trans_le dualPartitionExp_pc_ge)
  have hbd_ev : ∀ᶠ r in Filter.atTop,
      E' ≤ Real.log 8 / (pcN r : ℝ) +
        (2 * ((r : ℝ) + 1) / (pcN r : ℝ)) * Real.log 2 +
        ((pcK r : ℝ) / (pcN r : ℝ)) * pcDUnif := by
    filter_upwards [hach, h_ev] with r hach_r ⟨c_src, c_cls, hcle, hsupp, henc, hdiff⟩
    let m := 2 * (r + 1) ^ 2 + (r + 1)
    have hkeq : pcK r = 2 * m := by dsimp only [pcK, m]; ring
    have hc_le : c_src ≤ pcK r := hcle.trans (Nat.div_le_self _ _)
    have hlb := err_lower_bound_of_sum_inl_class (pcK_pos r) (pcN_pos r) hc_le hsupp (C r) henc
    have h1 : ((1 / 8 : ℝ) * (2 : ℝ) ^ (pcN r)) *
        ((1 / 1000 : ℝ) ^ c_src * (999 / 1000 : ℝ) ^ (pcK r - c_src)) ≤
        jsccAvgErrProb pcPV pcW (C r) :=
      (mul_le_mul_of_nonneg_right hdiff (by positivity)).trans hlb
    have hk2 : 0 < 2 * m := hkeq ▸ pcK_pos r
    have hc_m : c_src ≤ m := by omega
    have hweight : ((2 ^ (pcK r) : ℝ)⁻¹) * Real.exp (-(pcK r : ℝ) * pcDUnif) ≤
        (1 / 1000 : ℝ) ^ c_src * (999 / 1000 : ℝ) ^ (pcK r - c_src) := by
      have hv_in : (fun j : Fin (2 * m) ↦ decide (j.1 < c_src)) ∈
          typeClassFin hk2 (empType hk2 (fun j : Fin (2 * m) ↦ decide (j.1 < c_src))) :=
        (mem_typeClassFin_iff hk2 _ _).2 rfl
      have hge := iidPMF_pcPV_ge_balanced hk2 hc_m hv_in
      rw [toReal_iidPMF_pcPV hk2 (hc_m.trans (by omega)) hv_in] at hge
      have hcast : (2 * m : ℝ) = (pcK r : ℝ) := by rw [hkeq, Nat.cast_mul, Nat.cast_ofNat]
      rwa [← hkeq, hcast] at hge
    have h2 : (1 / 8 : ℝ) * (2 : ℝ) ^ (pcN r) *
        (((2 ^ (pcK r) : ℝ)⁻¹) * Real.exp (-(pcK r : ℝ) * pcDUnif)) ≤
        Real.exp (-(pcN r : ℝ) * E') := by
      calc (1 / 8 : ℝ) * (2 : ℝ) ^ (pcN r) *
            (((2 ^ (pcK r) : ℝ)⁻¹) * Real.exp (-(pcK r : ℝ) * pcDUnif))
          ≤ ((1 / 8 : ℝ) * (2 : ℝ) ^ (pcN r)) *
              ((1 / 1000 : ℝ) ^ c_src * (999 / 1000 : ℝ) ^ (pcK r - c_src)) :=
            mul_le_mul_of_nonneg_left hweight (by positivity)
        _ ≤ jsccAvgErrProb pcPV pcW (C r) := h1
        _ ≤ Real.exp (-(pcN r : ℝ) * E') := hach_r
    have hexp_lhs : (1 / 8 : ℝ) * (2 : ℝ) ^ (pcN r) *
        (((2 ^ (pcK r) : ℝ)⁻¹) * Real.exp (-(pcK r : ℝ) * pcDUnif)) =
        Real.exp (-Real.log 8 - (2 * ((r : ℝ) + 1)) * Real.log 2 - (pcK r : ℝ) * pcDUnif) := by
      have h8 : (1 / 8 : ℝ) = Real.exp (-Real.log 8) := by
        rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
      have h2pow : (2 : ℝ) ^ (pcN r) * (2 ^ (pcK r) : ℝ)⁻¹ =
          Real.exp (-(2 * ((r : ℝ) + 1)) * Real.log 2) := by
        have hkeq2 : pcK r = pcN r + 2 * (r + 1) := rfl
        rw [hkeq2, pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul,
          neg_mul, Real.exp_neg, inv_inj,
          show (2 * ((r : ℝ) + 1)) = ((2 * (r + 1) : ℕ) : ℝ) by push_cast; ring,
          Real.exp_nat_mul, Real.exp_log (by norm_num)]
      rw [h8, mul_assoc _ _ ((2 ^ (pcK r) : ℝ)⁻¹ * _), ← mul_assoc ((2 : ℝ) ^ (pcN r)),
        h2pow, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [hexp_lhs, Real.exp_le_exp] at h2
    have hn_pos : (0 : ℝ) < (pcN r : ℝ) := Nat.cast_pos.2 (pcN_pos r)
    rw [← mul_le_mul_iff_of_pos_left hn_pos]
    calc (pcN r : ℝ) * E'
        ≤ Real.log 8 + (2 * ((r : ℝ) + 1)) * Real.log 2 + (pcK r : ℝ) * pcDUnif := by linarith
      _ = (pcN r : ℝ) * (Real.log 8 / (pcN r : ℝ) +
            (2 * ((r : ℝ) + 1) / (pcN r : ℝ)) * Real.log 2 +
            ((pcK r : ℝ) / (pcN r : ℝ)) * pcDUnif) := by field_simp [hn_pos.ne']
  have h1 : Filter.Tendsto (fun r : ℕ ↦ Real.log 8 / (pcN r : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop (R := ℝ)).comp pcN_tendsto)
  have h2 : Filter.Tendsto (fun r : ℕ ↦ 2 * ((r : ℝ) + 1) / (pcN r : ℝ)) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun r : ℕ ↦ (1 : ℝ) / (2 * ((r : ℝ) + 1))) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds).const_mul_atTop
          (by norm_num : (0 : ℝ) < 2))
    refine h0.congr fun r ↦ ?_
    have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    dsimp only [pcN]; push_cast; field_simp [hr1.ne']; ring
  have hlim : Filter.Tendsto (fun r : ℕ ↦ Real.log 8 / (pcN r : ℝ) +
      (2 * ((r : ℝ) + 1) / (pcN r : ℝ)) * Real.log 2 +
      ((pcK r : ℝ) / (pcN r : ℝ)) * pcDUnif) Filter.atTop (nhds pcDUnif) := by
    simpa using ((h1.add (h2.mul_const (Real.log 2))).add (pcK_div_pcN_tendsto.mul_const pcDUnif))
  have hlt_ev := hlim.eventually (gt_mem_nhds hD_lt_E')
  obtain ⟨r, hr1, hr2⟩ := (hbd_ev.and hlt_ev).exists
  linarith

/-- Contradiction for Subcases 1 (`log 2 < R₀`, `σ 0 = 1`), 3 (`R₀ ≤ log 2`, `σ 1 = 1`), and
4 (`R₀ = log 2`, `σ 1 = 0`). -/
lemma balanced_subcases_contradiction
    (σ : Equiv.Perm (Fin 2)) {R₀ : ℝ}
    (hcase : (Real.log 2 < R₀ ∧ σ 0 = 1) ∨ (R₀ ≤ Real.log 2 ∧ σ 1 = 1) ∨
      (R₀ = Real.log 2 ∧ σ 1 = 0))
    (Q_r : ℕ → Fin 2 → PMF (Bool ⊕ (Fin 3 → Bool)))
    (C : ∀ r, JSCCCode Bool (Bool ⊕ (Fin 3 → Bool)) (Bool ⊕ (Fin 3 → Option Bool)) (pcK r) (pcN r))
    (hQ_mem : ∀ r c, Q_r r c ∈ empTypes (Bool ⊕ (Fin 3 → Bool)) (pcN r))
    (hQ_supp : ∀ r c, (Q_r r c).support ⊆ (pcQ (σ c)).support)
    (hC_enc : ∀ r v, (C r).encoder v ∈
      typeClassFin (pcN_pos r)
        (Q_r r ((thresholdPartition Bool (pcK r) (pcN r) (pcK_pos r) R₀).assign
          (empType (pcK_pos r) v))))
    (hC_ach : ∀ E' : ℝ, (E' : EReal) < dualPartitionExp pcPV pcW 1 pcQ →
      ∀ᶠ r in Filter.atTop, jsccAvgErrProb pcPV pcW (C r) ≤ Real.exp (-(pcN r : ℝ) * E')) :
    False := by
  have hT_ub : ∀ r c, σ c = 1 → (typeClassFin (pcN_pos r) (Q_r r c)).card ≤ 2 ^ (pcN r) ∧
      (typeClassFin (pcN_pos r) (Q_r r c)).card ≤ Nat.centralBinom (2 * (r + 1) ^ 2) := by
    intro r c hc
    have heven : pcN r % 2 = 0 := by dsimp only [pcN]; omega
    have hsub : (Q_r r c).support ⊆ (pcQ 1).support := by simpa [hc] using hQ_supp r c
    have hbd := card_typeClassFin_le_of_support_inl (pcN_pos r) heven (hQ_mem r c) hsub
    have hdiv : pcN r / 2 = 2 * (r + 1) ^ 2 := by dsimp only [pcN]; omega
    rw [hdiv] at hbd; exact ⟨hbd.2, hbd.1⟩
  refine balanced_inl_contradiction Q_r C hC_ach ?_
  rcases hcase with ⟨hgt, hσ0⟩ | ⟨hle, hσ1⟩ | ⟨heq, hσ1⟩
  · have hrate_lt : ∀ᶠ r in Filter.atTop,
        ((pcK r : ℝ) / (pcN r : ℝ)) * Real.log 2 ≤ R₀ :=
      (pcK_div_pcN_tendsto.mul_const (Real.log 2)).eventually
        (ge_mem_nhds (by simpa using hgt : 1 * Real.log 2 < R₀))
    filter_upwards [hrate_lt, Filter.eventually_ge_atTop 3] with r hrate_r hr3
    let c_src := pcK r / 2
    let P_u := empType (pcK_pos r) (fun j : Fin (pcK r) ↦ decide (j.1 < c_src))
    have hS_eq : (typeClassFin (pcK_pos r) P_u).card = Nat.choose (pcK r) c_src :=
      card_typeClassFin_bool_empType (pcK_pos r) (Nat.div_le_self _ _)
    have hS_le : ((typeClassFin (pcK_pos r) P_u).card : ℝ) ≤ Real.exp ((pcN r : ℝ) * R₀) := by
      have hc1 : (typeClassFin (pcK_pos r) P_u).card ≤ 2 ^ (pcK r) := by
        rw [hS_eq]; have hhalf : pcK r = 2 * c_src := by dsimp only [c_src, pcK]; omega
        conv_lhs => rw [hhalf]
        exact (Nat.centralBinom_le_four_pow _).trans_eq (by
          rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul, ← hhalf])
      have hc2 : ((2 ^ (pcK r) : ℕ) : ℝ) ≤ Real.exp ((pcN r : ℝ) * R₀) := by
        rw [Nat.cast_pow, Nat.cast_ofNat,
          show (2 : ℝ) = Real.exp (Real.log 2) by rw [Real.exp_log (by norm_num)],
          ← Real.exp_nat_mul, Real.exp_le_exp]
        have hn_pos : (0 : ℝ) < (pcN r : ℝ) := Nat.cast_pos.2 (pcN_pos r)
        have hmul := mul_le_mul_of_nonneg_left hrate_r hn_pos.le
        have heq : (pcN r : ℝ) * ((pcK r : ℝ) / (pcN r : ℝ) * Real.log 2) =
            (pcK r : ℝ) * Real.log 2 := by field_simp [hn_pos.ne']
        linarith
      exact (Nat.cast_le.2 hc1).trans hc2
    have hassign : (thresholdPartition Bool (pcK r) (pcN r) (pcK_pos r) R₀).assign P_u = 0 :=
      (thresholdPartition_assign_zero_iff Bool (pcK r) (pcN r) (pcK_pos r) R₀ P_u).2 hS_le
    have hS_lb : 2 * 2 ^ (pcN r) ≤ (typeClassFin (pcK_pos r) P_u).card := by
      have hmid := two_pow_le_mul_centralBinom c_src
      have hhalf : 2 * c_src = pcK r := by dsimp only [c_src, pcK]; omega
      rw [hhalf] at hmid
      have h1 := (two_mul_pcK_add_one_mul_pow_le hr3).trans hmid
      rw [Nat.centralBinom_eq_two_mul_choose, hhalf, ← hS_eq] at h1
      exact Nat.le_of_mul_le_mul_left (by nlinarith : (pcK r + 1) * (2 * 2 ^ (pcN r)) ≤
        (pcK r + 1) * (typeClassFin (pcK_pos r) P_u).card) (by positivity)
    have hT_le := (hT_ub r 0 hσ0).1
    refine ⟨c_src, 0, le_rfl, by simpa [hσ0] using hQ_supp r 0, fun v hv ↦ ?_, ?_⟩
    · have hv' : empType (pcK_pos r) v = P_u := (mem_typeClassFin_iff (pcK_pos r) P_u v).1 hv
      simpa [hv', hassign] using hC_enc r v
    · have h1 : (2 : ℝ) * (2 ^ (pcN r) : ℝ) ≤ ((typeClassFin (pcK_pos r) P_u).card : ℝ) := by
        exact_mod_cast hS_lb
      have h2 : ((typeClassFin (pcN_pos r) (Q_r r 0)).card : ℝ) ≤ (2 ^ (pcN r) : ℝ) := by
        exact_mod_cast hT_le
      linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (pcN r) by positivity]
  · filter_upwards [Filter.eventually_ge_atTop 3] with r hr3
    let c_src := pcK r / 2
    let P_u := empType (pcK_pos r) (fun j : Fin (pcK r) ↦ decide (j.1 < c_src))
    have hS_eq : (typeClassFin (pcK_pos r) P_u).card = Nat.choose (pcK r) c_src :=
      card_typeClassFin_bool_empType (pcK_pos r) (Nat.div_le_self _ _)
    have hS_lb : 2 * 2 ^ (pcN r) ≤ (typeClassFin (pcK_pos r) P_u).card := by
      have hmid := two_pow_le_mul_centralBinom c_src
      have hhalf : 2 * c_src = pcK r := by dsimp only [c_src, pcK]; omega
      rw [hhalf] at hmid
      have h1 := (two_mul_pcK_add_one_mul_pow_le hr3).trans hmid
      rw [Nat.centralBinom_eq_two_mul_choose, hhalf, ← hS_eq] at h1
      exact Nat.le_of_mul_le_mul_left (by nlinarith : (pcK r + 1) * (2 * 2 ^ (pcN r)) ≤
        (pcK r + 1) * (typeClassFin (pcK_pos r) P_u).card) (by positivity)
    have hS_gt : Real.exp ((pcN r : ℝ) * R₀) < ((typeClassFin (pcK_pos r) P_u).card : ℝ) := by
      have hexp_le : Real.exp ((pcN r : ℝ) * R₀) ≤ (2 : ℝ) ^ (pcN r) := by
        rw [show (2 : ℝ) ^ (pcN r) = Real.exp ((pcN r : ℝ) * Real.log 2) by
          rw [Real.exp_nat_mul, Real.exp_log (by norm_num)], Real.exp_le_exp]
        exact mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (pcN r) := by positivity
      have hS_real : (2 : ℝ) * (2 : ℝ) ^ (pcN r) ≤ ((typeClassFin (pcK_pos r) P_u).card : ℝ) := by
        exact_mod_cast hS_lb
      linarith
    have hassign : (thresholdPartition Bool (pcK r) (pcN r) (pcK_pos r) R₀).assign P_u = 1 :=
      (thresholdPartition_assign_one_iff Bool (pcK r) (pcN r) (pcK_pos r) R₀ P_u).2 hS_gt
    have hT_le := (hT_ub r 1 hσ1).1
    refine ⟨c_src, 1, le_rfl, by simpa [hσ1] using hQ_supp r 1, fun v hv ↦ ?_, ?_⟩
    · have hv' : empType (pcK_pos r) v = P_u := (mem_typeClassFin_iff (pcK_pos r) P_u v).1 hv
      simpa [hv', hassign] using hC_enc r v
    · have h1 : (2 : ℝ) * (2 ^ (pcN r) : ℝ) ≤ ((typeClassFin (pcK_pos r) P_u).card : ℝ) := by
        exact_mod_cast hS_lb
      have h2 : ((typeClassFin (pcN_pos r) (Q_r r 1)).card : ℝ) ≤ (2 ^ (pcN r) : ℝ) := by
        exact_mod_cast hT_le
      linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (pcN r) by positivity]
  · have hσ0 : σ 0 = 1 := by
      by_contra h
      have h0 : σ 0 = 0 := Fin.ext (by
        have hlt := (σ 0).2
        have hne : (σ 0).1 ≠ 1 := fun h1 ↦ h (Fin.ext h1)
        omega)
      exact Fin.zero_ne_one (σ.injective (h0.trans hσ1.symm))
    filter_upwards [Filter.eventually_ge_atTop 3] with r hr3
    let m := pcK r / 2
    have hm_eq : 2 * m = pcK r := by dsimp only [m, pcK]; omega
    have hm_gt : 2 ^ (pcN r) < Nat.choose (pcK r) m := by
      have hmid := two_pow_le_mul_centralBinom m
      rw [hm_eq, Nat.centralBinom_eq_two_mul_choose, hm_eq] at hmid
      have h1 := (two_mul_pcK_add_one_mul_pow_le hr3).trans hmid
      have h2 : 2 * 2 ^ (pcN r) ≤ Nat.choose (pcK r) m :=
        Nat.le_of_mul_le_mul_left (by nlinarith : (pcK r + 1) * (2 * 2 ^ (pcN r)) ≤
          (pcK r + 1) * Nat.choose (pcK r) m) (by positivity)
      have hpos : 0 < 2 ^ (pcN r) := pow_pos (by decide) _
      omega
    have hex : ∃ x : ℕ, 2 ^ (pcN r) < Nat.choose (pcK r) x := ⟨m, hm_gt⟩
    classical
    let j₀ := Nat.find hex
    have hj₀_gt : 2 ^ (pcN r) < Nat.choose (pcK r) j₀ := Nat.find_spec hex
    have hj₀_le_m : j₀ ≤ m := Nat.find_min' hex hm_gt
    have hj₀_pos : 0 < j₀ := by
      by_contra h0; rw [not_lt, Nat.le_zero] at h0
      rw [h0, Nat.choose_zero_right] at hj₀_gt
      have : 1 ≤ 2 ^ (pcN r) := Nat.one_le_pow _ _ (by decide)
      omega
    let j := j₀ - 1
    have hj_lt_m : j < m := by omega
    have hj_le_2p : Nat.choose (pcK r) j ≤ 2 ^ (pcN r) :=
      not_lt.1 (Nat.find_min hex (Nat.sub_lt hj₀_pos zero_lt_one))
    have hfive_lt : pcK r < 5 * j₀ := by
      by_contra hle; rw [not_lt] at hle
      have hc := choose_five_mul_lt (pcK_pos r) hle
      have h4k5n : 4 * pcK r ≤ pcN r * 5 := by dsimp only [pcK, pcN]; nlinarith
      have h2pow : 2 ^ (4 * pcK r) ≤ (2 ^ (pcN r)) ^ 5 := by
        rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) h4k5n
      have hpow5 : (2 ^ (pcN r)) ^ 5 < (Nat.choose (pcK r) j₀) ^ 5 :=
        Nat.pow_lt_pow_left hj₀_gt (by decide)
      omega
    have hj_lb : 2 ^ (pcN r) < 4 * Nat.choose (pcK r) j := by
      have hpas := Nat.choose_succ_right_eq (pcK r) j
      rw [show j + 1 = j₀ by omega] at hpas
      have hkm : pcK r - j ≤ 4 * j₀ := by omega
      have hmul : j₀ * Nat.choose (pcK r) j₀ ≤ j₀ * (4 * Nat.choose (pcK r) j) := by
        calc j₀ * Nat.choose (pcK r) j₀ = Nat.choose (pcK r) j * (pcK r - j) := by
              rw [mul_comm, hpas]
          _ ≤ Nat.choose (pcK r) j * (4 * j₀) := Nat.mul_le_mul_left _ hkm
          _ = j₀ * (4 * Nat.choose (pcK r) j) := by ring
      exact hj₀_gt.trans_le (Nat.le_of_mul_le_mul_left hmul hj₀_pos)
    let P_j := empType (pcK_pos r) (fun i : Fin (pcK r) ↦ decide (i.1 < j))
    have hS_eq : (typeClassFin (pcK_pos r) P_j).card = Nat.choose (pcK r) j :=
      card_typeClassFin_bool_empType (pcK_pos r) (hj_lt_m.le.trans (Nat.div_le_self _ _))
    have hS_le : ((typeClassFin (pcK_pos r) P_j).card : ℝ) ≤ Real.exp ((pcN r : ℝ) * R₀) := by
      have hexp : Real.exp ((pcN r : ℝ) * Real.log 2) = (2 : ℝ) ^ (pcN r) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      rw [heq, hexp, hS_eq]
      exact_mod_cast hj_le_2p
    have hassign : (thresholdPartition Bool (pcK r) (pcN r) (pcK_pos r) R₀).assign P_j = 0 :=
      (thresholdPartition_assign_zero_iff Bool (pcK r) (pcN r) (pcK_pos r) R₀ P_j).2 hS_le
    have hT_le : 8 * (typeClassFin (pcN_pos r) (Q_r r 0)).card ≤ 2 ^ (pcN r) := by
      have hcb := (hT_ub r 0 hσ0).2
      have h1 := (Nat.mul_le_mul_left (2 * (r + 1)) hcb).trans mul_centralBinom_pcN_le
      have h8 : 8 ≤ 2 * (r + 1) := by omega
      exact (Nat.mul_le_mul_right _ h8).trans h1
    refine ⟨j, 0, hj_lt_m.le, by simpa [hσ0] using hQ_supp r 0, fun v hv ↦ ?_, ?_⟩
    · have hv' : empType (pcK_pos r) v = P_j := (mem_typeClassFin_iff (pcK_pos r) P_j v).1 hv
      simpa [hv', hassign] using hC_enc r v
    · have h1 : (2 ^ (pcN r) : ℝ) < 4 * ((typeClassFin (pcK_pos r) P_j).card : ℝ) := by
        rw [hS_eq]; exact_mod_cast hj_lb
      have h2 : 8 * ((typeClassFin (pcN_pos r) (Q_r r 0)).card : ℝ) ≤ (2 ^ (pcN r) : ℝ) := by
        exact_mod_cast hT_le
      linarith

end BalancedSequenceSubcases

section Subcase2

private lemma log_8000_div_999_lt_pcDUnif : Real.log (8000 / 999) < pcDUnif := by
  have h1 : (8000 / 999 : ℝ) ^ 2 < 500 * (500 / 999) := by norm_num
  have hlog := Real.log_lt_log (by positivity) h1
  rw [Real.log_pow, Real.log_mul (by norm_num) (by norm_num)] at hlog
  rw [pcDUnif_def]; push_cast at hlog; linarith

/-- Contradiction for Subcase 2 (`log 2 < R₀` and `σ 0 = 0`) using weight-1 source words on the
all-erasure channel output vector. -/
lemma subcase2_contradiction
    {R₀ : ℝ} (hgt : Real.log 2 < R₀) (σ : Equiv.Perm (Fin 2)) (hσ0 : σ 0 = 0)
    (Q_r : ℕ → Fin 2 → PMF (Bool ⊕ (Fin 3 → Bool)))
    (C : ∀ r, JSCCCode Bool (Bool ⊕ (Fin 3 → Bool)) (Bool ⊕ (Fin 3 → Option Bool)) (r + 1) (r + 1))
    (hQ_supp : ∀ r c, (Q_r r c).support ⊆ (pcQ (σ c)).support)
    (hC_enc : ∀ r v, (C r).encoder v ∈
      typeClassFin (Nat.succ_pos r)
        (Q_r r ((thresholdPartition Bool (r + 1) (r + 1) (Nat.succ_pos r) R₀).assign
          (empType (Nat.succ_pos r) v))))
    (hC_ach : ∀ E' : ℝ, (E' : EReal) < dualPartitionExp pcPV pcW 1 pcQ →
      ∀ᶠ r in Filter.atTop,
        jsccAvgErrProb pcPV pcW (C r) ≤ Real.exp (-((r + 1 : ℕ) : ℝ) * E')) : False := by
  let E' : ℝ := (Real.log (8000 / 999) + pcETrue) / 2
  have hlt1 : Real.log (8000 / 999) < E' := by
    dsimp only [E']; rw [pcETrue_def]
    linarith [log_8000_div_999_lt_pcDUnif, Real.log_pos (by norm_num : (1 : ℝ) < 32 / 27)]
  have hlt2 : E' < pcETrue := by
    dsimp only [E']; rw [pcETrue_def]
    linarith [log_8000_div_999_lt_pcDUnif, Real.log_pos (by norm_num : (1 : ℝ) < 32 / 27)]
  have hach := hC_ach E' ((EReal.coe_lt_coe_iff.2 hlt2).trans_le dualPartitionExp_pc_ge)
  obtain ⟨r, hach_r, hr_big⟩ := (hach.and (Filter.eventually_ge_atTop 8000)).exists
  have hk : 0 < r + 1 := Nat.succ_pos r
  let P_r := empType hk (fun j : Fin (r + 1) ↦ decide (j.1 < 1))
  let S := typeClassFin hk P_r
  have hS_eq : S.card = r + 1 := by
    rw [card_typeClassFin_bool_empType hk (by omega), Nat.choose_one_right]
  have hS_le : (S.card : ℝ) ≤ Real.exp (((r + 1 : ℕ) : ℝ) * R₀) := by
    have hnat : r + 1 ≤ 2 ^ (r + 1) := (Nat.lt_two_pow_self (n := r + 1)).le
    have h2 : ((2 ^ (r + 1) : ℕ) : ℝ) ≤ Real.exp (((r + 1 : ℕ) : ℝ) * R₀) := by
      rw [Nat.cast_pow, Nat.cast_ofNat,
        show (2 : ℝ) = Real.exp (Real.log 2) by rw [Real.exp_log (by norm_num)],
        ← Real.exp_nat_mul, Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_left hgt.le (Nat.cast_nonneg (r + 1))
    rw [hS_eq]; exact (Nat.cast_le.2 hnat).trans h2
  have hassign : (thresholdPartition Bool (r + 1) (r + 1) hk R₀).assign P_r = 0 :=
    (thresholdPartition_assign_zero_iff Bool (r + 1) (r + 1) hk R₀ P_r).2 hS_le
  let y₀ : Fin (r + 1) → Bool ⊕ (Fin 3 → Option Bool) := fun _ ↦ Sum.inr (fun _ ↦ none)
  let S_err := S.erase ((C r).decoder y₀)
  have hSerr_card : r ≤ S_err.card := by
    have h1 := Finset.pred_card_le_card_erase (s := S) (a := (C r).decoder y₀)
    dsimp only [S_err]; rw [hS_eq] at h1; omega
  have herr_v : ∀ v ∈ S_err, (1 / 8 : ℝ) ^ (r + 1) ≤ jsccCodewordErrProb pcW (C r) v :=
    fun v hv ↦ by
      have hvS : v ∈ S := Finset.mem_of_mem_erase hv
      have hne : (C r).decoder y₀ ≠ v := (Finset.mem_erase.1 hv).1.symm
      have hv_eq : empType hk v = P_r := (mem_typeClassFin_iff hk P_r v).1 hvS
      have hC_v := hC_enc r v; rw [hv_eq, hassign] at hC_v
      have hprob : (InformationTheory.dmcExtend (r + 1) pcW ((C r).encoder v) y₀).toReal =
          (1 / 8 : ℝ) ^ (r + 1) := by
        rw [InformationTheory.dmcExtend_apply, PMF.pi_apply]
        have hfac : ∀ l : Fin (r + 1), pcW ((C r).encoder v l) (y₀ l) = (8 : ℝ≥0∞)⁻¹ := fun l ↦ by
          obtain ⟨u, hu⟩ := support_inr_coord hk (by simpa [hσ0] using hQ_supp r 0) hC_v l
          rw [hu]; dsimp only [y₀]; rw [pcW_inr_inr, ite_eq_left (fun _ ↦ Or.inl rfl)]
        simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]
      rw [jsccCodewordErrProb_def]
      have hle := Finset.single_le_sum
        (f := fun y' : Fin (r + 1) → Bool ⊕ (Fin 3 → Option Bool) ↦
          @ite ℝ ((C r).decoder y' = v) (Classical.propDecidable _) 0
            (InformationTheory.dmcExtend (r + 1) pcW ((C r).encoder v) y').toReal)
        (fun _ _ ↦ by split_ifs <;> positivity) (Finset.mem_univ y₀)
      rwa [ite_eq_right hne, hprob] at hle
  have hsum_err : (S_err.card : ℝ) *
      ((1 / 1000 : ℝ) * (999 / 1000 : ℝ) ^ r * (1 / 8 : ℝ) ^ (r + 1)) =
      ∑ v ∈ S_err, (PMF.iidPMF (r + 1) pcPV v).toReal * (1 / 8 : ℝ) ^ (r + 1) := by
    have hterm : ∀ v ∈ S_err, (PMF.iidPMF (r + 1) pcPV v).toReal * (1 / 8 : ℝ) ^ (r + 1) =
        (1 / 1000 : ℝ) * (999 / 1000 : ℝ) ^ r * (1 / 8 : ℝ) ^ (r + 1) := fun v hv ↦ by
      rw [toReal_iidPMF_pcPV hk (by omega) (Finset.mem_of_mem_erase hv), pow_one,
        Nat.add_sub_cancel]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hlb : (999 / 8000 : ℝ) ^ r ≤ jsccAvgErrProb pcPV pcW (C r) := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) / 8000 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 8000)]; exact_mod_cast (by omega : 8000 ≤ r)
    calc (999 / 8000 : ℝ) ^ r
        ≤ ((r : ℝ) / 8000) * (999 / 8000 : ℝ) ^ r := le_mul_of_one_le_left (by positivity) hr1
      _ = (r : ℝ) * ((1 / 1000 : ℝ) * (999 / 1000 : ℝ) ^ r * (1 / 8 : ℝ) ^ (r + 1)) := by
          rw [show (999 / 8000 : ℝ) = (999 / 1000) * (1 / 8) by norm_num, mul_pow]; ring
      _ ≤ (S_err.card : ℝ) *
            ((1 / 1000 : ℝ) * (999 / 1000 : ℝ) ^ r * (1 / 8 : ℝ) ^ (r + 1)) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.2 hSerr_card) (by positivity)
      _ = ∑ v ∈ S_err, (PMF.iidPMF (r + 1) pcPV v).toReal * (1 / 8 : ℝ) ^ (r + 1) := hsum_err
      _ ≤ ∑ v ∈ S_err, (PMF.iidPMF (r + 1) pcPV v).toReal * jsccCodewordErrProb pcW (C r) v :=
          Finset.sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left (herr_v v hv) ENNReal.toReal_nonneg
      _ ≤ jsccAvgErrProb pcPV pcW (C r) := by
          rw [jsccAvgErrProb_def]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ ↦ by
            refine mul_nonneg ENNReal.toReal_nonneg ?_
            rw [jsccCodewordErrProb_def]
            exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  have hexp_eq : (999 / 8000 : ℝ) ^ r = Real.exp (-(r : ℝ) * Real.log (8000 / 999)) := by
    rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), ← inv_pow, inv_div]
  have hcomb := (hexp_eq ▸ hlb).trans hach_r
  rw [Real.exp_le_exp] at hcomb
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have : E' ≤ Real.log (8000 / 999) := by
    have : -((r : ℝ) * Real.log (8000 / 999)) ≤ -(((r + 1 : ℕ) : ℝ) * E') := by linarith
    have hEpos : 0 < E' := lt_trans (Real.log_pos (by norm_num)) hlt1
    push_cast at this; nlinarith
  linarith

end Subcase2

end Papers.arxiv_2507_03481

end
