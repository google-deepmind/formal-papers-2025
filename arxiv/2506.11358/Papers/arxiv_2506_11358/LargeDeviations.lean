module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Klazar, "Cardinalities in
   proofreading", arXiv:2506.11358, https://arxiv.org/abs/2506.11358. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.SubGaussian
public import Papers.arxiv_2506_11358.Proofreaders

/-!
# Large-Deviation Concentration for Paired Proofreaders

Formalizes Section 2 (Theorem 2.3, Theorem 2.2, and Proposition 2.1) of Martin Klazar,
"Cardinalities in proofreading" (`arXiv:2506.11358`).

## Main declarations

- `Papers.arxiv_2506_11358.uniformFinMeasure`: the uniform probability measure $\mathrm{PS}(K)$
  on `Fin K` (`K ≥ 1`).
- `Papers.arxiv_2506_11358.eventA`, `Papers.arxiv_2506_11358.eventA'`,
  `Papers.arxiv_2506_11358.eventC`: position-wise detection events $A_i$, $A'_i$, and $C_i$ in
  $\mathrm{PS}(MN)$ and their mutual independence (`iIndepSet`).
- `Papers.arxiv_2506_11358.cylinderEvent`: intersection events $E_{Y, X}$ for $Y \subseteq X$.
- `Papers.arxiv_2506_11358.alonSpencer_cor_A_1_7`: two-sided Hoeffding–Chernoff concentration
  bound $\mathrm{Pr}(|X_0| > a) < 2 \exp(-2a^2 / m)$ for sums of $m$ independent centered
  Bernoulli random variables (Alon–Spencer Corollary A.1.7, with the factor of $2$ restored).
- `Papers.arxiv_2506_11358.largeDeviation_A`, `Papers.arxiv_2506_11358.largeDeviation_A'`,
  `Papers.arxiv_2506_11358.largeDeviation_C`: large-deviation bounds over subsets $Y \subseteq X$
  (Theorem 2.2).
- `Papers.arxiv_2506_11358.concentration_first_proofreader`,
  `Papers.arxiv_2506_11358.concentration_second_proofreader`,
  `Papers.arxiv_2506_11358.concentration_joint_proofreaders`: concentration of detected error
  counts around $pm$, $qm$, and $pqm$ (Proposition 2.1).

## Source correspondence

- Theorem 2.3 (Alon–Spencer Corollary A.1.7, `proofread2.tex:547-553`): `alonSpencer_cor_A_1_7`.
- Theorem 2.2 (`proofread2.tex:510-534`): `largeDeviation_A`, `largeDeviation_A'`,
  `largeDeviation_C`.
- Proposition 2.1 (`proofread2.tex:354-390`): `concentration_first_proofreader`,
  `concentration_second_proofreader`, `concentration_joint_proofreaders`.
-/

public section

namespace Papers.arxiv_2506_11358

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

/-! ### Finite uniform probability space $\mathrm{PS}(K)$ -/

/-- The uniform probability measure $\mathrm{PS}(K)$ on `Fin K` for `K ≥ 1`. -/
@[expose] noncomputable def uniformFinMeasure (K : ℕ) : Measure (Fin K) :=
  ((K : ℝ≥0∞)⁻¹) • Measure.count

theorem uniformFinMeasure_def (K : ℕ) :
    uniformFinMeasure K = ((K : ℝ≥0∞)⁻¹) • Measure.count := rfl

instance instIsProbabilityMeasureUniformFinMeasure (K : ℕ) [NeZero K] :
    IsProbabilityMeasure (uniformFinMeasure K) where
  measure_univ := by
    simp only [uniformFinMeasure, smul_apply, smul_eq_mul, Measure.count_univ,
      ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne K)) (ENNReal.natCast_ne_top K)

lemma uniformFinMeasure_real_finset (K : ℕ) (S : Finset (Fin K)) :
    (uniformFinMeasure K).real (S : Set (Fin K)) = ((K : ℝ))⁻¹ * (S.card : ℝ) := by
  simp [uniformFinMeasure, Measure.real, ENNReal.toReal_inv]

lemma uniformFinMeasure_real_setOf (K : ℕ) (P : Fin K → Prop) [DecidablePred P] :
    (uniformFinMeasure K).real {j : Fin K | P j} =
      ((K : ℝ))⁻¹ * ((Finset.univ.filter P).card : ℝ) := by
  have hset : ({j : Fin K | P j} : Set (Fin K)) =
      ((Finset.univ.filter P : Finset (Fin K)) : Set _) := by
    ext j
    simp
  rw [hset, uniformFinMeasure_real_finset]

/-! ### Position-wise detection events $A_i$, $A'_i$, $C_i$ and mutual independence -/

/-- Event $A_i = \{j \in [MN] \mid (\overline{s}_{v_j})_i = 1\}$ where the first proofreader
attends to position $i$. -/
@[expose] def eventA (p q : ℚ) (n : ℕ) (i : Fin n) : Set (Fin (p.den ^ n * q.den ^ n)) :=
  {j | ((canonicalTwoProofreaders p q n).runs j).1 i = 1}

/-- Event $A'_i = \{j \in [MN] \mid (\overline{u}_{w_j})_i = 1\}$ where the second proofreader
attends to position $i$. -/
@[expose] def eventA' (p q : ℚ) (n : ℕ) (i : Fin n) : Set (Fin (p.den ^ n * q.den ^ n)) :=
  {j | ((canonicalTwoProofreaders p q n).runs j).2 i = 1}

/-- Event $C_i = \{j \in [MN] \mid (\overline{s}_{v_j})_i = (\overline{u}_{w_j})_i = 1\}$ where
both proofreaders attend to position $i$. -/
@[expose] def eventC (p q : ℚ) (n : ℕ) (i : Fin n) : Set (Fin (p.den ^ n * q.den ^ n)) :=
  {j | ((canonicalTwoProofreaders p q n).runs j).1 i = 1 ∧
    ((canonicalTwoProofreaders p q n).runs j).2 i = 1}

instance instDecidableMemEventA (p q : ℚ) (n : ℕ) (i : Fin n)
    (j : Fin (p.den ^ n * q.den ^ n)) : Decidable (j ∈ eventA p q n i) :=
  inferInstanceAs (Decidable (((canonicalTwoProofreaders p q n).runs j).1 i = 1))

instance instDecidableMemEventA' (p q : ℚ) (n : ℕ) (i : Fin n)
    (j : Fin (p.den ^ n * q.den ^ n)) : Decidable (j ∈ eventA' p q n i) :=
  inferInstanceAs (Decidable (((canonicalTwoProofreaders p q n).runs j).2 i = 1))

instance instDecidableMemEventC (p q : ℚ) (n : ℕ) (i : Fin n)
    (j : Fin (p.den ^ n * q.den ^ n)) : Decidable (j ∈ eventC p q n i) :=
  inferInstanceAs (Decidable (((canonicalTwoProofreaders p q n).runs j).1 i = 1 ∧
    ((canonicalTwoProofreaders p q n).runs j).2 i = 1))

instance instNeZeroRunsCard (p q : ℚ) (n : ℕ) : NeZero (p.den ^ n * q.den ^ n) :=
  ⟨Nat.mul_ne_zero (pow_ne_zero n p.pos.ne') (pow_ne_zero n q.pos.ne')⟩

lemma uniformFinMeasure_biInter_eventA {p q : ℚ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (n : ℕ) (I : Finset (Fin n)) :
    (uniformFinMeasure (p.den ^ n * q.den ^ n)).real (⋂ i ∈ I, eventA p q n i) =
      (p : ℝ) ^ I.card := by
  have hset : (⋂ i ∈ I, eventA p q n i) =
      {j : Fin (p.den ^ n * q.den ^ n) |
        ∀ i ∈ I, ((canonicalTwoProofreaders p q n).runs j).1 i = 1} := by
    ext j
    simp [eventA]
  rw [hset, uniformFinMeasure_real_setOf]
  have hq := congrArg (fun x : ℚ ↦ (x : ℝ)) (prop_twoProof_fst (q := q) hp0 hp1 n I)
  simpa using hq

lemma uniformFinMeasure_biInter_eventA' {p q : ℚ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (n : ℕ) (I : Finset (Fin n)) :
    (uniformFinMeasure (p.den ^ n * q.den ^ n)).real (⋂ i ∈ I, eventA' p q n i) =
      (q : ℝ) ^ I.card := by
  have hset : (⋂ i ∈ I, eventA' p q n i) =
      {j : Fin (p.den ^ n * q.den ^ n) |
        ∀ i ∈ I, ((canonicalTwoProofreaders p q n).runs j).2 i = 1} := by
    ext j
    simp [eventA']
  rw [hset, uniformFinMeasure_real_setOf]
  have hq := congrArg (fun x : ℚ ↦ (x : ℝ)) (prop_twoProof_snd (p := p) hq0 hq1 n I)
  simpa using hq

lemma uniformFinMeasure_biInter_eventC {p q : ℚ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (n : ℕ) (I : Finset (Fin n)) :
    (uniformFinMeasure (p.den ^ n * q.den ^ n)).real (⋂ i ∈ I, eventC p q n i) =
      ((p : ℝ) * (q : ℝ)) ^ I.card := by
  have hset : (⋂ i ∈ I, eventC p q n i) =
      {j : Fin (p.den ^ n * q.den ^ n) |
        ∀ i ∈ I, ((canonicalTwoProofreaders p q n).runs j).1 i = 1 ∧
          ((canonicalTwoProofreaders p q n).runs j).2 i = 1} := by
    ext j
    simp [eventC]
  rw [hset, uniformFinMeasure_real_setOf]
  have hq := congrArg (fun x : ℚ ↦ (x : ℝ)) (prop_twoProof_both hp0 hp1 hq0 hq1 n I)
  simpa using hq

lemma uniformFinMeasure_eventA {p q : ℚ} (hp0 : 0 < p) (hp1 : p ≤ 1) (n : ℕ) (i : Fin n) :
    (uniformFinMeasure (p.den ^ n * q.den ^ n)).real (eventA p q n i) = (p : ℝ) := by
  simpa using uniformFinMeasure_biInter_eventA (q := q) hp0 hp1 n {i}

lemma uniformFinMeasure_eventA' {p q : ℚ} (hq0 : 0 < q) (hq1 : q ≤ 1) (n : ℕ) (i : Fin n) :
    (uniformFinMeasure (p.den ^ n * q.den ^ n)).real (eventA' p q n i) = (q : ℝ) := by
  simpa using uniformFinMeasure_biInter_eventA' (p := p) hq0 hq1 n {i}

lemma uniformFinMeasure_eventC {p q : ℚ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (n : ℕ) (i : Fin n) :
    (uniformFinMeasure (p.den ^ n * q.den ^ n)).real (eventC p q n i) = (p : ℝ) * (q : ℝ) := by
  simpa using uniformFinMeasure_biInter_eventC hp0 hp1 hq0 hq1 n {i}

private lemma iIndepSet_of_real_biInter_eq_pow {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} (E : Fin n → Set Ω)
    (hE : ∀ i, MeasurableSet (E i)) (r : ℝ)
    (hbi : ∀ I : Finset (Fin n), μ.real (⋂ i ∈ I, E i) = r ^ I.card) :
    iIndepSet E μ := by
  rw [iIndepSet_iff_meas_biInter hE]
  intro I
  have hsingle : ∀ i : Fin n, μ.real (E i) = r := fun i ↦ by
    simpa using hbi {i}
  have hreal : μ.real (⋂ i ∈ I, E i) = ∏ i ∈ I, μ.real (E i) := by
    rw [hbi I]
    simp [hsingle]
  have hne_top : μ (⋂ i ∈ I, E i) ≠ ⊤ := measure_ne_top μ _
  have hprod_ne_top : (∏ i ∈ I, μ (E i)) ≠ ⊤ :=
    ENNReal.prod_ne_top fun i _ ↦ measure_ne_top μ _
  rw [← ENNReal.ofReal_toReal hne_top, ← ENNReal.ofReal_toReal hprod_ne_top]
  congr 1
  rw [ENNReal.toReal_prod]
  exact hreal

/-- Mutual independence of the events $(A_i)_{i \in [n]}$ under $\mathrm{PS}(MN)$. -/
theorem iIndepSet_eventA {p q : ℚ} (hp0 : 0 < p) (hp1 : p ≤ 1) (n : ℕ) :
    iIndepSet (eventA p q n) (uniformFinMeasure (p.den ^ n * q.den ^ n)) :=
  iIndepSet_of_real_biInter_eq_pow (eventA p q n) (fun _ ↦ MeasurableSet.of_discrete)
    (p : ℝ) (uniformFinMeasure_biInter_eventA hp0 hp1 n)

/-- Mutual independence of the events $(A'_i)_{i \in [n]}$ under $\mathrm{PS}(MN)$. -/
theorem iIndepSet_eventA' {p q : ℚ} (hq0 : 0 < q) (hq1 : q ≤ 1) (n : ℕ) :
    iIndepSet (eventA' p q n) (uniformFinMeasure (p.den ^ n * q.den ^ n)) :=
  iIndepSet_of_real_biInter_eq_pow (eventA' p q n) (fun _ ↦ MeasurableSet.of_discrete)
    (q : ℝ) (uniformFinMeasure_biInter_eventA' hq0 hq1 n)

/-- Mutual independence of the events $(C_i)_{i \in [n]}$ under $\mathrm{PS}(MN)$. -/
theorem iIndepSet_eventC {p q : ℚ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (n : ℕ) :
    iIndepSet (eventC p q n) (uniformFinMeasure (p.den ^ n * q.den ^ n)) :=
  iIndepSet_of_real_biInter_eq_pow (eventC p q n) (fun _ ↦ MeasurableSet.of_discrete)
    ((p : ℝ) * (q : ℝ)) (uniformFinMeasure_biInter_eventC hp0 hp1 hq0 hq1 n)

/-! ### Alon–Spencer Corollary A.1.7 (Theorem 2.3, repaired) -/

private lemma hasSubgaussianMGF_measure_gt_lt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} {c : ℝ≥0} (hc : 0 < c)
    (hY_meas : Measurable Y) (hY : HasSubgaussianMGF Y c μ) {a : ℝ} (ha : 0 < a) :
    μ.real {ω | a < Y ω} < Real.exp (-a ^ 2 / (2 * (c : ℝ))) := by
  let S : Set Ω := {ω | a < Y ω}
  by_cases hS0 : μ.real S = 0
  · rw [hS0]
    exact Real.exp_pos _
  have hS_meas_pos : 0 < μ S := pos_iff_ne_zero.mpr fun h ↦ hS0 (by simp [Measure.real, h])
  have hc_real : (0 : ℝ) < c := NNReal.coe_pos.mpr hc
  let t : ℝ := a / (c : ℝ)
  have ht : 0 < t := div_pos ha hc_real
  have hSm : MeasurableSet S := measurableSet_lt measurable_const hY_meas
  have hint : Integrable (fun ω ↦ Real.exp (t * Y ω)) μ := hY.integrable_exp_mul t
  let g : Ω → ℝ := S.indicator (fun ω ↦ Real.exp (t * Y ω) - Real.exp (t * a))
  have hg_nonneg : 0 ≤ g := by
    intro ω
    change 0 ≤ g ω
    by_cases hω : ω ∈ S
    · simp only [g, Set.indicator_of_mem hω]
      exact sub_nonneg.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hω) ht.le))
    · simp [g, hω]
  have hg_int : Integrable g μ := (hint.sub (integrable_const _)).indicator hSm
  have hg_supp : Function.support g = S := by
    ext ω
    by_cases hω : ω ∈ S
    · have hlt : Real.exp (t * a) < Real.exp (t * Y ω) :=
        Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hω ht)
      simp [g, hω, sub_ne_zero.mpr hlt.ne']
    · simp [g, hω]
  have hg_pos : 0 < ∫ ω, g ω ∂μ := by
    rw [integral_pos_iff_support_of_nonneg hg_nonneg hg_int, hg_supp]
    exact hS_meas_pos
  have hg_eq : ∫ ω, g ω ∂μ =
      (∫ ω in S, Real.exp (t * Y ω) ∂μ) - Real.exp (t * a) * μ.real S := by
    rw [integral_indicator hSm,
      integral_sub hint.integrableOn (integrable_const _).integrableOn,
      setIntegral_const, smul_eq_mul, mul_comm (μ.real S)]
  have h_strict : Real.exp (t * a) * μ.real S < Real.exp ((c : ℝ) * t ^ 2 / 2) := by
    have h_le : ∫ ω in S, Real.exp (t * Y ω) ∂μ ≤ Real.exp ((c : ℝ) * t ^ 2 / 2) := by
      calc ∫ ω in S, Real.exp (t * Y ω) ∂μ
        _ ≤ ∫ ω, Real.exp (t * Y ω) ∂μ :=
          setIntegral_le_integral hint (ae_of_all _ fun ω ↦ (Real.exp_pos _).le)
        _ = mgf Y μ t := rfl
        _ ≤ Real.exp ((c : ℝ) * t ^ 2 / 2) := hY.mgf_le t
    linarith
  calc μ.real S
    _ = Real.exp (-t * a) * (Real.exp (t * a) * μ.real S) := by
      rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
    _ < Real.exp (-t * a) * Real.exp ((c : ℝ) * t ^ 2 / 2) :=
      mul_lt_mul_of_pos_left h_strict (Real.exp_pos _)
    _ = Real.exp (-a ^ 2 / (2 * (c : ℝ))) := by
      rw [← Real.exp_add]
      congr 1
      dsimp only [t]
      field_simp [hc_real.ne']
      ring

/-- **Theorem 2.3 / Alon–Spencer Corollary A.1.7** (`proofread2.tex:547-553`, repaired with the
two-sided factor of `2`): if $X_1, \dots, X_m$ are independent two-valued real random variables
taking values $1 - r$ with probability $r \in [0, 1]$ and $-r$ with probability $1 - r$, then
$X_0 = \sum_{i=1}^m X_i$ satisfies $\mathrm{Pr}(|X_0| > a) < 2 \exp(-2a^2 / m)$ for every
$a > 0$ and $m \ge 1$. -/
theorem alonSpencer_cor_A_1_7 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (_hr0 : 0 ≤ r) (_hr1 : r ≤ 1)
    {X : Fin m → Ω → ℝ} (h_indep : iIndepFun X μ) (h_meas : ∀ i, Measurable (X i))
    (h_supp : ∀ i ω, X i ω = 1 - r ∨ X i ω = -r)
    (h_prob : ∀ i, μ.real {ω | X i ω = 1 - r} = r)
    {a : ℝ} (ha : 0 < a) :
    μ.real {ω | a < |∑ i : Fin m, X i ω|} < 2 * Real.exp (-2 * a ^ 2 / (m : ℝ)) := by
  have hsubG_pos : ∀ i : Fin m, HasSubgaussianMGF (X i) ((‖(1 - r) - (-r)‖₊ / 2) ^ 2) μ := by
    intro i
    refine hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (h_meas i).aemeasurable
      (ae_of_all _ fun ω ↦ ?_) ?_
    · rcases h_supp i ω with h1 | h2
      · rw [h1]
        exact ⟨by linarith, le_rfl⟩
      · rw [h2]
        exact ⟨le_rfl, by linarith⟩
    · let S : Set Ω := {ω | X i ω = 1 - r}
      have hSm : MeasurableSet S := (h_meas i) (measurableSet_singleton _)
      have hX_eq : X i = S.indicator (fun _ ↦ 1 - r) + Sᶜ.indicator (fun _ ↦ -r) := by
        ext ω
        by_cases hω : ω ∈ S
        · have hval : X i ω = 1 - r := hω
          simp [S, hω, hval]
        · have hval : X i ω = -r := (h_supp i ω).resolve_left hω
          simp [S, hω, hval]
      have hcompl_prob : μ.real Sᶜ = 1 - r := by
        have htot := measureReal_add_measureReal_compl (μ := μ) hSm
        rw [probReal_univ, h_prob i] at htot
        linarith
      rw [hX_eq]
      simp only [Pi.add_apply]
      rw [integral_add ((integrable_const (1 - r)).indicator hSm)
        ((integrable_const (-r)).indicator hSm.compl), integral_indicator_const _ hSm,
        integral_indicator_const _ hSm.compl, smul_eq_mul, smul_eq_mul,
        hcompl_prob, h_prob i]
      ring
  have hdiff : (1 - r) - (-r) = (1 : ℝ) := by ring
  let c : ℝ≥0 := ∑ _i : Fin m, ((‖(1 - r) - (-r)‖₊ / 2) ^ 2)
  have hc_pos : 0 < c := by
    have hm_pos : 0 < m := hm
    simp only [c, hdiff, nnNorm_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    positivity
  have hc_val : (c : ℝ) = (m : ℝ) / 4 := by
    simp only [c, hdiff, nnNorm_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_div,
      NNReal.coe_one, NNReal.coe_ofNat]
    ring
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp_eq : -a ^ 2 / (2 * (c : ℝ)) = -2 * a ^ 2 / (m : ℝ) := by
    rw [hc_val]
    field_simp [hm_ne]
    ring
  have h_upper : μ.real {ω | a < ∑ i : Fin m, X i ω} < Real.exp (-2 * a ^ 2 / (m : ℝ)) := by
    have hsum_subG : HasSubgaussianMGF (fun ω ↦ ∑ i : Fin m, X i ω) c μ :=
      HasSubgaussianMGF.sum_of_iIndepFun h_indep (fun i _ ↦ hsubG_pos i)
    have hsum_meas : Measurable (fun ω ↦ ∑ i : Fin m, X i ω) := by fun_prop
    exact (hasSubgaussianMGF_measure_gt_lt hc_pos hsum_meas hsum_subG ha).trans_eq
      (congrArg Real.exp hexp_eq)
  have h_indep_neg : iIndepFun (fun i ω ↦ -X i ω) μ :=
    h_indep.comp (fun _ x ↦ -x) (fun _ ↦ measurable_neg)
  have hsubG_neg : ∀ i : Fin m, HasSubgaussianMGF (fun ω ↦ -X i ω)
      ((‖(1 - r) - (-r)‖₊ / 2) ^ 2) μ := fun i ↦ (hsubG_pos i).neg
  have h_lower : μ.real {ω | a < ∑ i : Fin m, -X i ω} < Real.exp (-2 * a ^ 2 / (m : ℝ)) := by
    have hsum_subG : HasSubgaussianMGF (fun ω ↦ ∑ i : Fin m, -X i ω) c μ :=
      HasSubgaussianMGF.sum_of_iIndepFun h_indep_neg (fun i _ ↦ hsubG_neg i)
    have hsum_meas : Measurable (fun ω ↦ ∑ i : Fin m, -X i ω) := by fun_prop
    exact (hasSubgaussianMGF_measure_gt_lt hc_pos hsum_meas hsum_subG ha).trans_eq
      (congrArg Real.exp hexp_eq)
  have hsub_union : {ω | a < |∑ i : Fin m, X i ω|} ⊆
      {ω | a < ∑ i : Fin m, X i ω} ∪ {ω | a < ∑ i : Fin m, -X i ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Finset.sum_neg_distrib] at hω ⊢
    exact lt_abs.mp hω
  calc μ.real {ω | a < |∑ i : Fin m, X i ω|}
    _ ≤ μ.real ({ω | a < ∑ i : Fin m, X i ω} ∪ {ω | a < ∑ i : Fin m, -X i ω}) :=
      measureReal_mono hsub_union
    _ ≤ μ.real {ω | a < ∑ i : Fin m, X i ω} + μ.real {ω | a < ∑ i : Fin m, -X i ω} :=
      measureReal_union_le _ _
    _ < Real.exp (-2 * a ^ 2 / (m : ℝ)) + Real.exp (-2 * a ^ 2 / (m : ℝ)) :=
      add_lt_add h_upper h_lower
    _ = 2 * Real.exp (-2 * a ^ 2 / (m : ℝ)) := by ring

/-! ### Cylinder events $E_{Y, X}$ and Theorem 2.2 -/

/-- Cylinder event $E_{Y, X} = \bigcap_{i \in Y} E_i \cap \bigcap_{i \in X \setminus Y} E_i^c$
for $Y \subseteq X \subseteq [n]$. -/
@[expose]
def cylinderEvent {Ω : Type*} {n : ℕ} (E : Fin n → Set Ω) (Y X : Finset (Fin n)) : Set Ω :=
  (⋂ i ∈ Y, E i) ∩ (⋂ i ∈ X \ Y, (E i)ᶜ)

theorem cylinderEvent_def {Ω : Type*} {n : ℕ} (E : Fin n → Set Ω) (Y X : Finset (Fin n)) :
    cylinderEvent E Y X = (⋂ i ∈ Y, E i) ∩ (⋂ i ∈ X \ Y, (E i)ᶜ) := rfl

lemma mem_cylinderEvent_iff {Ω : Type*} {n : ℕ} {E : Fin n → Set Ω} {Y X : Finset (Fin n)}
    (hYX : Y ⊆ X) {ω : Ω} :
    ω ∈ cylinderEvent E Y X ↔ ∀ i ∈ X, (ω ∈ E i ↔ i ∈ Y) := by
  simp only [cylinderEvent, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff,
    Finset.mem_sdiff]
  constructor
  · rintro ⟨h1, h2⟩ i hi
    exact ⟨fun hEi ↦ Classical.byContradiction fun hiY ↦ h2 i ⟨hi, hiY⟩ hEi, fun hiY ↦ h1 i hiY⟩
  · intro h
    exact ⟨fun i hiY ↦ (h i (hYX hiY)).mpr hiY, fun i ⟨hiX, hiY⟩ hEi ↦ hiY ((h i hiX).mp hEi)⟩

lemma measurableSet_cylinderEvent {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {E : Fin n → Set Ω}
    (hE : ∀ i, MeasurableSet (E i)) (Y X : Finset (Fin n)) :
    MeasurableSet (cylinderEvent E Y X) :=
  (MeasurableSet.biInter Y.countable_toSet fun i _ ↦ hE i).inter
    (MeasurableSet.biInter (X \ Y).countable_toSet fun i _ ↦ (hE i).compl)

/-- Centered two-valued Bernoulli random variable $X_i(\omega) = 1 - r$ for $\omega \in E_i$ and
$-r$ for $\omega \notin E_i$. -/
noncomputable def centeredBernoulliVar {Ω : Type*} {n : ℕ} (E : Fin n → Set Ω) (r : ℝ)
    (i : Fin n) (ω : Ω) : ℝ :=
  by classical exact if ω ∈ E i then 1 - r else -r

lemma measurable_centeredBernoulliVar {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {E : Fin n → Set Ω} (hE : ∀ i, MeasurableSet (E i)) (r : ℝ) (i : Fin n) :
    Measurable (centeredBernoulliVar E r i) := by
  classical
  exact Measurable.ite (hE i) measurable_const measurable_const

lemma iIndepFun_centeredBernoulliVar {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {E : Fin n → Set Ω} (h_indep : iIndepSet E μ) (r : ℝ) :
    iIndepFun (centeredBernoulliVar E r) μ := by
  rw [iIndepFun_iff]
  intro S f' hf'
  have hgen : ∀ i ∈ S, MeasurableSet[MeasurableSpace.generateFrom {E i}] (f' i) := by
    intro i hi
    rcases hf' i hi with ⟨t, _, hft⟩
    rw [← hft]
    by_cases h1 : (1 - r) ∈ t <;> by_cases h2 : (-r) ∈ t
    · have huniv : centeredBernoulliVar E r i ⁻¹' t = Set.univ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_univ, iff_true, centeredBernoulliVar]
        split_ifs <;> assumption
      rw [huniv]
      exact MeasurableSet.univ
    · have heq : centeredBernoulliVar E r i ⁻¹' t = E i := by
        ext ω
        simp only [Set.mem_preimage, centeredBernoulliVar]
        split_ifs with hω <;> simp [hω, h1, h2]
      rw [heq]
      exact MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton _)
    · have hcompl : centeredBernoulliVar E r i ⁻¹' t = (E i)ᶜ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_compl_iff, centeredBernoulliVar]
        split_ifs with hω <;> simp [hω, h1, h2]
      rw [hcompl]
      exact (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton _)).compl
    · have hemp : centeredBernoulliVar E r i ⁻¹' t = ∅ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false, centeredBernoulliVar]
        split_ifs <;> assumption
      rw [hemp]
      exact @MeasurableSet.empty _ (MeasurableSpace.generateFrom {E i})
  exact ((iIndepSet_iff_iIndep E μ).mp h_indep).meas_biInter hgen

lemma sum_centeredBernoulliVar_eq_on_cylinder {Ω : Type*} {n : ℕ} {E : Fin n → Set Ω}
    {Y X : Finset (Fin n)} (hYX : Y ⊆ X) (r : ℝ) {ω : Ω}
    (hω : ω ∈ cylinderEvent E Y X) :
    ∑ i ∈ X, centeredBernoulliVar E r i ω = (Y.card : ℝ) - r * (X.card : ℝ) := by
  have hmem := (mem_cylinderEvent_iff hYX).mp hω
  have hsum : ∑ i ∈ X, centeredBernoulliVar E r i ω =
      ∑ i ∈ X, (if i ∈ Y then (1 - r : ℝ) else -r) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    classical
    simp only [centeredBernoulliVar, hmem i hi]
  rw [hsum, Finset.sum_ite, Finset.sum_const, Finset.sum_const]
  have hfilter_in : X.filter (fun i ↦ i ∈ Y) = Y := by
    ext i
    simp only [Finset.mem_filter]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hYX h, h⟩⟩
  have hfilter_out : X.filter (fun i ↦ i ∉ Y) = X \ Y := by
    ext i
    simp [Finset.mem_sdiff]
  rw [hfilter_in, hfilter_out, Finset.card_sdiff]
  have hsub_le : Y ∩ X = Y := Finset.inter_eq_left.mpr hYX
  rw [hsub_le]
  simp only [nsmul_eq_mul, Nat.cast_sub (Finset.card_le_card hYX)]
  ring

/-- General large-deviation bound for cylinder events of mutually independent events $E_i$ with
common probability $r \in [0, 1]$, deduced from `alonSpencer_cor_A_1_7`. -/
theorem largeDeviation_of_iIndepSet {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {E : Fin n → Set Ω} (h_indep : iIndepSet E μ)
    (hE : ∀ i, MeasurableSet (E i)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (h_prob : ∀ i, μ.real (E i) = r) {X : Finset (Fin n)} (hX : 1 ≤ X.card)
    {a : ℝ} (ha : 0 < a) :
    ∑ Y ∈ X.powerset.filter (fun Y ↦ |(Y.card : ℝ) - r * (X.card : ℝ)| ≤ a),
      μ.real (cylinderEvent E Y X) ≥
      1 - 2 * Real.exp (-2 * a ^ 2 / (X.card : ℝ)) := by
  classical
  let e : Fin X.card ≃ X := X.equivFin.symm
  let Yvar : Fin X.card → Ω → ℝ := fun k ↦ centeredBernoulliVar E r (e k).1
  have hY_indep : iIndepFun Yvar μ :=
    (iIndepFun_centeredBernoulliVar h_indep r).precomp (Subtype.val_injective.comp e.injective)
  have hY_meas : ∀ k, Measurable (Yvar k) := fun k ↦
    measurable_centeredBernoulliVar hE r (e k).1
  have hY_supp : ∀ k ω, Yvar k ω = 1 - r ∨ Yvar k ω = -r := by
    intro k ω
    simp only [Yvar, centeredBernoulliVar]
    split_ifs <;> simp
  have hY_prob : ∀ k, μ.real {ω | Yvar k ω = 1 - r} = r := by
    intro k
    have hset : {ω | Yvar k ω = 1 - r} = E (e k).1 := by
      ext ω
      simp only [Set.mem_ofPred_eq, Yvar, centeredBernoulliVar]
      split_ifs with h
      · simp [h]
      · have hne : (-r : ℝ) ≠ 1 - r := by linarith
        simp [h, hne]
    rw [hset, h_prob]
  have htail := alonSpencer_cor_A_1_7 (μ := μ) hX hr0 hr1 hY_indep hY_meas hY_supp hY_prob ha
  have hsum_eq : ∀ ω, ∑ k : Fin X.card, Yvar k ω = ∑ i ∈ X, centeredBernoulliVar E r i ω := by
    intro ω
    rw [← Finset.sum_coe_sort X (fun i ↦ centeredBernoulliVar E r i ω)]
    exact Equiv.sum_comp e (fun x : X ↦ centeredBernoulliVar E r x.1 ω)
  let Good : Finset (Finset (Fin n)) :=
    X.powerset.filter (fun Y ↦ |(Y.card : ℝ) - r * (X.card : ℝ)| ≤ a)
  have hdisj : (Good : Set (Finset (Fin n))).PairwiseDisjoint (cylinderEvent E · X) := by
    intro Y₁ hY₁ Y₂ hY₂ hne
    change Disjoint (cylinderEvent E Y₁ X) (cylinderEvent E Y₂ X)
    rw [Set.disjoint_left]
    intro ω hω₁ hω₂
    have hsub₁ : Y₁ ⊆ X := Finset.mem_powerset.mp (Finset.mem_filter.mp hY₁).1
    have hsub₂ : Y₂ ⊆ X := Finset.mem_powerset.mp (Finset.mem_filter.mp hY₂).1
    apply hne
    ext i
    constructor
    · intro hi
      exact ((mem_cylinderEvent_iff hsub₂).mp hω₂ i (hsub₁ hi)).mp
        (((mem_cylinderEvent_iff hsub₁).mp hω₁ i (hsub₁ hi)).mpr hi)
    · intro hi
      exact ((mem_cylinderEvent_iff hsub₁).mp hω₁ i (hsub₂ hi)).mp
        (((mem_cylinderEvent_iff hsub₂).mp hω₂ i (hsub₂ hi)).mpr hi)
  have hunion_eq : (⋃ Y ∈ Good, cylinderEvent E Y X) =
      {ω | |∑ i ∈ X, centeredBernoulliVar E r i ω| ≤ a} := by
    ext ω
    simp only [Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq, Good, Finset.mem_filter,
      Finset.mem_powerset]
    constructor
    · rintro ⟨Y, ⟨hYX, hY_bound⟩, hωY⟩
      rw [sum_centeredBernoulliVar_eq_on_cylinder hYX r hωY]
      exact hY_bound
    · intro hω
      let Yω : Finset (Fin n) := X.filter (fun i ↦ ω ∈ E i)
      have hYω_sub : Yω ⊆ X := Finset.filter_subset _ _
      have hωYω : ω ∈ cylinderEvent E Yω X := by
        rw [mem_cylinderEvent_iff hYω_sub]
        intro i hi
        simp [Yω, hi]
      refine ⟨Yω, ⟨hYω_sub, ?_⟩, hωYω⟩
      rwa [← sum_centeredBernoulliVar_eq_on_cylinder hYω_sub r hωYω]
  have hsum_meas : ∑ Y ∈ Good, μ.real (cylinderEvent E Y X) =
      μ.real {ω | |∑ i ∈ X, centeredBernoulliVar E r i ω| ≤ a} := by
    rw [← hunion_eq,
      measureReal_biUnion_finset hdisj (fun Y _ ↦ measurableSet_cylinderEvent hE Y X)]
  have hcompl : μ.real {ω | |∑ i ∈ X, centeredBernoulliVar E r i ω| ≤ a} =
      1 - μ.real {ω | a < |∑ k : Fin X.card, Yvar k ω|} := by
    have hset_compl : {ω | |∑ i ∈ X, centeredBernoulliVar E r i ω| ≤ a} =
        {ω | a < |∑ k : Fin X.card, Yvar k ω|}ᶜ := by
      ext ω
      simp [hsum_eq ω]
    have hm_gt : MeasurableSet {ω | a < |∑ k : Fin X.card, Yvar k ω|} :=
      measurableSet_lt measurable_const (by fun_prop)
    have htot := measureReal_add_measureReal_compl (μ := μ) hm_gt
    rw [probReal_univ, ← hset_compl] at htot
    linarith
  linarith

/-- **Theorem 2.2(1)**: large-deviation bound for the cylinder events
$A_{Y, X}$. -/
theorem largeDeviation_A {p q : ℚ} (hp0 : 0 < p) (hp1 : p ≤ 1) (n : ℕ)
    {X : Finset (Fin n)} (hX : 1 ≤ X.card) {a : ℝ} (ha : 0 < a) :
    ∑ Y ∈ X.powerset.filter (fun Y ↦ |(Y.card : ℝ) - (p : ℝ) * (X.card : ℝ)| ≤ a),
      (uniformFinMeasure (p.den ^ n * q.den ^ n)).real (cylinderEvent (eventA p q n) Y X) ≥
      1 - 2 * Real.exp (-2 * a ^ 2 / (X.card : ℝ)) :=
  largeDeviation_of_iIndepSet (iIndepSet_eventA (q := q) hp0 hp1 n)
    (fun _ ↦ MeasurableSet.of_discrete) (by exact_mod_cast hp0.le) (by exact_mod_cast hp1)
    (uniformFinMeasure_eventA (q := q) hp0 hp1 n) hX ha

/-- **Theorem 2.2(2)**: large-deviation bound for the cylinder events
$A'_{Y, X}$. -/
theorem largeDeviation_A' {p q : ℚ} (hq0 : 0 < q) (hq1 : q ≤ 1) (n : ℕ)
    {X : Finset (Fin n)} (hX : 1 ≤ X.card) {a : ℝ} (ha : 0 < a) :
    ∑ Y ∈ X.powerset.filter (fun Y ↦ |(Y.card : ℝ) - (q : ℝ) * (X.card : ℝ)| ≤ a),
      (uniformFinMeasure (p.den ^ n * q.den ^ n)).real (cylinderEvent (eventA' p q n) Y X) ≥
      1 - 2 * Real.exp (-2 * a ^ 2 / (X.card : ℝ)) :=
  largeDeviation_of_iIndepSet (iIndepSet_eventA' (p := p) hq0 hq1 n)
    (fun _ ↦ MeasurableSet.of_discrete) (by exact_mod_cast hq0.le) (by exact_mod_cast hq1)
    (uniformFinMeasure_eventA' (p := p) hq0 hq1 n) hX ha

/-- **Theorem 2.2(3)**: large-deviation bound for the cylinder events
$C_{Y, X}$. -/
theorem largeDeviation_C {p q : ℚ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (n : ℕ) {X : Finset (Fin n)} (hX : 1 ≤ X.card) {a : ℝ} (ha : 0 < a) :
    ∑ Y ∈ X.powerset.filter (fun Y ↦ |(Y.card : ℝ) - (p : ℝ) * (q : ℝ) * (X.card : ℝ)| ≤ a),
      (uniformFinMeasure (p.den ^ n * q.den ^ n)).real (cylinderEvent (eventC p q n) Y X) ≥
      1 - 2 * Real.exp (-2 * a ^ 2 / (X.card : ℝ)) := by
  have hpq1 : (p : ℝ) * (q : ℝ) ≤ 1 := by
    calc (p : ℝ) * (q : ℝ)
      _ ≤ 1 * 1 := mul_le_mul (by exact_mod_cast hp1) (by exact_mod_cast hq1)
          (by exact_mod_cast hq0.le) zero_le_one
      _ = 1 := mul_one 1
  exact largeDeviation_of_iIndepSet (iIndepSet_eventC hp0 hp1 hq0 hq1 n)
    (fun _ ↦ MeasurableSet.of_discrete)
    (mul_nonneg (by exact_mod_cast hp0.le) (by exact_mod_cast hq0.le)) hpq1
    (uniformFinMeasure_eventC hp0 hp1 hq0 hq1 n) hX ha

/-! ### Proposition 2.1: Concentration of detected error counts -/

private lemma concentration_from_cylinder_bound {M N n : ℕ} [NeZero (M * N)]
    (E : Fin n → Set (Fin (M * N))) [∀ j i, Decidable (j ∈ E i)]
    (countOf : Fin (M * N) → ℕ)
    (X : Finset (Fin n)) (hcount : ∀ j, countOf j = (X.filter (fun i ↦ j ∈ E i)).card)
    (r a : ℝ) :
    (((M * N : ℕ) : ℝ))⁻¹ *
      ((Finset.univ.filter (fun j : Fin (M * N) ↦
        |(countOf j : ℝ) - r * (X.card : ℝ)| ≤ a)).card : ℝ) =
      ∑ Y ∈ X.powerset.filter (fun Y ↦ |(Y.card : ℝ) - r * (X.card : ℝ)| ≤ a),
        (uniformFinMeasure (M * N)).real (cylinderEvent E Y X) := by
  classical
  let Good : Finset (Finset (Fin n)) :=
    X.powerset.filter (fun Y ↦ |(Y.card : ℝ) - r * (X.card : ℝ)| ≤ a)
  have hdisj : (Good : Set (Finset (Fin n))).PairwiseDisjoint (cylinderEvent E · X) := by
    intro Y₁ hY₁ Y₂ hY₂ hne
    change Disjoint (cylinderEvent E Y₁ X) (cylinderEvent E Y₂ X)
    rw [Set.disjoint_left]
    intro j hj₁ hj₂
    have hsub₁ : Y₁ ⊆ X := Finset.mem_powerset.mp (Finset.mem_filter.mp hY₁).1
    have hsub₂ : Y₂ ⊆ X := Finset.mem_powerset.mp (Finset.mem_filter.mp hY₂).1
    apply hne
    ext i
    constructor
    · intro hi
      exact ((mem_cylinderEvent_iff hsub₂).mp hj₂ i (hsub₁ hi)).mp
        (((mem_cylinderEvent_iff hsub₁).mp hj₁ i (hsub₁ hi)).mpr hi)
    · intro hi
      exact ((mem_cylinderEvent_iff hsub₁).mp hj₁ i (hsub₂ hi)).mp
        (((mem_cylinderEvent_iff hsub₂).mp hj₂ i (hsub₂ hi)).mpr hi)
  have hunion : (⋃ Y ∈ Good, cylinderEvent E Y X) =
      {j : Fin (M * N) | |(countOf j : ℝ) - r * (X.card : ℝ)| ≤ a} := by
    ext j
    simp only [Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq, Good, Finset.mem_filter,
      Finset.mem_powerset]
    constructor
    · rintro ⟨Y, ⟨hYX, hY_bound⟩, hjY⟩
      have hfilter_eq : X.filter (fun i ↦ j ∈ E i) = Y := by
        ext i
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨hiX, hji⟩ ↦ ((mem_cylinderEvent_iff hYX).mp hjY i hiX).mp hji,
          fun hiY ↦ ⟨hYX hiY, ((mem_cylinderEvent_iff hYX).mp hjY i (hYX hiY)).mpr hiY⟩⟩
      rw [hcount j, hfilter_eq]
      exact hY_bound
    · intro hj
      let Yj : Finset (Fin n) := X.filter (fun i ↦ j ∈ E i)
      have hYj_sub : Yj ⊆ X := Finset.filter_subset _ _
      refine ⟨Yj, ⟨hYj_sub, by simpa [Yj, hcount j] using hj⟩, ?_⟩
      rw [mem_cylinderEvent_iff hYj_sub]
      intro i hi
      simp [Yj, hi]
  rw [← measureReal_biUnion_finset hdisj (fun _ _ ↦ MeasurableSet.of_discrete), hunion,
    uniformFinMeasure_real_setOf]

/-- **Proposition 2.1(1)**: for any text $\overline{t} \in B_n$ with
$\|\overline{t}\| = m \ge 1$ errors and any $a > 0$, the first proofreader's detected error count
lies within $a$ of $pm$ in at least a $1 - 2\exp(-2a^2 / m)$ fraction of the $MN$ paired runs. -/
theorem concentration_first_proofreader {p q : ℚ} (hp0 : 0 < p) (hp1 : p ≤ 1) (n : ℕ)
    (t : Fin n → Fin 2) (hm : 1 ≤ hammingWeight t) {a : ℝ} (ha : 0 < a) :
    (((p.den ^ n * q.den ^ n : ℕ) : ℝ))⁻¹ *
      ((Finset.univ.filter (fun j : Fin (p.den ^ n * q.den ^ n) ↦
        |(hammingWeight (coordProd ((canonicalTwoProofreaders p q n).runs j).1 t) : ℝ) -
          (p : ℝ) * (hammingWeight t : ℝ)| ≤ a)).card : ℝ) ≥
      1 - 2 * Real.exp (-2 * a ^ 2 / (hammingWeight t : ℝ)) := by
  let X : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ t i = 1)
  have hX_card : X.card = hammingWeight t := (hammingWeight_eq_card_ones t).symm
  have hX_pos : 1 ≤ X.card := hX_card ▸ hm
  have hcount : ∀ j : Fin (p.den ^ n * q.den ^ n),
      hammingWeight (coordProd ((canonicalTwoProofreaders p q n).runs j).1 t) =
        (X.filter (fun i ↦ j ∈ eventA p q n i)).card :=
    fun j ↦ hammingWeight_coordProd_eq_card _ t
  rw [← hX_card, concentration_from_cylinder_bound (eventA p q n) _ X hcount (p : ℝ) a]
  exact largeDeviation_A (q := q) hp0 hp1 n hX_pos ha

/-- **Proposition 2.1(2)**: for any text $\overline{t} \in B_n$ with
$\|\overline{t}\| = m \ge 1$ errors and any $a > 0$, the second proofreader's detected error count
lies within $a$ of $qm$ in at least a $1 - 2\exp(-2a^2 / m)$ fraction of the $MN$ paired runs. -/
theorem concentration_second_proofreader {p q : ℚ} (hq0 : 0 < q) (hq1 : q ≤ 1) (n : ℕ)
    (t : Fin n → Fin 2) (hm : 1 ≤ hammingWeight t) {a : ℝ} (ha : 0 < a) :
    (((p.den ^ n * q.den ^ n : ℕ) : ℝ))⁻¹ *
      ((Finset.univ.filter (fun j : Fin (p.den ^ n * q.den ^ n) ↦
        |(hammingWeight (coordProd ((canonicalTwoProofreaders p q n).runs j).2 t) : ℝ) -
          (q : ℝ) * (hammingWeight t : ℝ)| ≤ a)).card : ℝ) ≥
      1 - 2 * Real.exp (-2 * a ^ 2 / (hammingWeight t : ℝ)) := by
  let X : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ t i = 1)
  have hX_card : X.card = hammingWeight t := (hammingWeight_eq_card_ones t).symm
  have hX_pos : 1 ≤ X.card := hX_card ▸ hm
  have hcount : ∀ j : Fin (p.den ^ n * q.den ^ n),
      hammingWeight (coordProd ((canonicalTwoProofreaders p q n).runs j).2 t) =
        (X.filter (fun i ↦ j ∈ eventA' p q n i)).card :=
    fun j ↦ hammingWeight_coordProd_eq_card _ t
  rw [← hX_card, concentration_from_cylinder_bound (eventA' p q n) _ X hcount (q : ℝ) a]
  exact largeDeviation_A' (p := p) hq0 hq1 n hX_pos ha

/-- **Proposition 2.1(3)**: for any text $\overline{t} \in B_n$ with
$\|\overline{t}\| = m \ge 1$ errors and any $a > 0$, the jointly detected error count
$\|P(\overline{s}_{v_j}, P(\overline{u}_{w_j}, \overline{t}))\|$ lies within $a$ of $pqm$ in at
least a $1 - 2\exp(-2a^2 / m)$ fraction of the $MN$ paired runs. -/
theorem concentration_joint_proofreaders {p q : ℚ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (n : ℕ) (t : Fin n → Fin 2)
    (hm : 1 ≤ hammingWeight t) {a : ℝ} (ha : 0 < a) :
    (((p.den ^ n * q.den ^ n : ℕ) : ℝ))⁻¹ *
      ((Finset.univ.filter (fun j : Fin (p.den ^ n * q.den ^ n) ↦
        |(hammingWeight (coordProd ((canonicalTwoProofreaders p q n).runs j).1
          (coordProd ((canonicalTwoProofreaders p q n).runs j).2 t)) : ℝ) -
          (p : ℝ) * (q : ℝ) * (hammingWeight t : ℝ)| ≤ a)).card : ℝ) ≥
      1 - 2 * Real.exp (-2 * a ^ 2 / (hammingWeight t : ℝ)) := by
  let X : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ t i = 1)
  have hX_card : X.card = hammingWeight t := (hammingWeight_eq_card_ones t).symm
  have hX_pos : 1 ≤ X.card := hX_card ▸ hm
  have hcount : ∀ j : Fin (p.den ^ n * q.den ^ n),
      hammingWeight (coordProd ((canonicalTwoProofreaders p q n).runs j).1
        (coordProd ((canonicalTwoProofreaders p q n).runs j).2 t)) =
        (X.filter (fun i ↦ j ∈ eventC p q n i)).card :=
    fun j ↦ hammingWeight_coordProd_nested_eq_card _ _ t
  rw [← hX_card, concentration_from_cylinder_bound (eventC p q n) _ X hcount ((p : ℝ) * (q : ℝ)) a]
  exact largeDeviation_C hp0 hp1 hq0 hq1 n hX_pos ha

end Papers.arxiv_2506_11358
