module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lóránt Nagy, Miklós Rásonyi, "On the
   utility problem in a market where price impact is transient", arXiv:2511.12093 (v2),
   https://arxiv.org/abs/2511.12093v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_12093.TerminalStep

/-!
# Backward Dynamic Programming and Existence of Optimal Strategies

Formalizes Section 5 (`\label{dyna}`, lines 1418–1577) and `Theorem \ref{main}` (lines 244–250)
of Lóránt Nagy and Miklós Rásonyi, *"On the utility problem in a market where price impact is
transient"* (`arXiv:2511.12093v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_12093.ae_eq_integral_of_isTrivialSigmaAlgebra`: any integrable random
  variable measurable with respect to a $P$-trivial sub-$\sigma$-algebra is almost surely constant
  and equal to its expectation.
* `Papers.arxiv_2511_12093.exists_dynamicProgramming_values`: constructs the backward dynamic
  programming value functions $\tilde{G}_0, \ldots, \tilde{G}_{T-1}$, upper envelopes
  $\hat{G}_0, \ldots, \hat{G}_{T-1}$, and conditional expectation versions $L_0, \ldots, L_{T-2}$
  (`\eqref{okt3}`, `\eqref{pairs}`).
* `Papers.arxiv_2511_12093.exists_optimal_liquidatingStrategy`,
  `Papers.arxiv_2511_12093.exists_optimal_liquidatingStrategy_integral`,
  `Papers.arxiv_2511_12093.exists_optimal_liquidatingStrategy_with_valueZero`: main existence
  theorem (`Theorem \ref{main}`, `\eqref{arvaszamar}`, `\eqref{csapzottmacska}`), constructing
  for every initial capital $z \in \mathbb{R}$ a liquidating strategy $X^*(z) \in \mathcal{A}_0$
  maximizing both extended-real and Bochner-integral expected utility over $\mathcal{A}_0$, and
  equating the indirect utility $\bar{u}(z)$ with $\tilde{G}_0(z)$.

## Source correspondence

Corresponds to `impfin.tex` (`arXiv:2511.12093v2`), Section 2
(`Theorem \ref{main}`, lines 244–250) and Section 5 (`\label{dyna}`, lines 1418–1577):
* Lines 1418–1496 (`\eqref{okt3}`, `\eqref{pairs}`): `exists_dynamicProgramming_values`.
* Lines 1495 and 1554 (`\mathcal{F}_0` triviality): `ae_eq_integral_of_isTrivialSigmaAlgebra`.
* Lines 1517–1577 (`\eqref{arvaszamar}`, `\eqref{csapzottmacska}`) and `Theorem \ref{main}`:
  `exists_optimal_liquidatingStrategy`, `exists_optimal_liquidatingStrategy_integral`,
  `exists_optimal_liquidatingStrategy_with_valueZero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_12093

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### 1. Almost-Sure Constancy on $P$-Trivial $\sigma$-Algebras -/

section TrivialSigmaAlgebra

variable {Ω : Type*}

/-- Any `P`-integrable random variable measurable with respect to a `P`-trivial sub-`σ`-algebra
`m₀ ≤ mΩ` is `P`-almost surely equal to its expectation `∫ ω, f ω ∂P`. -/
theorem ae_eq_integral_of_isTrivialSigmaAlgebra {mΩ m₀ : MeasurableSpace Ω}
    {P : @Measure Ω mΩ} [IsProbabilityMeasure P] (hm₀ : m₀ ≤ mΩ)
    (htriv : IsTrivialSigmaAlgebra P m₀) {f : Ω → ℝ}
    (hf_meas : Measurable[m₀] f) (hf_int : Integrable f P) :
    f =ᵐ[P] fun _ ↦ ∫ ω, f ω ∂P := by
  let μ : ℝ := ∫ ω, f ω ∂P
  have h_lower : ∀ q : ℚ, (q : ℝ) < μ → ∀ᵐ ω ∂P, (q : ℝ) < f ω := by
    intro q hq
    let S : Set Ω := {ω : Ω | f ω ≤ (q : ℝ)}
    have hS_meas : MeasurableSet[m₀] S := hf_meas measurableSet_Iic
    rcases (isTrivialSigmaAlgebra_iff P m₀).mp htriv S hS_meas with h0 | h1
    · rw [ae_iff]
      have h_compl : {ω : Ω | ¬ (q : ℝ) < f ω} = S := by
        ext ω
        simp [S]
      rw [h_compl, h0]
    · have h_ae_le : f ≤ᵐ[P] fun _ : Ω ↦ (q : ℝ) := by
        rw [Filter.EventuallyLE, ae_iff]
        have h_eq : {ω : Ω | ¬ f ω ≤ (q : ℝ)} = Sᶜ := by
          ext ω
          simp [S]
        rw [h_eq, prob_compl_eq_one_sub (μ := P) (hm₀ _ hS_meas : @MeasurableSet Ω mΩ S), h1,
          tsub_self]
      have h_int_le : μ ≤ (q : ℝ) := by
        have h1' := integral_mono_ae hf_int (integrable_const (q : ℝ)) h_ae_le
        simpa [μ] using h1'
      exact False.elim (not_lt_of_ge h_int_le hq)
  have h_upper : ∀ q : ℚ, μ < (q : ℝ) → ∀ᵐ ω ∂P, f ω ≤ (q : ℝ) := by
    intro q hq
    let S : Set Ω := {ω : Ω | f ω ≤ (q : ℝ)}
    have hS_meas : MeasurableSet[m₀] S := hf_meas measurableSet_Iic
    rcases (isTrivialSigmaAlgebra_iff P m₀).mp htriv S hS_meas with h0 | h1
    · have h_ae_ge : (fun _ : Ω ↦ (q : ℝ)) ≤ᵐ[P] f := by
        rw [Filter.EventuallyLE, ae_iff]
        have h_sub : {ω : Ω | ¬ (q : ℝ) ≤ f ω} ⊆ S := fun ω hω ↦ le_of_not_ge hω
        exact measure_mono_null h_sub h0
      have h_int_ge : (q : ℝ) ≤ μ := by
        have h1' := integral_mono_ae (integrable_const (q : ℝ)) hf_int h_ae_ge
        simpa [μ] using h1'
      exact False.elim (not_lt_of_ge h_int_ge hq)
    · rw [ae_iff]
      have h_eq : {ω : Ω | ¬ f ω ≤ (q : ℝ)} = Sᶜ := by
        ext ω
        simp [S]
      rw [h_eq, prob_compl_eq_one_sub (μ := P) (hm₀ _ hS_meas : @MeasurableSet Ω mΩ S), h1,
        tsub_self]
  have h_rat :
      ∀ᵐ ω ∂P, ∀ q : ℚ, ((q : ℝ) < μ → (q : ℝ) < f ω) ∧ (μ < (q : ℝ) → f ω ≤ (q : ℝ)) := by
    rw [ae_all_iff]
    intro q
    by_cases h1 : (q : ℝ) < μ
    · exact (h_lower q h1).mono fun _ hω ↦ ⟨fun _ ↦ hω, fun h2 ↦ False.elim (lt_asymm h1 h2)⟩
    · by_cases h2 : μ < (q : ℝ)
      · exact (h_upper q h2).mono fun _ hω ↦ ⟨fun h1' ↦ False.elim (h1 h1'), fun _ ↦ hω⟩
      · exact Eventually.of_forall fun _ ↦
          ⟨fun h1' ↦ False.elim (h1 h1'), fun h2' ↦ False.elim (h2 h2')⟩
  filter_upwards [h_rat] with ω hω
  refine le_antisymm ?_ ?_
  · refine le_of_forall_lt_rat_imp_le fun q hq ↦ (hω q).2 hq
  · by_contra! hlt
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    exact not_lt_of_ge ((hω q).1 hq2).le hq1

end TrivialSigmaAlgebra

/-! ### 2. Backward Dynamic Programming Induction (`\eqref{okt3}`, `\eqref{pairs}`) -/

section BackwardInduction

variable {Ω : Type*}

private structure BackwardStepData {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} (M : TransientMarket P ℱ) (C : ℝ) (d : ℕ) where
  G : Ω → ℝ → (Fin (d + 1) → ℝ) → ℝ
  Gbar : Ω → ℝ → ℝ
  hA1 : HasStepRegularity P d (ℱ (d + 1)) G
  hA2 : HasStepUpperEnvelope P d C G Gbar
  hA3 : HasStepLowerBound P M d (ℱ (d + 1)) G
  h_le_C : ∀ (ω : Ω) (x : ℝ) (j : Fin (d + 1) → ℝ), G ω x j ≤ C

private def BackwardStepData.castDim {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {M : TransientMarket P ℱ} {C : ℝ} {d₁ d₂ : ℕ} (h : d₁ = d₂)
    (data : BackwardStepData M C d₁) : BackwardStepData M C d₂ := by
  subst h
  exact data

private lemma stepBackward {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} [ℱ.IsComplete P]
    {M : TransientMarket P ℱ} {C : ℝ} {d' : ℕ} (hd : (d' + 1) + 1 < M.T)
    (data : BackwardStepData M C (d' + 1)) :
    ∃ (L : Ω → ℝ → (Fin (d' + 1) → ℝ) → ℝ → ℝ)
      (prev : BackwardStepData M C d'),
      IsCondExpVersion M (d' + 1) (ℱ (d' + 1)) data.G L ∧
      IsPointwiseEssSupVersion P (d' + 1) (ℱ (d' + 1)) (ℱ.le (d' + 1)) L prev.G := by
  have hd_lt : d' + 1 < M.T := Nat.lt_of_succ_lt hd
  have hℋ𝒢 : ℱ (d' + 1) ≤ ℱ ((d' + 1) + 1) := ℱ.mono (Nat.le_succ (d' + 1))
  have h𝒢m : ℱ ((d' + 1) + 1) ≤ mΩ := ℱ.le ((d' + 1) + 1)
  have hℋ_null : ∀ s : Set Ω, P s = 0 → MeasurableSet[ℱ (d' + 1)] s := fun s hs ↦
    Filtration.IsComplete.measurableSet_of_null hs (d' + 1)
  obtain ⟨L, hL, _⟩ :=
    exists_continuous_condExpVersion hd_lt hℋ𝒢 h𝒢m data.hA1 data.hA2 data.hA3
  obtain ⟨G_raw, hG_raw⟩ :=
    exists_pointwise_essSup_condExpVersion hd_lt hℋ𝒢 h𝒢m hℋ_null data.hA1 data.hA2 data.hA3 hL
  let Ω_good : Set Ω := {ω : Ω | ∀ (x : ℝ) (j : Fin (d' + 1) → ℝ), G_raw ω x j ≤ C}
  have hΩ_good_ae : ∀ᵐ ω ∂P, ω ∈ Ω_good :=
    hG_raw.ae_le_const hd_lt hℋ𝒢 h𝒢m data.hA1 data.hA2 data.hA3 hL
  have hΩ_good_meas : MeasurableSet[ℱ (d' + 1)] Ω_good := by
    simpa only [compl_compl] using (hℋ_null (Ω_goodᶜ) (ae_iff.mp hΩ_good_ae)).compl
  let G_prev : Ω → ℝ → (Fin (d' + 1) → ℝ) → ℝ := fun ω x j ↦
    Ω_good.indicator (fun ω' ↦ G_raw ω' x j) ω
  have hG_prev_meas : Measurable[(ℱ (d' + 1)).prod inferInstance]
      (fun p : Ω × ℝ × (Fin (d' + 1) → ℝ) ↦ G_prev p.1 p.2.1 p.2.2) := by
    have h_ind_eq :
        (fun p : Ω × ℝ × (Fin (d' + 1) → ℝ) ↦ G_prev p.1 p.2.1 p.2.2) =
          (Ω_good ×ˢ Set.univ).indicator (fun p ↦ G_raw p.1 p.2.1 p.2.2) := by
      ext p
      by_cases hp : p.1 ∈ Ω_good <;> simp [G_prev, hp]
    rw [h_ind_eq]
    exact hG_raw.measurable.indicator (hΩ_good_meas.prod MeasurableSet.univ)
  have hG_prev_cont :
      ∀ ω : Ω, Continuous (fun p : ℝ × (Fin (d' + 1) → ℝ) ↦ G_prev ω p.1 p.2) :=
    fun ω ↦ by
      by_cases hω : ω ∈ Ω_good
      · have h_fn : (fun p : ℝ × (Fin (d' + 1) → ℝ) ↦ G_prev ω p.1 p.2) =
            fun p : ℝ × (Fin (d' + 1) → ℝ) ↦ G_raw ω p.1 p.2 :=
          funext fun _ ↦ Set.indicator_of_mem hω _
        rw [h_fn]
        exact hG_raw.continuous ω
      · have h_fn : (fun p : ℝ × (Fin (d' + 1) → ℝ) ↦ G_prev ω p.1 p.2) = 0 :=
          funext fun _ ↦ Set.indicator_of_notMem hω _
        rw [h_fn]
        exact continuous_const
  have hG_prev_mono :
      ∀ (ω : Ω) (j : Fin (d' + 1) → ℝ), Monotone (fun x : ℝ ↦ G_prev ω x j) :=
    fun ω j x₁ x₂ hx ↦ by
      by_cases hω : ω ∈ Ω_good
      · simpa only [G_prev, Set.indicator_of_mem hω] using hG_raw.monotone ω j hx
      · simp [G_prev, Set.indicator_of_notMem hω]
  have hG_prev_le_C : ∀ (ω : Ω) (x : ℝ) (j : Fin (d' + 1) → ℝ), G_prev ω x j ≤ C :=
    fun ω x j ↦ by
      by_cases hω : ω ∈ Ω_good
      · simpa only [G_prev, Set.indicator_of_mem hω] using hω x j
      · simp only [G_prev, Set.indicator_of_notMem hω]
        exact data.hA2.C_pos.le
  have hG_prev_ess :
      IsPointwiseEssSupVersion P (d' + 1) (ℱ (d' + 1)) (ℱ.le (d' + 1)) L G_prev := by
    refine (isPointwiseEssSupVersion_iff P (d' + 1) (ℱ (d' + 1)) (ℱ.le (d' + 1)) L G_prev).mpr
      ⟨hG_prev_meas, hG_prev_cont, hG_prev_mono, fun x j ↦ ?_⟩
    have h_ae_trim :
        (fun ω ↦ G_raw ω x j) =ᵐ[P.trim (ℱ.le (d' + 1))] fun ω ↦ G_prev ω x j := by
      rw [Filter.EventuallyEq, ae_iff, trim_measurableSet_eq (ℱ.le (d' + 1))]
      · have h_sub : {ω : Ω | ¬ G_raw ω x j = G_prev ω x j} ⊆ Ω_goodᶜ := fun ω hω hgood ↦
          hω (by simp [G_prev, Set.indicator_of_mem hgood])
        exact measure_mono_null h_sub (ae_iff.mp hΩ_good_ae)
      · exact (measurableSet_eq_fun
          (hG_raw.measurable_comp measurable_const measurable_const)
          (hG_prev_meas.comp
            (measurable_id.prodMk (measurable_const.prodMk measurable_const)))).compl
    exact (hG_raw.isFamilyEssSup x j).congr_ae h_ae_trim
  obtain ⟨Gbar_prev, hA2_prev⟩ :=
    hG_prev_ess.hasStepUpperEnvelope hd_lt hℋ𝒢 h𝒢m data.hA1 data.hA2 data.hA3 hL
  have hA3_prev : HasStepLowerBound P M d' (ℱ (d' + 1)) G_prev :=
    hG_prev_ess.hasStepLowerBound hd_lt le_rfl hℋ𝒢 h𝒢m data.hA1 data.hA2 data.hA3 hL
  exact ⟨L, ⟨G_prev, Gbar_prev, hG_prev_ess.hasStepRegularity, hA2_prev, hA3_prev, hG_prev_le_C⟩,
    hL, hG_prev_ess⟩

private lemma exists_backwardData_chain {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} [ℱ.IsComplete P]
    {M : TransientMarket P ℱ} {C : ℝ} (init : BackwardStepData M C (M.T - 2)) :
    ∃ (G_step : ∀ (d : ℕ), d ≤ M.T - 2 → BackwardStepData M C d)
      (L_step : ∀ (d : ℕ), d < M.T - 2 → Ω → ℝ → (Fin (d + 1) → ℝ) → ℝ → ℝ),
      G_step (M.T - 2) le_rfl = init ∧
      ∀ (d : ℕ) (hd : d < M.T - 2),
        IsCondExpVersion M (d + 1) (ℱ (d + 1)) (G_step (d + 1) hd).G (L_step d hd) ∧
        IsPointwiseEssSupVersion P (d + 1) (ℱ (d + 1)) (ℱ.le (d + 1))
          (L_step d hd) (G_step d (Nat.le_of_lt hd)).G := by
  have h_two : 2 ≤ M.T := M.two_le_T
  let d₀ : ℕ := M.T - 2
  have h_rec : ∀ (k : ℕ) (hk : k ≤ d₀),
      ∃ (seq : ∀ (r : ℕ) (hr : r ≤ k), BackwardStepData M C (d₀ - r))
        (lseq : ∀ (r : ℕ) (hr : r < k), Ω → ℝ → (Fin ((d₀ - (r + 1)) + 1) → ℝ) → ℝ → ℝ),
        seq 0 (Nat.zero_le k) = init ∧
        ∀ (r : ℕ) (hr : r < k),
          ∃ (h_eq : d₀ - r = (d₀ - (r + 1)) + 1),
            IsCondExpVersion M ((d₀ - (r + 1)) + 1) (ℱ ((d₀ - (r + 1)) + 1))
              ((seq r (Nat.le_of_lt hr)).castDim h_eq).G (lseq r hr) ∧
            IsPointwiseEssSupVersion P ((d₀ - (r + 1)) + 1) (ℱ ((d₀ - (r + 1)) + 1))
              (ℱ.le ((d₀ - (r + 1)) + 1))
              (lseq r hr) (seq (r + 1) hr).G := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun r hr ↦ (Nat.eq_zero_of_le_zero hr) ▸ init,
        fun r hr ↦ False.elim (Nat.not_lt_zero r hr), rfl,
        fun r hr ↦ False.elim (Nat.not_lt_zero r hr)⟩
    | succ k ih =>
      intro hk
      obtain ⟨seq, lseq, hseq0, hseq_step⟩ := ih (Nat.le_of_succ_le hk)
      have h_eq_k : d₀ - k = (d₀ - (k + 1)) + 1 := by omega
      have h_dim_lt : ((d₀ - (k + 1)) + 1) + 1 < M.T := by omega
      obtain ⟨L_k, prev_k, hLk, hprev_k⟩ :=
        stepBackward h_dim_lt ((seq k le_rfl).castDim h_eq_k)
      refine ⟨fun r hr ↦ if hlt : r ≤ k then seq r hlt else (by
          have hr_eq : r = k + 1 := by omega
          exact hr_eq ▸ prev_k),
        fun r hr ↦ if hlt : r < k then lseq r hlt else (by
          have hr_eq : r = k := by omega
          exact hr_eq ▸ L_k), ?_, ?_⟩
      · simp [hseq0]
      · intro r hr
        by_cases hlt : r < k
        · obtain ⟨heq_r, hL_r, hP_r⟩ := hseq_step r hlt
          have h_r_le : r ≤ k := Nat.le_of_lt hlt
          have h_r1_le : r + 1 ≤ k := hlt
          refine ⟨heq_r, ?_, ?_⟩
          · simpa only [hlt, h_r_le, ↓reduceDIte] using hL_r
          · simpa only [hlt, h_r1_le, ↓reduceDIte] using hP_r
        · have hr_eq : r = k := by omega
          subst hr_eq
          refine ⟨h_eq_k, ?_, ?_⟩
          · simp only [lt_irrefl, le_rfl, ↓reduceDIte]
            exact hLk
          · simp only [lt_irrefl, Nat.not_succ_le_self, ↓reduceDIte]
            exact hprev_k
  obtain ⟨seq, lseq, hseq0, hseq_step⟩ := h_rec d₀ le_rfl
  let G_step : ∀ (d : ℕ), d ≤ d₀ → BackwardStepData M C d := fun d hd ↦
    (seq (d₀ - d) (by omega)).castDim (by omega)
  let L_step : ∀ (d : ℕ), d < d₀ → Ω → ℝ → (Fin (d + 1) → ℝ) → ℝ → ℝ := fun d hd ↦
    by
      have h_idx : (d₀ - ((d₀ - (d + 1)) + 1)) + 1 = d + 1 := by omega
      exact h_idx ▸ lseq (d₀ - (d + 1)) (by omega)
  refine ⟨G_step, L_step, ?_, ?_⟩
  · dsimp only [G_step]
    have h_seq_0 : ∀ (r : ℕ) (hr0 : r = 0) (hr : r ≤ d₀) (hd0 : d₀ - r = d₀),
        (seq r hr).castDim hd0 = seq 0 (Nat.zero_le d₀) := by
      intro r hr0 hr hd0
      subst hr0
      rfl
    rw [h_seq_0 (d₀ - d₀) (Nat.sub_self d₀) (by omega) (by omega), hseq0]
  · intro d hd
    obtain ⟨heq_r, hL_r, hP_r⟩ := hseq_step (d₀ - (d + 1)) (by omega)
    have h2 : d₀ - (d₀ - (d + 1)) = d + 1 := by omega
    have h3 : d₀ - ((d₀ - (d + 1)) + 1) = d := by omega
    have h3' : d₀ - (d₀ - d) = d := by omega
    have h_idx_r : (d₀ - (d + 1)) + 1 = d₀ - d := by omega
    have h_step_transport :
        ∀ (k₁ k₂ k₃ : ℕ)
          (hm₁ : k₁ = d + 1) (hm₂ : k₂ = d) (hm₃ : k₃ = d) (heq : k₁ = k₂ + 1)
          (x₁ : BackwardStepData M C k₁) (x₂ : BackwardStepData M C k₂)
          (x₃ : BackwardStepData M C k₃) (hx₂₃ : x₂ = (hm₂.trans hm₃.symm) ▸ x₃)
          (L₁ : Ω → ℝ → (Fin (k₂ + 1) → ℝ) → ℝ → ℝ),
          IsCondExpVersion M (k₂ + 1) (ℱ (k₂ + 1)) (x₁.castDim heq).G L₁ →
          IsPointwiseEssSupVersion P (k₂ + 1) (ℱ (k₂ + 1)) (ℱ.le (k₂ + 1)) L₁ x₂.G →
          IsCondExpVersion M (d + 1) (ℱ (d + 1)) (x₁.castDim hm₁).G ((congrArg (· + 1) hm₂) ▸ L₁) ∧
          IsPointwiseEssSupVersion P (d + 1) (ℱ (d + 1)) (ℱ.le (d + 1))
            ((congrArg (· + 1) hm₂) ▸ L₁) (x₃.castDim hm₃).G := by
      intro k₁ k₂ k₃ hm₁ hm₂ hm₃ heq x₁ x₂ x₃ hx₂₃ L₁ hL1 hP1
      subst hm₁ hm₂ hm₃
      cases hx₂₃
      exact ⟨hL1, hP1⟩
    have h_seq_23 :
        ∀ (a b : ℕ) (hab : a = b) (ha : a ≤ d₀) (hb : b ≤ d₀)
          (h_dim : d₀ - a = d₀ - b),
          seq a ha = h_dim ▸ seq b hb := by
      intro a b hab ha hb h_dim
      subst hab
      rfl
    have h_res := h_step_transport
      (d₀ - (d₀ - (d + 1))) (d₀ - ((d₀ - (d + 1)) + 1)) (d₀ - (d₀ - d))
      h2 h3 h3' heq_r
      (seq (d₀ - (d + 1)) (by omega))
      (seq ((d₀ - (d + 1)) + 1) (by omega))
      (seq (d₀ - d) (by omega))
      (h_seq_23 _ _ h_idx_r (by omega) (by omega) (h3.trans h3'.symm))
      (lseq (d₀ - (d + 1)) (by omega))
      hL_r hP_r
    dsimp only [G_step, L_step]
    exact h_res

/-- Constructs the full backward dynamic programming value-function tower `G_val`
($\tilde{G}_0, \ldots, \tilde{G}_{T-1}$), upper envelopes `Gbar_val`
($\hat{G}_0, \ldots, \hat{G}_{T-1}$), and one-step conditional expectation versions `L_val`
($L_0, \ldots, L_{T-2}$) satisfying `\eqref{okt3}` and `\eqref{pairs}`. -/
theorem exists_dynamicProgramming_values {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} (M : TransientMarket P ℱ)
    [ℱ.IsComplete P] {u : ℝ → ℝ} (hu : IsAdmissibleUtility M u)
    (hδ : HasDepthLowerBound M) :
    ∃ (C : ℝ)
      (G_val : ∀ (d : ℕ), d ≤ M.T - 1 → Ω → ℝ → (Fin d → ℝ) → ℝ)
      (Gbar_val : ∀ (d : ℕ), d ≤ M.T - 1 → Ω → ℝ → ℝ)
      (L_val : ∀ (d : ℕ), d ≤ M.T - 2 → Ω → ℝ → (Fin d → ℝ) → ℝ → ℝ),
      0 < C ∧
      (∀ (d : ℕ) (hd : d ≤ M.T - 1) (ω : Ω) (x : ℝ) (j : Fin d → ℝ),
        G_val d hd ω x j ≤ C) ∧
      (∀ (d : ℕ) (hd : d + 2 ≤ M.T),
        HasStepRegularity P d (ℱ (d + 1)) (G_val (d + 1) (by omega)) ∧
        HasStepUpperEnvelope P d C (G_val (d + 1) (by omega)) (Gbar_val (d + 1) (by omega)) ∧
        HasStepLowerBound P M d (ℱ (d + 1)) (G_val (d + 1) (by omega)) ∧
        IsCondExpVersion M d (ℱ d) (G_val (d + 1) (by omega)) (L_val d (by omega)) ∧
        IsPointwiseEssSupVersion P d (ℱ d) (ℱ.le d) (L_val d (by omega)) (G_val d (by omega))) ∧
      ∀ {X : Ω → ℝ} {J : Ω → Fin ((M.T - 2) + 1) → ℝ},
        Measurable[ℱ (M.T - 1)] X → Measurable[ℱ (M.T - 1)] J →
        expectedUtility P (fun ω ↦ terminalLiquidationPayoff M u ω (X ω) (J ω)) =
          expectedUtility P (fun ω ↦
            G_val ((M.T - 2) + 1) (by have := M.two_le_T; omega) ω (X ω) (J ω)) := by
  have h_two : 2 ≤ M.T := M.two_le_T
  let d₀ : ℕ := M.T - 2
  have hd0_eq : d₀ + 1 = M.T - 1 := by omega
  have hF_eq : ℱ (d₀ + 1) = ℱ (M.T - 1) := congrArg ℱ hd0_eq
  obtain ⟨G_pen, Ghat_pen, C, hC_pos, hA1_pen, hA2_pen, hA3_pen, hG_pen_le_C, h_pen_eu⟩ :=
    exists_penultimate_value M hu hδ
  have hA1_pen' : HasStepRegularity P d₀ (ℱ (d₀ + 1)) G_pen := hF_eq ▸ hA1_pen
  have hA3_pen' : HasStepLowerBound P M d₀ (ℱ (d₀ + 1)) G_pen := hF_eq ▸ hA3_pen
  let init : BackwardStepData M C d₀ :=
    ⟨G_pen, Ghat_pen, hA1_pen', hA2_pen, hA3_pen', hG_pen_le_C⟩
  obtain ⟨G_step, L_step, hG_init, h_chain⟩ := exists_backwardData_chain init
  let data0 : BackwardStepData M C 0 := G_step 0 (Nat.zero_le d₀)
  have h0_lt : 0 < M.T := M.one_le_T
  have hℋ𝒢0 : ℱ 0 ≤ ℱ 1 := ℱ.mono zero_le_one
  have h𝒢m0 : ℱ 1 ≤ mΩ := ℱ.le 1
  have hℋ0_null : ∀ s : Set Ω, P s = 0 → MeasurableSet[ℱ 0] s := fun s hs ↦
    Filtration.IsComplete.measurableSet_of_null hs 0
  obtain ⟨L_zero, hL_zero, _⟩ :=
    exists_continuous_condExpVersion h0_lt hℋ𝒢0 h𝒢m0 data0.hA1 data0.hA2 data0.hA3
  obtain ⟨G_zero_raw, hG_zero_raw⟩ :=
    exists_pointwise_essSup_condExpVersion h0_lt hℋ𝒢0 h𝒢m0 hℋ0_null
      data0.hA1 data0.hA2 data0.hA3 hL_zero
  let Ω_good0 : Set Ω := {ω : Ω | ∀ (x : ℝ) (j : Fin 0 → ℝ), G_zero_raw ω x j ≤ C}
  have hΩ0_ae : ∀ᵐ ω ∂P, ω ∈ Ω_good0 :=
    hG_zero_raw.ae_le_const h0_lt hℋ𝒢0 h𝒢m0 data0.hA1 data0.hA2 data0.hA3 hL_zero
  have hΩ0_meas : MeasurableSet[ℱ 0] Ω_good0 := by
    simpa only [compl_compl] using (hℋ0_null (Ω_good0ᶜ) (ae_iff.mp hΩ0_ae)).compl
  let G_zero : Ω → ℝ → (Fin 0 → ℝ) → ℝ := fun ω x j ↦
    Ω_good0.indicator (fun ω' ↦ G_zero_raw ω' x j) ω
  have hG_zero_meas : Measurable[(ℱ 0).prod inferInstance]
      (fun p : Ω × ℝ × (Fin 0 → ℝ) ↦ G_zero p.1 p.2.1 p.2.2) := by
    have h_ind_eq :
        (fun p : Ω × ℝ × (Fin 0 → ℝ) ↦ G_zero p.1 p.2.1 p.2.2) =
          (Ω_good0 ×ˢ Set.univ).indicator (fun p ↦ G_zero_raw p.1 p.2.1 p.2.2) := by
      ext p
      by_cases hp : p.1 ∈ Ω_good0 <;> simp [G_zero, hp]
    rw [h_ind_eq]
    exact hG_zero_raw.measurable.indicator (hΩ0_meas.prod MeasurableSet.univ)
  have hG_zero_cont : ∀ ω : Ω, Continuous (fun p : ℝ × (Fin 0 → ℝ) ↦ G_zero ω p.1 p.2) :=
    fun ω ↦ by
      by_cases hω : ω ∈ Ω_good0
      · have h_fn : (fun p : ℝ × (Fin 0 → ℝ) ↦ G_zero ω p.1 p.2) =
            fun p : ℝ × (Fin 0 → ℝ) ↦ G_zero_raw ω p.1 p.2 :=
          funext fun _ ↦ Set.indicator_of_mem hω _
        rw [h_fn]
        exact hG_zero_raw.continuous ω
      · have h_fn : (fun p : ℝ × (Fin 0 → ℝ) ↦ G_zero ω p.1 p.2) = 0 :=
          funext fun _ ↦ Set.indicator_of_notMem hω _
        rw [h_fn]
        exact continuous_const
  have hG_zero_mono : ∀ (ω : Ω) (j : Fin 0 → ℝ), Monotone (fun x : ℝ ↦ G_zero ω x j) :=
    fun ω j x₁ x₂ hx ↦ by
      by_cases hω : ω ∈ Ω_good0
      · simpa only [G_zero, Set.indicator_of_mem hω] using hG_zero_raw.monotone ω j hx
      · simp [G_zero, Set.indicator_of_notMem hω]
  have hG_zero_le_C : ∀ (ω : Ω) (x : ℝ) (j : Fin 0 → ℝ), G_zero ω x j ≤ C := fun ω x j ↦ by
    by_cases hω : ω ∈ Ω_good0
    · simpa only [G_zero, Set.indicator_of_mem hω] using hω x j
    · simp only [G_zero, Set.indicator_of_notMem hω]
      exact hC_pos.le
  have hG_zero_ess : IsPointwiseEssSupVersion P 0 (ℱ 0) (ℱ.le 0) L_zero G_zero := by
    refine (isPointwiseEssSupVersion_iff P 0 (ℱ 0) (ℱ.le 0) L_zero G_zero).mpr
      ⟨hG_zero_meas, hG_zero_cont, hG_zero_mono, fun x j ↦ ?_⟩
    have h_ae_trim :
        (fun ω ↦ G_zero_raw ω x j) =ᵐ[P.trim (ℱ.le 0)] fun ω ↦ G_zero ω x j := by
      rw [Filter.EventuallyEq, ae_iff, trim_measurableSet_eq (ℱ.le 0)]
      · have h_sub : {ω : Ω | ¬ G_zero_raw ω x j = G_zero ω x j} ⊆ Ω_good0ᶜ := fun ω hω hgood ↦
          hω (by simp [G_zero, Set.indicator_of_mem hgood])
        exact measure_mono_null h_sub (ae_iff.mp hΩ0_ae)
      · exact (measurableSet_eq_fun
          (hG_zero_raw.measurable_comp measurable_const measurable_const)
          (hG_zero_meas.comp
            (measurable_id.prodMk (measurable_const.prodMk measurable_const)))).compl
    exact (hG_zero_raw.isFamilyEssSup x j).congr_ae h_ae_trim
  let Gbar_zero : Ω → ℝ → ℝ := fun _ _ ↦ C
  let G_val : ∀ (d : ℕ), d ≤ M.T - 1 → Ω → ℝ → (Fin d → ℝ) → ℝ := fun d hd ↦
    match d with
    | 0 => G_zero
    | d' + 1 => (G_step d' (by omega)).G
  let Gbar_val : ∀ (d : ℕ), d ≤ M.T - 1 → Ω → ℝ → ℝ := fun d hd ↦
    match d with
    | 0 => Gbar_zero
    | d' + 1 => (G_step d' (by omega)).Gbar
  let L_val : ∀ (d : ℕ), d ≤ M.T - 2 → Ω → ℝ → (Fin d → ℝ) → ℝ → ℝ := fun d hd ↦
    match d with
    | 0 => L_zero
    | d' + 1 => L_step d' (by omega)
  refine ⟨C, G_val, Gbar_val, L_val, hC_pos, ?_, ?_, ?_⟩
  · intro d hd ω x j
    cases d with
    | zero => exact hG_zero_le_C ω x j
    | succ d' => exact (G_step d' (by omega)).h_le_C ω x j
  · intro d hd
    cases d with
    | zero => exact ⟨data0.hA1, data0.hA2, data0.hA3, hL_zero, hG_zero_ess⟩
    | succ d' =>
      obtain ⟨hL_d, hP_d⟩ := h_chain d' (by omega)
      exact ⟨(G_step (d' + 1) (by omega)).hA1, (G_step (d' + 1) (by omega)).hA2,
        (G_step (d' + 1) (by omega)).hA3, hL_d, hP_d⟩
  · intro X J hX hJ
    have hG_eq : G_val ((M.T - 2) + 1) (by have := M.two_le_T; omega) = G_pen := by
      change (G_step (M.T - 2) (by omega)).G = G_pen
      exact congrArg BackwardStepData.G hG_init
    rw [hG_eq]
    exact h_pen_eu hX hJ

end BackwardInduction

/-! ### 3. Forward Candidate Strategy and Main Existence Theorem (`Theorem \ref{main}`) -/

section ForwardOptimality

variable {Ω : Type*}

private noncomputable def prefixInnovationSum {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} (M : TransientMarket P ℱ) {d : ℕ}
    (J : Ω → Fin d → ℝ) (k : ℕ) (hk : k ≤ d) (ω : Ω) : ℝ :=
  ∑ r : Fin k, innovation M r.1 ω (fun i : Fin (r.1 + 1) ↦ J ω ⟨i.1, by omega⟩)

private lemma prefixInnovationSum_zero {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} (M : TransientMarket P ℱ) {d : ℕ}
    (J : Ω → Fin d → ℝ) (h0 : 0 ≤ d) (ω : Ω) :
    prefixInnovationSum M J 0 h0 ω = 0 := by
  simp [prefixInnovationSum]

private lemma prefixInnovationSum_succ {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} (M : TransientMarket P ℱ) {d : ℕ}
    (J : Ω → Fin d → ℝ) (k : ℕ) (hk : k + 1 ≤ d) (ω : Ω) :
    prefixInnovationSum M J (k + 1) hk ω =
      prefixInnovationSum M J k (Nat.le_of_succ_le hk) ω +
        innovation M k ω
          (Fin.snoc (α := fun _ ↦ ℝ)
            (fun i : Fin k ↦ J ω ⟨i.1, by omega⟩) (J ω ⟨k, hk⟩)) := by
  dsimp only [prefixInnovationSum]
  rw [Fin.sum_univ_castSucc]
  congr 1
  congr 1
  ext i
  refine Fin.lastCases ?_ (fun r ↦ ?_) i
  · simp
  · simp

private lemma prefixInnovationSum_snoc_of_le {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} (M : TransientMarket P ℱ) {d : ℕ}
    (J : Ω → Fin d → ℝ) (H : Ω → ℝ) (k : ℕ) (hk : k ≤ d) (ω : Ω) :
    prefixInnovationSum M (fun ω' ↦ Fin.snoc (α := fun _ ↦ ℝ) (J ω') (H ω')) k
        (Nat.le_succ_of_le hk) ω =
      prefixInnovationSum M J k hk ω := by
  dsimp only [prefixInnovationSum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  congr 1
  ext i
  have hi : i.1 < d := by omega
  have h_eq : (⟨i.1, by omega⟩ : Fin (d + 1)) = (⟨i.1, hi⟩ : Fin d).castSucc := rfl
  rw [h_eq, Fin.snoc_castSucc]

private lemma measurable_prefixInnovationSum {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} (M : TransientMarket P ℱ) {d : ℕ} (hd : d < M.T)
    {J : Ω → Fin d → ℝ} (hJ : Measurable[ℱ d] J) (k : ℕ) (hk : k ≤ d) :
    Measurable[ℱ d] (prefixInnovationSum M J k hk) := by
  have h_eq : prefixInnovationSum M J k hk =
      fun ω ↦ ∑ r : Fin k, innovation M r.1 ω (fun i : Fin (r.1 + 1) ↦ J ω ⟨i.1, by omega⟩) :=
    rfl
  rw [h_eq]
  refine Finset.measurable_sum Finset.univ fun r _ ↦ ?_
  have hr_lt : r.1 < M.T := by omega
  have h_joint : Measurable[(ℱ d).prod inferInstance]
      (fun p : Ω × (Fin (r.1 + 1) → ℝ) ↦ innovation M r.1 p.1 p.2) :=
    ((measurable_uncurry_of_continuous_of_measurable
      (fun ω ↦ continuous_innovation M r.1 ω)
      (fun v ↦ (measurable_innovation M hr_lt v).mono
        (ℱ.mono (by omega : r.1 + 1 ≤ d)) le_rfl)).comp
      (measurable_snd.prodMk measurable_fst))
  have h_sub_J : Measurable[ℱ d] (fun ω (i : Fin (r.1 + 1)) ↦ J ω ⟨i.1, by omega⟩) :=
    @measurable_pi_iff _ _ _ (ℱ d) _ _ |>.mpr fun i ↦
      (measurable_pi_apply (⟨i.1, by omega⟩ : Fin d)).comp hJ
  exact h_joint.comp (measurable_id.prodMk h_sub_J)

private lemma prefixInnovationSum_eq_cashAccount {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} (M : TransientMarket P ℱ) (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    prefixInnovationSum M
        (fun ω' (i : Fin k) ↦ strategyIncrement X ((i : ℕ) + 1) ω') k le_rfl ω =
      cashAccount M X k ω := by
  rw [cashAccount_eq_sum_innovation]
  dsimp only [prefixInnovationSum]
  rw [← Finset.sum_range fun r ↦
    innovation M r ω (fun i : Fin (r + 1) ↦ strategyIncrement X ((i : ℕ) + 1) ω)]

private structure CandidatePrefix {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} (M : TransientMarket P ℱ)
    (G_val : ∀ (d : ℕ), d ≤ M.T - 1 → Ω → ℝ → (Fin d → ℝ) → ℝ)
    (L_val : ∀ (d : ℕ), d ≤ M.T - 2 → Ω → ℝ → (Fin d → ℝ) → ℝ → ℝ)
    (z : ℝ) (d : ℕ) (hd : d ≤ M.T - 1) where
  J : Ω → Fin d → ℝ
  hJ_meas : Measurable[ℱ d] J
  hJ_step : ∀ (k : ℕ) (hk : k < d), Measurable[ℱ k] (fun ω ↦ J ω ⟨k, hk⟩)
  hJ_opt : ∀ (k : ℕ) (hk : k < d),
    ∀ᵐ ω ∂P,
      G_val k (by omega) ω (z + prefixInnovationSum M J k (Nat.le_of_lt hk) ω)
          (fun i : Fin k ↦ J ω ⟨i.1, by omega⟩) =
        L_val k (by omega) ω (z + prefixInnovationSum M J k (Nat.le_of_lt hk) ω)
          (fun i : Fin k ↦ J ω ⟨i.1, by omega⟩) (J ω ⟨k, hk⟩)

private lemma exists_candidatePrefix {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} [ℱ.IsComplete P]
    {M : TransientMarket P ℱ} (h_two : 2 ≤ M.T) {C : ℝ}
    {G_val : ∀ (d : ℕ), d ≤ M.T - 1 → Ω → ℝ → (Fin d → ℝ) → ℝ}
    {Gbar_val : ∀ (d : ℕ), d ≤ M.T - 1 → Ω → ℝ → ℝ}
    {L_val : ∀ (d : ℕ), d ≤ M.T - 2 → Ω → ℝ → (Fin d → ℝ) → ℝ → ℝ}
    (h_dp : ∀ (d : ℕ) (hd : d + 2 ≤ M.T),
      HasStepRegularity P d (ℱ (d + 1)) (G_val (d + 1) (by omega)) ∧
      HasStepUpperEnvelope P d C (G_val (d + 1) (by omega)) (Gbar_val (d + 1) (by omega)) ∧
      HasStepLowerBound P M d (ℱ (d + 1)) (G_val (d + 1) (by omega)) ∧
      IsCondExpVersion M d (ℱ d) (G_val (d + 1) (by omega)) (L_val d (by omega)) ∧
      IsPointwiseEssSupVersion P d (ℱ d) (ℱ.le d) (L_val d (by omega)) (G_val d (by omega)))
    (z : ℝ) :
    Nonempty (CandidatePrefix M G_val L_val z (M.T - 1) le_rfl) := by
  have h_ind : ∀ (d : ℕ) (hd : d ≤ M.T - 1),
      Nonempty (CandidatePrefix M G_val L_val z d hd) := by
    intro d
    induction d with
    | zero =>
      intro hd
      refine ⟨⟨fun _ i ↦ Fin.elim0 i, measurable_const,
        fun _ hk ↦ False.elim (Nat.not_lt_zero _ hk),
        fun _ hk ↦ False.elim (Nat.not_lt_zero _ hk)⟩⟩
    | succ d ih =>
      intro hd
      obtain ⟨pref⟩ := ih (Nat.le_of_succ_le hd)
      have hd_le2 : d + 2 ≤ M.T := by omega
      have hd_lt : d < M.T := by omega
      have hℋ𝒢 : ℱ d ≤ ℱ (d + 1) := ℱ.mono (Nat.le_succ d)
      have h𝒢m : ℱ (d + 1) ≤ mΩ := ℱ.le (d + 1)
      have hℋ_null : ∀ s : Set Ω, P s = 0 → MeasurableSet[ℱ d] s := fun s hs ↦
        Filtration.IsComplete.measurableSet_of_null hs d
      obtain ⟨hA1_d, hA2_d, hA3_d, hL_d, hG_d⟩ := h_dp d hd_le2
      let X_d : Ω → ℝ := fun ω ↦ z + prefixInnovationSum M pref.J d le_rfl ω
      have hXd_meas : Measurable[ℱ d] X_d :=
        measurable_const.add (measurable_prefixInnovationSum M hd_lt pref.hJ_meas d le_rfl)
      obtain ⟨H_opt, hH_opt_meas, h_opt_ae⟩ :=
        exists_optimal_action hd_lt hℋ𝒢 h𝒢m hℋ_null hA1_d hA2_d hA3_d hL_d hG_d
          hXd_meas pref.hJ_meas
      let J_next : Ω → Fin (d + 1) → ℝ := fun ω ↦
        Fin.snoc (α := fun _ ↦ ℝ) (pref.J ω) (H_opt ω)
      have hJ_next_meas : Measurable[ℱ (d + 1)] J_next := by
        refine @measurable_pi_iff _ _ _ (ℱ (d + 1)) _ _ |>.mpr fun i ↦ ?_
        refine Fin.lastCases ?_ (fun r ↦ ?_) i
        · have h_eq : (fun ω ↦ J_next ω (Fin.last d)) = H_opt :=
            funext fun ω ↦ Fin.snoc_last _ _
          rw [h_eq]
          exact hH_opt_meas.mono hℋ𝒢 le_rfl
        · have h_eq : (fun ω ↦ J_next ω r.castSucc) = fun ω ↦ pref.J ω r :=
            funext fun ω ↦ Fin.snoc_castSucc _ _ r
          rw [h_eq]
          exact ((measurable_pi_apply r).comp pref.hJ_meas).mono hℋ𝒢 le_rfl
      refine ⟨⟨J_next, hJ_next_meas, ?_, ?_⟩⟩
      · intro k hk
        by_cases hlt : k < d
        · have h_idx : (⟨k, hk⟩ : Fin (d + 1)) = (⟨k, hlt⟩ : Fin d).castSucc := rfl
          have h_eq : (fun ω ↦ J_next ω ⟨k, hk⟩) = fun ω ↦ pref.J ω ⟨k, hlt⟩ :=
            funext fun ω ↦ by rw [h_idx]; exact Fin.snoc_castSucc _ _ _
          rw [h_eq]
          exact pref.hJ_step k hlt
        · have hk_eq : k = d := by omega
          subst hk_eq
          have h_eq : (fun ω ↦ J_next ω ⟨k, hk⟩) = H_opt :=
            funext fun ω ↦ Fin.snoc_last _ _
          rw [h_eq]
          exact hH_opt_meas
      · intro k hk
        have hk_le : k ≤ d := Nat.le_of_lt_succ hk
        have h_sub_J : ∀ ω : Ω,
            (fun i : Fin k ↦ J_next ω ⟨i.1, by omega⟩) =
              fun i : Fin k ↦ pref.J ω ⟨i.1, by omega⟩ := by
          intro ω
          ext i
          have hi : i.1 < d := by omega
          have h_idx : (⟨i.1, by omega⟩ : Fin (d + 1)) = (⟨i.1, hi⟩ : Fin d).castSucc := rfl
          rw [h_idx]
          exact Fin.snoc_castSucc _ _ _
        by_cases hlt : k < d
        · filter_upwards [pref.hJ_opt k hlt] with ω hω
          rw [prefixInnovationSum_snoc_of_le M pref.J H_opt k hk_le ω, h_sub_J ω]
          have h_idx : (⟨k, hk⟩ : Fin (d + 1)) = (⟨k, hlt⟩ : Fin d).castSucc := rfl
          have h_act : J_next ω ⟨k, hk⟩ = pref.J ω ⟨k, hlt⟩ := by
            rw [h_idx]
            exact Fin.snoc_castSucc _ _ _
          rw [h_act]
          exact hω
        · have hk_eq : k = d := by omega
          subst hk_eq
          filter_upwards [h_opt_ae] with ω hω
          rw [prefixInnovationSum_snoc_of_le M pref.J H_opt k le_rfl ω, h_sub_J ω]
          have h_act : J_next ω ⟨k, hk⟩ = H_opt ω := Fin.snoc_last _ _
          rw [h_act]
          exact hω
  exact h_ind (M.T - 1) le_rfl

private noncomputable def candidateIncrements {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} (M : TransientMarket P ℱ) (J : Ω → Fin (M.T - 1) → ℝ)
    (t : ℕ) (ω : Ω) : ℝ :=
  if h1 : 1 ≤ t then
    if h2 : t ≤ M.T - 1 then
      J ω ⟨t - 1, by omega⟩
    else if t = M.T then
      -∑ i : Fin (M.T - 1), J ω i
    else
      0
  else
    0

private noncomputable def candidateStrategy {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} (M : TransientMarket P ℱ) (J : Ω → Fin (M.T - 1) → ℝ) :
    ℕ → Ω → ℝ :=
  strategyFromIncrements (candidateIncrements M J)

private lemma candidateStrategy_isLiquidating {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {M : TransientMarket P ℱ}
    {G_val : ∀ (d : ℕ), d ≤ M.T - 1 → Ω → ℝ → (Fin d → ℝ) → ℝ}
    {L_val : ∀ (d : ℕ), d ≤ M.T - 2 → Ω → ℝ → (Fin d → ℝ) → ℝ → ℝ}
    {z : ℝ} (pref : CandidatePrefix M G_val L_val z (M.T - 1) le_rfl) :
    IsLiquidatingStrategy M (candidateStrategy M pref.J) := by
  have h_two : 2 ≤ M.T := M.two_le_T
  rw [isLiquidatingStrategy_iff]
  refine ⟨isAdmissibleStrategy_strategyFromIncrements M fun t ht1 ht2 ↦ ?_, ?_⟩
  · by_cases hle : t ≤ M.T - 1
    · have h_eq : candidateIncrements M pref.J t = fun ω ↦ pref.J ω ⟨t - 1, by omega⟩ := by
        ext ω
        simp only [candidateIncrements, ht1, hle, ↓reduceDIte]
      rw [h_eq]
      exact pref.hJ_step (t - 1) (by omega)
    · have ht_eq : t = M.T := by omega
      subst ht_eq
      have h_eq : candidateIncrements M pref.J M.T =
          fun ω ↦ -∑ i : Fin (M.T - 1), pref.J ω i := by
        ext ω
        simp only [candidateIncrements, ht1, hle, ↓reduceDIte, ↓reduceIte]
      rw [h_eq]
      exact (Finset.measurable_sum Finset.univ fun i _ ↦
        (measurable_pi_apply i).comp pref.hJ_meas).neg
  · ext ω
    simp only [Pi.zero_apply]
    dsimp only [candidateStrategy]
    rw [strategyFromIncrements_def]
    have h_icc : Finset.Icc 1 M.T = insert M.T (Finset.Icc 1 (M.T - 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have h_not_mem : M.T ∉ Finset.Icc 1 (M.T - 1) := by
      simp only [Finset.mem_Icc]
      omega
    rw [h_icc, Finset.sum_insert h_not_mem]
    have h_last : candidateIncrements M pref.J M.T ω =
        -∑ i : Fin (M.T - 1), pref.J ω i := by
      have h1 : 1 ≤ M.T := by omega
      have h2 : ¬ M.T ≤ M.T - 1 := by omega
      simp only [candidateIncrements, h1, h2, ↓reduceDIte, ↓reduceIte]
    have h_sum_eq :
        (∑ j ∈ Finset.Icc 1 (M.T - 1), candidateIncrements M pref.J j ω) =
          ∑ i : Fin (M.T - 1), pref.J ω i := by
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Finset.sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi1 : 1 ≤ (i : ℕ) + 1 := by omega
      have hi2 : (i : ℕ) + 1 ≤ M.T - 1 := by omega
      have h_val : candidateIncrements M pref.J ((i : ℕ) + 1) ω =
          pref.J ω ⟨((i : ℕ) + 1) - 1, by omega⟩ := by
        simp only [candidateIncrements, hi1, hi2, ↓reduceDIte]
      rw [Nat.add_comm 1 (i : ℕ), h_val]
      congr 1
    rw [h_last, h_sum_eq, neg_add_cancel]

private lemma candidateStrategy_prefix_eq {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} (M : TransientMarket P ℱ) (J : Ω → Fin (M.T - 1) → ℝ)
    (k : ℕ) (hk : k ≤ M.T - 1) (ω : Ω) :
    (fun i : Fin k ↦ strategyIncrement (candidateStrategy M J) ((i : ℕ) + 1) ω) =
      fun i : Fin k ↦ J ω ⟨i.1, by omega⟩ := by
  ext i
  have hi1 : 1 ≤ (i : ℕ) + 1 := by omega
  have hi2 : (i : ℕ) + 1 ≤ M.T - 1 := by omega
  dsimp only [candidateStrategy]
  rw [strategyIncrement_strategyFromIncrements_of_pos _ hi1 ω]
  have h_val : candidateIncrements M J ((i : ℕ) + 1) ω =
      J ω ⟨((i : ℕ) + 1) - 1, by omega⟩ := by
    simp only [candidateIncrements, hi1, hi2, ↓reduceDIte]
  rw [h_val]
  congr 1

private lemma candidateStrategy_step_eq {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} (M : TransientMarket P ℱ) (J : Ω → Fin (M.T - 1) → ℝ)
    (k : ℕ) (hk : k < M.T - 1) (ω : Ω) :
    strategyIncrement (candidateStrategy M J) (k + 1) ω = J ω ⟨k, hk⟩ := by
  have hk1 : 1 ≤ k + 1 := by omega
  have hk2 : k + 1 ≤ M.T - 1 := by omega
  dsimp only [candidateStrategy]
  rw [strategyIncrement_strategyFromIncrements_of_pos _ hk1 ω]
  have h_val : candidateIncrements M J (k + 1) ω = J ω ⟨(k + 1) - 1, by omega⟩ := by
    simp only [candidateIncrements, hk1, hk2, ↓reduceDIte]
  rw [h_val]
  congr 1

private lemma measurable_strategyPrefix {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {M : TransientMarket P ℱ} {X : ℕ → Ω → ℝ}
    (hX : IsAdmissibleStrategy M X) (k : ℕ) (hk : k ≤ M.T - 1) :
    Measurable[ℱ k] (fun ω (i : Fin k) ↦ strategyIncrement X ((i : ℕ) + 1) ω) := by
  refine @measurable_pi_iff _ _ _ (ℱ k) _ _ |>.mpr fun i ↦ ?_
  have hi1 : 1 ≤ (i : ℕ) + 1 := by omega
  have hi2 : (i : ℕ) + 1 ≤ M.T := by omega
  have h_inc := measurable_strategyIncrement hX hi1 hi2
  have h_sub : ((i : ℕ) + 1) - 1 ≤ k := by omega
  exact h_inc.mono (ℱ.mono h_sub) le_rfl

private lemma measurable_wealthPlusCash {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {M : TransientMarket P ℱ} {X : ℕ → Ω → ℝ}
    (hX : IsAdmissibleStrategy M X) (z : ℝ) (k : ℕ) (hk : k ≤ M.T - 1) :
    Measurable[ℱ k] (fun ω ↦ z + cashAccount M X k ω) :=
  measurable_const.add ((measurable_cashAccount M hX (by omega)).mono le_rfl le_rfl)

private lemma expectedUtility_step_le_and_eq {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {M : TransientMarket P ℱ} (h_two : 2 ≤ M.T) {C : ℝ}
    {G_val : ∀ (d : ℕ), d ≤ M.T - 1 → Ω → ℝ → (Fin d → ℝ) → ℝ}
    {Gbar_val : ∀ (d : ℕ), d ≤ M.T - 1 → Ω → ℝ → ℝ}
    {L_val : ∀ (d : ℕ), d ≤ M.T - 2 → Ω → ℝ → (Fin d → ℝ) → ℝ → ℝ}
    (hG_le_C : ∀ (d : ℕ) (hd : d ≤ M.T - 1) (ω : Ω) (x : ℝ) (j : Fin d → ℝ),
      G_val d hd ω x j ≤ C)
    (h_dp : ∀ (d : ℕ) (hd : d + 2 ≤ M.T),
      HasStepRegularity P d (ℱ (d + 1)) (G_val (d + 1) (by omega)) ∧
      HasStepUpperEnvelope P d C (G_val (d + 1) (by omega)) (Gbar_val (d + 1) (by omega)) ∧
      HasStepLowerBound P M d (ℱ (d + 1)) (G_val (d + 1) (by omega)) ∧
      IsCondExpVersion M d (ℱ d) (G_val (d + 1) (by omega)) (L_val d (by omega)) ∧
      IsPointwiseEssSupVersion P d (ℱ d) (ℱ.le d) (L_val d (by omega)) (G_val d (by omega)))
    (hℋ_null : ∀ (d : ℕ) (s : Set Ω), P s = 0 → MeasurableSet[ℱ d] s)
    {X : ℕ → Ω → ℝ} (hX : IsAdmissibleStrategy M X) (z : ℝ)
    (d : ℕ) (hd : d + 2 ≤ M.T) :
    expectedUtility P (fun ω ↦ G_val (d + 1) (by omega) ω
      (z + cashAccount M X (d + 1) ω)
      (fun i : Fin (d + 1) ↦ strategyIncrement X ((i : ℕ) + 1) ω)) ≤
      expectedUtility P (fun ω ↦ G_val d (by omega) ω
        (z + cashAccount M X d ω)
        (fun i : Fin d ↦ strategyIncrement X ((i : ℕ) + 1) ω)) ∧
    ((∀ᵐ ω ∂P,
        G_val d (by omega) ω (z + cashAccount M X d ω)
          (fun i : Fin d ↦ strategyIncrement X ((i : ℕ) + 1) ω) =
        L_val d (by omega) ω (z + cashAccount M X d ω)
          (fun i : Fin d ↦ strategyIncrement X ((i : ℕ) + 1) ω)
          (strategyIncrement X (d + 1) ω)) →
      expectedUtility P (fun ω ↦ G_val (d + 1) (by omega) ω
        (z + cashAccount M X (d + 1) ω)
        (fun i : Fin (d + 1) ↦ strategyIncrement X ((i : ℕ) + 1) ω)) =
      expectedUtility P (fun ω ↦ G_val d (by omega) ω
        (z + cashAccount M X d ω)
        (fun i : Fin d ↦ strategyIncrement X ((i : ℕ) + 1) ω))) := by
  have hd_lt : d < M.T := by omega
  have hℋ𝒢 : ℱ d ≤ ℱ (d + 1) := ℱ.mono (Nat.le_succ d)
  have h𝒢m : ℱ (d + 1) ≤ mΩ := ℱ.le (d + 1)
  obtain ⟨hA1_d, hA2_d, hA3_d, hL_d, hG_d⟩ := h_dp d hd
  let X_d : Ω → ℝ := fun ω ↦ z + cashAccount M X d ω
  let J_d : Ω → Fin d → ℝ := fun ω i ↦ strategyIncrement X ((i : ℕ) + 1) ω
  let H_d : Ω → ℝ := fun ω ↦ strategyIncrement X (d + 1) ω
  have hXd_meas : Measurable[ℱ d] X_d := measurable_wealthPlusCash hX z d (by omega)
  have hJd_meas : Measurable[ℱ d] J_d := measurable_strategyPrefix hX d (by omega)
  have hHd_meas : Measurable[ℱ d] H_d := by
    have h_inc := measurable_strategyIncrement hX (Nat.le_add_left 1 d) (by omega : d + 1 ≤ M.T)
    simpa only [Nat.add_sub_cancel] using h_inc
  have h_pay_eq :
      (fun ω ↦ G_val (d + 1) (by omega) ω (z + cashAccount M X (d + 1) ω)
        (fun i : Fin (d + 1) ↦ strategyIncrement X ((i : ℕ) + 1) ω)) =
      fun ω ↦ singleStepPayoff M d (G_val (d + 1) (by omega)) ω (X_d ω) (J_d ω) (H_d ω) := by
    ext ω
    rw [singleStepPayoff_apply, cashAccount_succ_eq_add_innovation]
    have h_vec :
        (fun i : Fin (d + 1) ↦ strategyIncrement X ((i : ℕ) + 1) ω) =
          Fin.snoc (α := fun _ ↦ ℝ) (J_d ω) (H_d ω) := by
      ext i
      refine Fin.lastCases ?_ (fun r ↦ ?_) i
      · simp [H_d]
      · simp [J_d]
    rw [h_vec, ← add_assoc]
  have h_eu_L :
      expectedUtility P (fun ω ↦ G_val (d + 1) (by omega) ω
        (z + cashAccount M X (d + 1) ω)
        (fun i : Fin (d + 1) ↦ strategyIncrement X ((i : ℕ) + 1) ω)) =
      expectedUtility P (fun ω ↦ L_val d (by omega) ω (X_d ω) (J_d ω) (H_d ω)) := by
    rw [h_pay_eq]
    exact (integrable_singleStepPayoff_comp_iff_and_expectedUtility_eq hd_lt hℋ𝒢 h𝒢m
      hA1_d hA2_d hA3_d hL_d hXd_meas hJd_meas hHd_meas).2
  have hL_meas : Measurable (fun ω ↦ L_val d (by omega) ω (X_d ω) (J_d ω) (H_d ω)) :=
    (hL_d.measurable_comp hXd_meas hJd_meas hHd_meas).mono (ℱ.le d) le_rfl
  have hG_meas : Measurable (fun ω ↦ G_val d (by omega) ω (X_d ω) (J_d ω)) :=
    (hG_d.measurable_comp hXd_meas hJd_meas).mono (ℱ.le d) le_rfl
  have h_ess_comp := isFamilyEssSup_comp_pointwiseEssSupVersion hd_lt hℋ𝒢 h𝒢m (hℋ_null d)
    hA1_d hA2_d hA3_d hL_d hG_d hXd_meas hJd_meas
  have h_le_ae :
      (fun ω ↦ L_val d (by omega) ω (X_d ω) (J_d ω) (H_d ω)) ≤ᵐ[P]
        fun ω ↦ G_val d (by omega) ω (X_d ω) (J_d ω) :=
    ae_of_ae_trim (ℱ.le d)
      (h_ess_comp.le_ae ⟨H_d, hHd_meas, rfl⟩)
  refine ⟨?_, ?_⟩
  · rw [h_eu_L]
    exact expectedUtility_mono_ae hL_meas hG_meas
      (Eventually.of_forall fun ω ↦ hG_le_C d (by omega) ω (X_d ω) (J_d ω)) h_le_ae
  · intro h_eq_ae
    rw [h_eu_L]
    exact expectedUtility_congr_ae (h_eq_ae.mono fun _ hω ↦ hω.symm)

private lemma valueZero_integrable {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {M : TransientMarket P ℱ} (h_two : 2 ≤ M.T) {C : ℝ}
    {G_val : ∀ (d : ℕ), d ≤ M.T - 1 → Ω → ℝ → (Fin d → ℝ) → ℝ}
    {Gbar_val : ∀ (d : ℕ), d ≤ M.T - 1 → Ω → ℝ → ℝ}
    {L_val : ∀ (d : ℕ), d ≤ M.T - 2 → Ω → ℝ → (Fin d → ℝ) → ℝ → ℝ}
    (hG_le_C : ∀ (d : ℕ) (hd : d ≤ M.T - 1) (ω : Ω) (x : ℝ) (j : Fin d → ℝ),
      G_val d hd ω x j ≤ C)
    (h_dp : ∀ (d : ℕ) (hd : d + 2 ≤ M.T),
      HasStepRegularity P d (ℱ (d + 1)) (G_val (d + 1) (by omega)) ∧
      HasStepUpperEnvelope P d C (G_val (d + 1) (by omega)) (Gbar_val (d + 1) (by omega)) ∧
      HasStepLowerBound P M d (ℱ (d + 1)) (G_val (d + 1) (by omega)) ∧
      IsCondExpVersion M d (ℱ d) (G_val (d + 1) (by omega)) (L_val d (by omega)) ∧
      IsPointwiseEssSupVersion P d (ℱ d) (ℱ.le d) (L_val d (by omega)) (G_val d (by omega)))
    (z : ℝ) :
    Integrable (fun ω ↦ G_val 0 (Nat.zero_le _) ω z (fun _ ↦ 0)) P := by
  have h0_le2 : 0 + 2 ≤ M.T := by omega
  obtain ⟨_, _, _, hL0, hG0⟩ := h_dp 0 h0_le2
  let g₀ : Ω → ℝ := fun ω ↦ G_val 0 (Nat.zero_le _) ω z (fun _ ↦ 0)
  let l₀ : Ω → ℝ := fun ω ↦ L_val 0 (by omega) ω z (fun _ ↦ 0) 0
  have hg₀_meas : Measurable g₀ :=
    (hG0.measurable_comp measurable_const measurable_const).mono (ℱ.le 0) le_rfl
  have hl₀_int : Integrable l₀ P :=
    integrable_condExp.congr (hL0.ae_eq_condExp z (fun _ ↦ 0) 0)
  have hl₀_mem : l₀ ∈ actionPayoffFamily (ℱ 0) (L_val 0 (by omega)) z (fun _ ↦ 0) :=
    mem_actionPayoffFamily_iff.mpr ⟨0, measurable_const, rfl⟩
  have hl₀_le_g₀ : l₀ ≤ᵐ[P] g₀ :=
    ae_of_ae_trim (ℱ.le 0) ((hG0.isFamilyEssSup z (fun _ ↦ 0)).le_ae hl₀_mem)
  exact integrable_of_le_of_le hg₀_meas.aestronglyMeasurable hl₀_le_g₀
    (Eventually.of_forall fun ω ↦ hG_le_C 0 (Nat.zero_le _) ω z (fun _ ↦ 0))
    hl₀_int (integrable_const C)

/-- `Theorem \ref{main}` together with `\eqref{arvaszamar}` and `\eqref{csapzottmacska}`:
constructs for every initial capital $z \in \mathbb{R}$ a liquidating strategy
$X^*(z) \in \mathcal{A}_0$ whose terminal utility $u(z + \xi^{X^*(z)}_T - B)$ is $P$-integrable
and attains both $\tilde{G}_0(z)$ and the supremum of `expectedUtility` over $\mathcal{A}_0$. -/
theorem exists_optimal_liquidatingStrategy_with_valueZero {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} (M : TransientMarket P ℱ)
    [ℱ.IsComplete P] {u : ℝ → ℝ} (hu : IsAdmissibleUtility M u)
    (hδ : HasDepthLowerBound M) (htriv : IsTrivialSigmaAlgebra P (ℱ 0)) (z : ℝ) :
    ∃ (G₀ : Ω → ℝ → (Fin 0 → ℝ) → ℝ) (X_opt : ℕ → Ω → ℝ),
      Measurable[ℱ 0] (fun ω ↦ G₀ ω z (fun _ ↦ 0)) ∧
      Integrable (fun ω ↦ G₀ ω z (fun _ ↦ 0)) P ∧
      IsLiquidatingStrategy M X_opt ∧
      Integrable (fun ω ↦ u (z + cashAccount M X_opt M.T ω - M.obligation ω)) P ∧
      (∀ (X : ℕ → Ω → ℝ), IsLiquidatingStrategy M X →
        expectedUtility P (fun ω ↦ u (z + cashAccount M X M.T ω - M.obligation ω)) ≤
          ((∫ ω, G₀ ω z (fun _ ↦ 0) ∂P : ℝ) : EReal)) ∧
      expectedUtility P (fun ω ↦ u (z + cashAccount M X_opt M.T ω - M.obligation ω)) =
        ((∫ ω, G₀ ω z (fun _ ↦ 0) ∂P : ℝ) : EReal) ∧
      ∀ᵐ ω ∂P, G₀ ω z (fun _ ↦ 0) = ∫ ω', G₀ ω' z (fun _ ↦ 0) ∂P := by
  have h_two : 2 ≤ M.T := M.two_le_T
  obtain ⟨C, G_val, Gbar_val, L_val, _, hG_le_C, h_dp, h_pen_eu⟩ :=
    exists_dynamicProgramming_values M hu hδ
  have hℋ_null : ∀ (d : ℕ) (s : Set Ω), P s = 0 → MeasurableSet[ℱ d] s := fun d s hs ↦
    Filtration.IsComplete.measurableSet_of_null hs d
  let g₀ : Ω → ℝ := fun ω ↦ G_val 0 (Nat.zero_le _) ω z (fun _ ↦ 0)
  have hg₀_int : Integrable g₀ P := valueZero_integrable h_two hG_le_C h_dp z
  have hg₀_meas0 : Measurable[ℱ 0] g₀ :=
    (h_dp 0 (by omega)).2.2.2.2.measurable_comp measurable_const measurable_const
  have hg₀_ae_int : g₀ =ᵐ[P] fun _ ↦ ∫ ω, g₀ ω ∂P :=
    ae_eq_integral_of_isTrivialSigmaAlgebra (ℱ.le 0) htriv hg₀_meas0 hg₀_int
  have h_E0 : expectedUtility P g₀ = ((∫ ω, g₀ ω ∂P : ℝ) : EReal) :=
    expectedUtility_eq_integral hg₀_int
  have hJ_pen_cast :
      ∀ (X' : ℕ → Ω → ℝ) (hX' : IsAdmissibleStrategy M X')
        (m : ℕ) (hm : (M.T - 2) + 1 = m) (hm_le : m ≤ M.T - 1),
        Measurable[ℱ m]
          (fun ω (i : Fin ((M.T - 2) + 1)) ↦ strategyIncrement X' ((i : ℕ) + 1) ω) := by
    intro X' hX' m hm hm_le
    subst hm
    exact measurable_strategyPrefix hX' ((M.T - 2) + 1) hm_le
  have h_top_cast :
      ∀ (X' : ℕ → Ω → ℝ) (m : ℕ) (hm : (M.T - 2) + 1 = m) (hm_le : m ≤ M.T - 1),
        (fun ω ↦ G_val ((M.T - 2) + 1) (by omega) ω
          (z + cashAccount M X' ((M.T - 2) + 1) ω)
          (fun i : Fin ((M.T - 2) + 1) ↦ strategyIncrement X' ((i : ℕ) + 1) ω)) =
        fun ω ↦ G_val m hm_le ω (z + cashAccount M X' m ω)
          (fun i : Fin m ↦ strategyIncrement X' ((i : ℕ) + 1) ω) := by
    intro X' m hm hm_le
    subst hm
    rfl
  have h_upper : ∀ (X : ℕ → Ω → ℝ), IsLiquidatingStrategy M X →
      expectedUtility P (fun ω ↦ u (z + cashAccount M X M.T ω - M.obligation ω)) ≤
        ((∫ ω, g₀ ω ∂P : ℝ) : EReal) := by
    intro X hX
    have h_term_eq :
        expectedUtility P (fun ω ↦ u (z + cashAccount M X M.T ω - M.obligation ω)) =
          expectedUtility P (fun ω ↦ G_val (M.T - 1) le_rfl ω
            (z + cashAccount M X (M.T - 1) ω)
            (fun i : Fin (M.T - 1) ↦ strategyIncrement X ((i : ℕ) + 1) ω)) := by
      have h_fn :
          (fun ω ↦ u (z + cashAccount M X M.T ω - M.obligation ω)) =
            fun ω ↦ terminalLiquidationPayoff M u ω
              (z + cashAccount M X ((M.T - 2) + 1) ω)
              (fun i : Fin ((M.T - 2) + 1) ↦ strategyIncrement X ((i : ℕ) + 1) ω) :=
        funext fun ω ↦ utility_terminal_eq_terminalLiquidationPayoff M u z hX ω
      rw [h_fn]
      have hX_pen : Measurable[ℱ (M.T - 1)] (fun ω ↦ z + cashAccount M X ((M.T - 2) + 1) ω) := by
        have h_succ : (M.T - 2) + 1 = M.T - 1 := by omega
        rw [h_succ]
        exact measurable_wealthPlusCash hX.admissible z (M.T - 1) le_rfl
      have hJ_pen := hJ_pen_cast X hX.admissible (M.T - 1) (by omega) le_rfl
      have h_eu := h_pen_eu hX_pen hJ_pen
      rw [h_top_cast X (M.T - 1) (by omega) le_rfl] at h_eu
      exact h_eu
    have h_ind_le : ∀ (k : ℕ) (hk : k ≤ M.T - 1),
        expectedUtility P (fun ω ↦ G_val k hk ω (z + cashAccount M X k ω)
          (fun i : Fin k ↦ strategyIncrement X ((i : ℕ) + 1) ω)) ≤
        expectedUtility P g₀ := by
      intro k
      induction k with
      | zero =>
        intro hk
        have h_eq0 :
            (fun ω ↦ G_val 0 hk ω (z + cashAccount M X 0 ω)
              (fun i : Fin 0 ↦ strategyIncrement X ((i : ℕ) + 1) ω)) = g₀ := by
          ext ω
          simp only [g₀, cashAccount_zero, add_zero]
          congr 1
          ext i
          exact Fin.elim0 i
        rw [h_eq0]
      | succ d ih =>
        intro hd
        have hd_le2 : d + 2 ≤ M.T := by omega
        exact ((expectedUtility_step_le_and_eq h_two hG_le_C h_dp hℋ_null hX.admissible z d
          hd_le2).1).trans (ih (Nat.le_of_succ_le hd))
    rw [h_term_eq, ← h_E0]
    exact h_ind_le (M.T - 1) le_rfl
  obtain ⟨pref⟩ := exists_candidatePrefix h_two h_dp z
  let X_opt : ℕ → Ω → ℝ := candidateStrategy M pref.J
  have hX_opt_liq : IsLiquidatingStrategy M X_opt := candidateStrategy_isLiquidating pref
  have h_opt_eq_E0 :
      expectedUtility P (fun ω ↦ u (z + cashAccount M X_opt M.T ω - M.obligation ω)) =
        ((∫ ω, g₀ ω ∂P : ℝ) : EReal) := by
    have h_term_eq :
        expectedUtility P (fun ω ↦ u (z + cashAccount M X_opt M.T ω - M.obligation ω)) =
          expectedUtility P (fun ω ↦ G_val (M.T - 1) le_rfl ω
            (z + cashAccount M X_opt (M.T - 1) ω)
            (fun i : Fin (M.T - 1) ↦ strategyIncrement X_opt ((i : ℕ) + 1) ω)) := by
      have h_fn :
          (fun ω ↦ u (z + cashAccount M X_opt M.T ω - M.obligation ω)) =
            fun ω ↦ terminalLiquidationPayoff M u ω
              (z + cashAccount M X_opt ((M.T - 2) + 1) ω)
              (fun i : Fin ((M.T - 2) + 1) ↦ strategyIncrement X_opt ((i : ℕ) + 1) ω) :=
        funext fun ω ↦ utility_terminal_eq_terminalLiquidationPayoff M u z hX_opt_liq ω
      rw [h_fn]
      have hX_pen :
          Measurable[ℱ (M.T - 1)] (fun ω ↦ z + cashAccount M X_opt ((M.T - 2) + 1) ω) := by
        have h_succ : (M.T - 2) + 1 = M.T - 1 := by omega
        rw [h_succ]
        exact measurable_wealthPlusCash hX_opt_liq.admissible z (M.T - 1) le_rfl
      have hJ_pen := hJ_pen_cast X_opt hX_opt_liq.admissible (M.T - 1) (by omega) le_rfl
      have h_eu := h_pen_eu hX_pen hJ_pen
      rw [h_top_cast X_opt (M.T - 1) (by omega) le_rfl] at h_eu
      exact h_eu
    have h_ind_eq : ∀ (k : ℕ) (hk : k ≤ M.T - 1),
        expectedUtility P (fun ω ↦ G_val k hk ω (z + cashAccount M X_opt k ω)
          (fun i : Fin k ↦ strategyIncrement X_opt ((i : ℕ) + 1) ω)) =
        expectedUtility P g₀ := by
      intro k
      induction k with
      | zero =>
        intro hk
        have h_eq0 :
            (fun ω ↦ G_val 0 hk ω (z + cashAccount M X_opt 0 ω)
              (fun i : Fin 0 ↦ strategyIncrement X_opt ((i : ℕ) + 1) ω)) = g₀ := by
          ext ω
          simp only [g₀, cashAccount_zero, add_zero]
          congr 1
          ext i
          exact Fin.elim0 i
        rw [h_eq0]
      | succ d ih =>
        intro hd
        have hd_le2 : d + 2 ≤ M.T := by omega
        have h_opt_d : ∀ᵐ ω ∂P,
            G_val d (by omega) ω (z + cashAccount M X_opt d ω)
              (fun i : Fin d ↦ strategyIncrement X_opt ((i : ℕ) + 1) ω) =
            L_val d (by omega) ω (z + cashAccount M X_opt d ω)
              (fun i : Fin d ↦ strategyIncrement X_opt ((i : ℕ) + 1) ω)
              (strategyIncrement X_opt (d + 1) ω) := by
          filter_upwards [pref.hJ_opt d (by omega)] with ω hω
          have h_pref_fn :
              (fun ω' (i : Fin d) ↦ strategyIncrement X_opt ((i : ℕ) + 1) ω') =
                fun ω' (i : Fin d) ↦ pref.J ω' ⟨i.1, by omega⟩ :=
            funext fun ω' ↦ candidateStrategy_prefix_eq M pref.J d (by omega) ω'
          have h_ca_eq : cashAccount M X_opt d ω =
              prefixInnovationSum M pref.J d (by omega) ω := by
            rw [← prefixInnovationSum_eq_cashAccount M X_opt d ω, h_pref_fn]
            rfl
          have h_pref_vec := candidateStrategy_prefix_eq M pref.J d (by omega) ω
          have h_act_eq := candidateStrategy_step_eq M pref.J d (by omega) ω
          dsimp only [X_opt] at h_pref_vec h_ca_eq h_act_eq ⊢
          rw [h_ca_eq, h_pref_vec, h_act_eq]
          exact hω
        rw [(expectedUtility_step_le_and_eq h_two hG_le_C h_dp hℋ_null hX_opt_liq.admissible z d
          hd_le2).2 h_opt_d, ih (Nat.le_of_succ_le hd)]
    rw [h_term_eq, ← h_E0]
    exact h_ind_eq (M.T - 1) le_rfl
  obtain ⟨Cu, hCu⟩ := hu.bddAbove
  have hCu_nonneg : 0 ≤ max Cu 0 := le_max_right Cu 0
  have h_u_meas :
      Measurable (fun ω ↦ u (z + cashAccount M X_opt M.T ω - M.obligation ω)) :=
    hu.continuous.measurable.comp
      ((measurable_const.add
        (measurable_cashAccount_ambient M hX_opt_liq.admissible le_rfl)).sub
        M.obligation_measurable_ambient)
  have h_u_le :
      ∀ᵐ ω ∂P, u (z + cashAccount M X_opt M.T ω - M.obligation ω) ≤ max Cu 0 :=
    Eventually.of_forall fun ω ↦
      (hCu (Set.mem_range_self _)).trans (le_max_left Cu 0)
  have hX_opt_int :
      Integrable (fun ω ↦ u (z + cashAccount M X_opt M.T ω - M.obligation ω)) P := by
    rw [← expectedUtility_gt_bot_iff_integrable h_u_meas h_u_le, h_opt_eq_E0]
    exact EReal.bot_lt_coe _
  exact ⟨G_val 0 (Nat.zero_le _), X_opt, hg₀_meas0, hg₀_int, hX_opt_liq, hX_opt_int,
    h_upper, h_opt_eq_E0, hg₀_ae_int⟩

/-- `Theorem \ref{main}`: under `IsAdmissibleUtility M u`, `HasDepthLowerBound M`, and
`IsTrivialSigmaAlgebra P (ℱ 0)`, for every initial capital $z \in \mathbb{R}$ there exists an
optimal liquidating strategy $X^*(z) \in \mathcal{A}_0$ maximizing `expectedUtility` over all
strategies in $\mathcal{A}_0$. -/
theorem exists_optimal_liquidatingStrategy {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} (M : TransientMarket P ℱ)
    [ℱ.IsComplete P] {u : ℝ → ℝ} (hu : IsAdmissibleUtility M u)
    (hδ : HasDepthLowerBound M) (htriv : IsTrivialSigmaAlgebra P (ℱ 0)) (z : ℝ) :
    ∃ X_opt : ℕ → Ω → ℝ,
      IsLiquidatingStrategy M X_opt ∧
      Integrable (fun ω ↦ u (z + cashAccount M X_opt M.T ω - M.obligation ω)) P ∧
      (∀ (X : ℕ → Ω → ℝ), IsLiquidatingStrategy M X →
        expectedUtility P (fun ω ↦ u (z + cashAccount M X M.T ω - M.obligation ω)) ≤
          expectedUtility P (fun ω ↦ u (z + cashAccount M X_opt M.T ω - M.obligation ω))) ∧
      expectedUtility P (fun ω ↦ u (z + cashAccount M X_opt M.T ω - M.obligation ω)) =
        ⨆ (X : ℕ → Ω → ℝ) (_ : IsLiquidatingStrategy M X),
          expectedUtility P (fun ω ↦ u (z + cashAccount M X M.T ω - M.obligation ω)) := by
  obtain ⟨_, X_opt, _, _, hX_opt_liq, hX_opt_int, h_upper, h_opt_eq, _⟩ :=
    exists_optimal_liquidatingStrategy_with_valueZero M hu hδ htriv z
  refine ⟨X_opt, hX_opt_liq, hX_opt_int, ?_, ?_⟩
  · intro X hX
    rw [h_opt_eq]
    exact h_upper X hX
  · refine le_antisymm ?_ ?_
    · exact le_iSup₂ (f := fun X (_ : IsLiquidatingStrategy M X) ↦
        expectedUtility P (fun ω ↦ u (z + cashAccount M X M.T ω - M.obligation ω)))
        X_opt hX_opt_liq
    · refine iSup₂_le fun X hX ↦ ?_
      rw [h_opt_eq]
      exact h_upper X hX

/-- Bochner-integral formulation of `Theorem \ref{main}` over integrable liquidating strategies:
for every initial capital $z \in \mathbb{R}$, the optimal liquidating strategy
$X^*(z) \in \mathcal{A}_0$ has integrable terminal utility and maximizes
$\mathbb{E}[u(z + \xi^X_T - B)]$ among all $X \in \mathcal{A}_0$ with integrable terminal
utility. -/
theorem exists_optimal_liquidatingStrategy_integral {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} (M : TransientMarket P ℱ)
    [ℱ.IsComplete P] {u : ℝ → ℝ} (hu : IsAdmissibleUtility M u)
    (hδ : HasDepthLowerBound M) (htriv : IsTrivialSigmaAlgebra P (ℱ 0)) (z : ℝ) :
    ∃ X_opt : ℕ → Ω → ℝ,
      IsLiquidatingStrategy M X_opt ∧
      Integrable (fun ω ↦ u (z + cashAccount M X_opt M.T ω - M.obligation ω)) P ∧
      ∀ (X : ℕ → Ω → ℝ), IsLiquidatingStrategy M X →
        Integrable (fun ω ↦ u (z + cashAccount M X M.T ω - M.obligation ω)) P →
        ∫ ω, u (z + cashAccount M X M.T ω - M.obligation ω) ∂P ≤
          ∫ ω, u (z + cashAccount M X_opt M.T ω - M.obligation ω) ∂P := by
  obtain ⟨X_opt, hX_opt_liq, hX_opt_int, h_opt_eu, _⟩ :=
    exists_optimal_liquidatingStrategy M hu hδ htriv z
  refine ⟨X_opt, hX_opt_liq, hX_opt_int, fun X hX hX_int ↦ ?_⟩
  have h1 := h_opt_eu X hX
  rw [expectedUtility_eq_integral hX_int, expectedUtility_eq_integral hX_opt_int,
    EReal.coe_le_coe_iff] at h1
  exact h1

end ForwardOptimality

end Papers.arxiv_2511_12093
