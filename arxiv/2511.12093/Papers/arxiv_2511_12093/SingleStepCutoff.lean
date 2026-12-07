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

public import Papers.arxiv_2511_12093.SingleStepDefs
public import PaperLib.MeasureTheory.Function.CaratheodoryEssSup

import PaperLib.MeasureTheory.Constructions.CaratheodoryJoint
import PaperLib.MeasureTheory.Constructions.FilippovSelection

/-!
# Single-Step Action Cutoff and Pointwise Conditional Essential Supremum

Formalizes Section 4 Lemmas `\ref{lemma::kettes}` and
`\ref{lemma::pointwise_essup}` of Lóránt Nagy and Miklós Rásonyi, *"On the utility problem in a
market where price impact is transient"* (`arXiv:2511.12093v2`), under standard Lean axioms.

Given a continuous conditional expectation version $L(\omega, x, j, h)$ of the single-step
continuation payoff $V(\omega, x, j, h)$, we first construct an $\mathcal{H}$-measurable random
cutoff $K(l, m) : \Omega \to \mathbb{N}$ on each compact state cell
$[l, l + 1] \times [-m, m]^d$ such that truncating large actions $|h| > K(\omega)$ to $0$ never
decreases $L(\omega, x, j, h)$ almost surely. Combining this cutoff with the Carassus–Rásonyi
compact-selector essential-supremum theorem and Bolzano–Weierstrass sequential compactness yields
a jointly $(\mathcal{H} \otimes \mathcal{B}(\mathbb{R} \times \mathbb{R}^d))$-measurable,
everywhere continuous, wealth-monotone version $G(\omega, x, j)$ of the conditional essential
supremum $\mathrm{ess\,sup}_{H \in \Xi} L(x, j, H)$.

## Main declarations

* `Papers.arxiv_2511_12093.exists_actionCutoff_le`: measurable action-truncation bound
  $L(\omega, x, j, h) \le L(\omega, x, j, h \mathbf{1}_{|h| \le K(\omega)})$ on
  $[l, l + 1] \times [-m, m]^d$ (`Lemma \ref{lemma::kettes}`).
* `Papers.arxiv_2511_12093.actionPayoffFamily`: family of $\mathcal{H}$-measurable action
  payoffs $\{\omega \mapsto L(\omega, x, j, H(\omega))\}$ at fixed $(x, j)$.
* `Papers.arxiv_2511_12093.IsPointwiseEssSupVersion`: regularity, wealth monotonicity, and
  pointwise `(P.trim hℋ)`-essential-supremum characterization of $G(\omega, x, j)$, with
  projection and bound APIs (`familyEssSup_ae_eq`, `le_ae`, `ae_le_const`, `hasStepRegularity`).
* `Papers.arxiv_2511_12093.exists_pointwise_essSup_condExpVersion`: existence of a continuous,
  monotone, jointly measurable version $G(\omega, x, j)$ of the conditional essential supremum
  (`Lemma \ref{lemma::pointwise_essup}`).

## Source correspondence

Corresponds to `impfin.tex` (`arXiv:2511.12093v2`), Section 4
(`\label{single}`, lines 765–914):
* `Lemma \ref{lemma::kettes}` and `\eqref{majus6}`–`\eqref{boundidstratineq}`:
  `exists_actionCutoff_le`.
* `Lemma \ref{lemma::pointwise_essup}` and `\eqref{majus5}`: `actionPayoffFamily`,
  `IsPointwiseEssSupVersion`, `exists_pointwise_essSup_condExpVersion`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_12093

open Bornology Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### 1. Measurable Action Cutoff on Compact State Cells -/

section ActionCutoff

variable {Ω : Type*}

private lemma isComplete_trim_of_null {ℋ mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} (hm : ℋ ≤ mΩ)
    (hℋ_null : ∀ s : Set Ω, P s = 0 → MeasurableSet[ℋ] s) :
    (P.trim hm).IsComplete := by
  refine ⟨fun s hs ↦ hℋ_null s ?_⟩
  obtain ⟨T, hsT, hT_m, hT_zero⟩ :=
    @exists_measurable_superset_of_null Ω ℋ (P.trim hm) s hs
  rw [trim_measurableSet_eq hm hT_m] at hT_zero
  exact measure_mono_null hsT hT_zero

private lemma ae_trim_iff_ae_of_null {ℋ mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} (hm : ℋ ≤ mΩ)
    (hℋ_null : ∀ s : Set Ω, P s = 0 → MeasurableSet[ℋ] s) {q : Ω → Prop} :
    (∀ᵐ ω ∂(P.trim hm), q ω) ↔ ∀ᵐ ω ∂P, q ω := by
  refine ⟨ae_of_ae_trim hm, fun hq ↦ ?_⟩
  have h0 : P {ω : Ω | ¬ q ω} = 0 := ae_iff.mp hq
  rw [ae_iff, trim_measurableSet_eq hm (hℋ_null _ h0), h0]

private lemma measurableSet_le_of_measurable {ℋ : MeasurableSpace Ω} {f g : Ω → ℝ}
    (hf : Measurable[ℋ] f) (hg : Measurable[ℋ] g) :
    MeasurableSet[ℋ] {ω : Ω | f ω ≤ g ω} :=
  measurableSet_le hf hg

private def actionBox (d m : ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-(m : ℝ)) (m : ℝ)

private lemma mem_actionBox_iff {d m : ℕ} {j : Fin d → ℝ} :
    j ∈ actionBox d m ↔ ∀ i : Fin d, |j i| ≤ (m : ℝ) := by
  simp only [actionBox, Set.mem_univ_pi, Set.mem_Icc, abs_le]

private lemma isCompact_actionBox (d m : ℕ) : IsCompact (actionBox d m) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

private lemma actionBox_nonempty (d m : ℕ) : (actionBox d m).Nonempty :=
  ⟨0, mem_actionBox_iff.mpr fun _ ↦ by simp⟩

private lemma exists_measurable_box_minimizer {ℋ mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ}
    {M : TransientMarket P ℱ} {d : ℕ} (hm : ℋ ≤ mΩ)
    (hℋ_null : ∀ s : Set Ω, P s = 0 → MeasurableSet[ℋ] s)
    {G₀ : Ω → ℝ → (Fin (d + 1) → ℝ) → ℝ}
    {L : Ω → ℝ → (Fin d → ℝ) → ℝ → ℝ} (hL : IsCondExpVersion M d ℋ G₀ L)
    (l : ℤ) (m : ℕ) :
    ∃ M_neg : Ω → Fin d → ℝ, Measurable[ℋ] M_neg ∧
      (∀ (ω : Ω) (i : Fin d), |M_neg ω i| ≤ (m : ℝ)) ∧
      ∀ (ω : Ω) (j : Fin d → ℝ), (∀ i : Fin d, |j i| ≤ (m : ℝ)) →
        L ω (l : ℝ) (M_neg ω) 0 ≤ L ω (l : ℝ) j 0 := by
  have hcomp : (P.trim hm).IsComplete := isComplete_trim_of_null hm hℋ_null
  have h_sub_ne : Nonempty (actionBox d m) := (actionBox_nonempty d m).to_subtype
  let q : ℕ → actionBox d m := TopologicalSpace.denseSeq (actionBox d m)
  have hq_dense : DenseRange q := TopologicalSpace.denseRange_denseSeq (actionBox d m)
  let Φ : Ω → Set (Fin d → ℝ) := fun ω ↦
    {z : Fin d → ℝ | z ∈ actionBox d m ∧
      ∀ n : ℕ, L ω (l : ℝ) z 0 ≤ L ω (l : ℝ) (q n).1 0}
  have hG_meas : @MeasurableSet (Ω × (Fin d → ℝ)) (ℋ.prod inferInstance)
      (SetValuedMap.graph Φ) := by
    have h_eq : SetValuedMap.graph Φ =
        (Set.univ ×ˢ actionBox d m) ∩
          ⋂ n : ℕ, {p : Ω × (Fin d → ℝ) |
            L p.1 (l : ℝ) p.2 0 ≤ L p.1 (l : ℝ) (q n).1 0} := by
      ext ⟨ω, z⟩
      simp [SetValuedMap.mem_graph_iff, Φ]
    rw [h_eq]
    have h_box_meas : MeasurableSet (actionBox d m) :=
      (isCompact_actionBox d m).isClosed.measurableSet
    have h_lhs_meas : @Measurable (Ω × (Fin d → ℝ)) ℝ (ℋ.prod inferInstance) _
        (fun p ↦ L p.1 (l : ℝ) p.2 0) :=
      hL.measurable.comp
        ((@measurable_fst Ω (Fin d → ℝ) ℋ inferInstance).prodMk
          (measurable_const.prodMk
            ((@measurable_snd Ω (Fin d → ℝ) ℋ inferInstance).prodMk measurable_const)))
    refine (MeasurableSet.univ.prod h_box_meas).inter (MeasurableSet.iInter fun n ↦ ?_)
    have h_rhs_meas : @Measurable (Ω × (Fin d → ℝ)) ℝ (ℋ.prod inferInstance) _
        (fun p ↦ L p.1 (l : ℝ) (q n).1 0) :=
      (hL.measurable_comp measurable_const measurable_const measurable_const).comp
        (@measurable_fst Ω (Fin d → ℝ) ℋ inferInstance)
    exact measurableSet_le h_lhs_meas h_rhs_meas
  have hΦ_ne : ∀ ω : Ω, (Φ ω).Nonempty := fun ω ↦ by
    have hf_cont : Continuous (fun z : Fin d → ℝ ↦ L ω (l : ℝ) z 0) :=
      (hL.continuous ω).comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
    obtain ⟨z₀, hz₀_mem, hz₀_min⟩ :=
      (isCompact_actionBox d m).exists_isMinOn (actionBox_nonempty d m) hf_cont.continuousOn
    exact ⟨z₀, hz₀_mem, fun n ↦ hz₀_min (q n).2⟩
  obtain ⟨M_neg, hM_meas, hM_mem⟩ :=
    @exists_measurable_mem_of_measurableSet_graph Ω (Fin d → ℝ) ℋ (P.trim hm) _ hcomp
      _ _ _ _ Φ hG_meas hΦ_ne
  refine ⟨M_neg, hM_meas, fun ω ↦ mem_actionBox_iff.mp (hM_mem ω).1, fun ω j hj ↦ ?_⟩
  have hf_cont : Continuous (fun y : actionBox d m ↦ L ω (l : ℝ) y.1 0) :=
    ((hL.continuous ω).comp
      (continuous_const.prodMk (continuous_id.prodMk continuous_const))).comp
      continuous_subtype_val
  let S : Set (actionBox d m) := {y : actionBox d m | L ω (l : ℝ) (M_neg ω) 0 ≤ L ω (l : ℝ) y.1 0}
  have hS_closed : IsClosed S := isClosed_le continuous_const hf_cont
  have hS_range : Set.range q ⊆ S := by
    rintro _ ⟨n, rfl⟩
    exact (hM_mem ω).2 n
  have hS_univ : S = Set.univ :=
    Set.eq_univ_of_univ_subset (hq_dense.closure_eq ▸ closure_minimal hS_range hS_closed)
  have hj_mem : (⟨j, mem_actionBox_iff.mpr hj⟩ : actionBox d m) ∈ S := by
    rw [hS_univ]
    exact Set.mem_univ _
  exact hj_mem

private lemma tendsto_rat_of_abs_sub_lt {x : ℝ} {q : ℕ → ℚ}
    (hq : ∀ k : ℕ, |(q k : ℝ) - x| < 1 / ((k : ℝ) + 1)) :
    Tendsto (fun k : ℕ ↦ (q k : ℝ)) atTop (𝓝 x) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ by simpa [Real.norm_eq_abs] using (hq k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)

private lemma tendsto_rat_pi_of_abs_sub_lt {d : ℕ} {j : Fin d → ℝ} {qj : ℕ → Fin d → ℚ}
    (hqj : ∀ (k : ℕ) (i : Fin d), |(qj k i : ℝ) - j i| < 1 / ((k : ℝ) + 1)) :
    Tendsto (fun k : ℕ ↦ (fun i : Fin d ↦ (qj k i : ℝ))) atTop (𝓝 j) :=
  tendsto_pi_nhds.mpr fun i ↦ tendsto_rat_of_abs_sub_lt (fun k ↦ hqj k i)

private lemma exists_rat_approx (x : ℝ) (k : ℕ) :
    ∃ q : ℚ, |(q : ℝ) - x| < 1 / ((k : ℝ) + 1) := by
  have hε : 0 < 1 / ((k : ℝ) + 1) := by positivity
  obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (sub_lt_self x hε)
  exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

private lemma exists_rat_pi_approx {d : ℕ} (j : Fin d → ℝ) (k : ℕ) :
    ∃ qj : Fin d → ℚ, ∀ i : Fin d, |(qj i : ℝ) - j i| < 1 / ((k : ℝ) + 1) := by
  choose qj hqj using fun i : Fin d ↦ exists_rat_approx (j i) k
  exact ⟨qj, hqj⟩

private lemma le_of_rat_large_action {d : ℕ} {f : (Fin d → ℝ) → ℝ → ℝ}
    (hf : Continuous (fun p : (Fin d → ℝ) × ℝ ↦ f p.1 p.2))
    {n : ℕ} {M₀ : ℝ}
    (h_rat : ∀ qh : ℚ, (n : ℝ) ≤ |(qh : ℝ)| →
      ∀ qj : Fin d → ℚ, f (fun i ↦ (qj i : ℝ)) (qh : ℝ) ≤ M₀)
    {h : ℝ} (hh : (n : ℝ) ≤ |h|) (j : Fin d → ℝ) :
    f j h ≤ M₀ := by
  choose qj hqj_err using fun k : ℕ ↦ exists_rat_pi_approx j k
  have h_qh : ∀ k : ℕ, ∃ qh : ℚ,
      (n : ℝ) ≤ |(qh : ℝ)| ∧ |(qh : ℝ) - h| < 1 / ((k : ℝ) + 1) := fun k ↦ by
    have hε : 0 < 1 / ((k : ℝ) + 1) := by positivity
    rcases le_total 0 h with hh0 | hh0
    · have hnh : (n : ℝ) ≤ h := by simpa [abs_of_nonneg hh0] using hh
      obtain ⟨qh, hqh₁, hqh₂⟩ := exists_rat_btwn (lt_add_of_pos_right h hε)
      exact ⟨qh, (hnh.trans hqh₁.le).trans (le_abs_self _),
        abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    · have hnh : (n : ℝ) ≤ -h := by simpa [abs_of_nonpos hh0] using hh
      obtain ⟨qh, hqh₁, hqh₂⟩ := exists_rat_btwn (sub_lt_self h hε)
      exact ⟨qh, (hnh.trans (neg_le_neg hqh₂.le)).trans (neg_le_abs _),
        abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose qh hqh_ge hqh_err using h_qh
  have ht := hf.tendsto (j, h)
  rw [nhds_prod_eq] at ht
  exact le_of_tendsto
    (ht.comp ((tendsto_rat_pi_of_abs_sub_lt hqj_err).prodMk
      (tendsto_rat_of_abs_sub_lt hqh_err)))
    (Filter.Eventually.of_forall fun k ↦ h_rat (qh k) (hqh_ge k) (qj k))

private lemma exists_measurable_natFind_one {ℋ : MeasurableSpace Ω}
    {A : ℕ → Set Ω} (hA_meas : ∀ n : ℕ, MeasurableSet[ℋ] (A n)) (hA_zero : A 0 = ∅) :
    ∃ K : Ω → ℕ, Measurable[ℋ] K ∧ (∀ ω : Ω, 1 ≤ K ω) ∧
      ∀ ω : Ω, (∃ n : ℕ, ω ∈ A n) → ω ∈ A (K ω) := by
  classical
  let K : Ω → ℕ := fun ω ↦ if h : ∃ n : ℕ, ω ∈ A n then Nat.find h else 1
  have hK_one : ∀ ω : Ω, 1 ≤ K ω := fun ω ↦ by
    dsimp only [K]
    split_ifs with h
    · by_contra hlt
      have hmem : ω ∈ A 0 := (Nat.lt_one_iff.mp (not_le.mp hlt)) ▸ Nat.find_spec h
      rw [hA_zero] at hmem
      exact hmem
    · exact le_rfl
  have hK_spec : ∀ ω : Ω, (∃ n : ℕ, ω ∈ A n) → ω ∈ A (K ω) := fun ω h ↦ by
    simp only [K, h, ↓reduceDIte]
    exact Nat.find_spec h
  have h_singleton : ∀ k : ℕ, MeasurableSet[ℋ] (K ⁻¹' {k}) := fun k ↦ by
    rcases eq_or_ne k 0 with rfl | hk0
    · convert @MeasurableSet.empty Ω ℋ
      ext ω
      exact ⟨fun h ↦ Nat.one_le_iff_ne_zero.mp (hK_one ω) h, False.elim⟩
    · rcases eq_or_ne k 1 with rfl | hk1
      · convert (hA_meas 1).union (MeasurableSet.iUnion hA_meas).compl using 1
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union,
          Set.mem_compl_iff, Set.mem_iUnion, not_exists, K]
        by_cases h : ∃ n : ℕ, ω ∈ A n
        · simp only [h, ↓reduceDIte, Nat.find_eq_iff]
          refine ⟨fun ⟨h1, _⟩ ↦ Or.inl h1, ?_⟩
          rintro (h1 | hnone)
          · refine ⟨h1, fun j hj ↦ ?_⟩
            rw [Nat.lt_one_iff.mp hj, hA_zero]
            exact Set.notMem_empty ω
          · obtain ⟨n, hn⟩ := h
            exact False.elim (hnone n hn)
        · simp only [h, ↓reduceDIte, true_iff]
          exact Or.inr (not_exists.mp h)
      · convert (hA_meas k).inter (MeasurableSet.iInter fun j : Fin k ↦ (hA_meas j.1).compl)
          using 1
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
          Set.mem_iInter, Set.mem_compl_iff, K]
        by_cases h : ∃ n : ℕ, ω ∈ A n
        · simp only [h, ↓reduceDIte, Nat.find_eq_iff]
          exact ⟨fun ⟨hk, hlt⟩ ↦ ⟨hk, fun j ↦ hlt j.1 j.2⟩,
            fun ⟨hk, hlt⟩ ↦ ⟨hk, fun j hj ↦ hlt ⟨j, hj⟩⟩⟩
        · simp only [h, ↓reduceDIte, hk1.symm, false_iff, not_and]
          exact fun hmem _ ↦ False.elim (h ⟨k, hmem⟩)
  have hK_meas : Measurable[ℋ] K := fun s _ ↦ by
    have h_pre : K ⁻¹' s = ⋃ k : ℕ, if k ∈ s then K ⁻¹' {k} else ∅ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_iUnion]
      refine ⟨fun hmem ↦ ⟨K ω, by simp [hmem]⟩, ?_⟩
      rintro ⟨k, hk⟩
      by_cases hks : k ∈ s
      · simp only [hks, ↓reduceIte, Set.mem_preimage, Set.mem_singleton_iff] at hk
        rwa [hk]
      · simp [hks] at hk
    rw [h_pre]
    exact MeasurableSet.iUnion fun k ↦ by
      split_ifs
      · exact h_singleton k
      · exact @MeasurableSet.empty Ω ℋ
  exact ⟨K, hK_meas, hK_one, hK_spec⟩

/-- On every compact state-history cell $[l, l + 1] \times [-m, m]^d$, there exists an
$\mathcal{H}$-measurable cutoff $K : \Omega \to \mathbb{N}$ with $1 \le K(\omega)$ everywhere
such that $P$-almost surely, truncating any action $|h| > K(\omega)$ to $0$ does not decrease the
conditional expectation version $L(\omega, x, j, h)$. -/
theorem exists_actionCutoff_le {ℋ 𝒢 mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {M : TransientMarket P ℱ} {d : ℕ} (hd : d < M.T)
    (hℋ𝒢 : ℋ ≤ 𝒢) (h𝒢m : 𝒢 ≤ mΩ)
    (hℋ_null : ∀ s : Set Ω, P s = 0 → MeasurableSet[ℋ] s)
    {C : ℝ} {G₀ : Ω → ℝ → (Fin (d + 1) → ℝ) → ℝ} {Gbar₀ : Ω → ℝ → ℝ}
    (hA1 : HasStepRegularity P d 𝒢 G₀) (hA2 : HasStepUpperEnvelope P d C G₀ Gbar₀)
    (hA3 : HasStepLowerBound P M d 𝒢 G₀)
    {L : Ω → ℝ → (Fin d → ℝ) → ℝ → ℝ} (hL : IsCondExpVersion M d ℋ G₀ L)
    (l : ℤ) (m : ℕ) :
    ∃ K : Ω → ℕ, Measurable[ℋ] K ∧ (∀ ω : Ω, 1 ≤ K ω) ∧
      ∀ᵐ ω ∂P, ∀ x ∈ Set.Icc (l : ℝ) (l + 1),
        ∀ j : Fin d → ℝ, (∀ i : Fin d, |j i| ≤ (m : ℝ)) →
          ∀ h : ℝ, L ω x j h ≤ L ω x j (if |h| ≤ (K ω : ℝ) then h else 0) := by
  have hℋm : ℋ ≤ mΩ := hℋ𝒢.trans h𝒢m
  obtain ⟨M_neg, hM_meas, _, hM_min⟩ :=
    exists_measurable_box_minimizer hℋm hℋ_null hL l m
  let M₀ : Ω → ℝ := fun ω ↦ L ω (l : ℝ) (M_neg ω) 0
  have hM₀_meas : Measurable[ℋ] M₀ :=
    hL.measurable_comp measurable_const hM_meas measurable_const
  let A : ℕ → Set Ω := fun n ↦
    if 1 ≤ n then
      ⋂ qh : ℚ, ⋂ (_ : (n : ℝ) ≤ |(qh : ℝ)|), ⋂ qj : Fin d → ℚ,
        {ω : Ω | L ω ((l : ℝ) + 1) (fun i ↦ (qj i : ℝ)) (qh : ℝ) ≤ M₀ ω}
    else ∅
  have hA_zero : A 0 = ∅ := by simp [A]
  have hA_meas : ∀ n : ℕ, MeasurableSet[ℋ] (A n) := fun n ↦ by
    dsimp only [A]
    split_ifs with hn
    · refine MeasurableSet.iInter fun qh ↦ ?_
      by_cases hqh : (n : ℝ) ≤ |(qh : ℝ)|
      · simp only [hqh, iInter_true]
        refine MeasurableSet.iInter fun qj ↦ ?_
        have h_lhs : Measurable[ℋ] (fun ω ↦ L ω ((l : ℝ) + 1) (fun i ↦ (qj i : ℝ)) (qh : ℝ)) :=
          hL.measurable_comp measurable_const measurable_const measurable_const
        exact measurableSet_le_of_measurable h_lhs hM₀_meas
      · simp [hqh]
    · exact @MeasurableSet.empty Ω ℋ
  obtain ⟨K, hK_meas, hK_one, hK_spec⟩ := exists_measurable_natFind_one hA_meas hA_zero
  refine ⟨K, hK_meas, hK_one, ?_⟩
  filter_upwards [condExpVersion_mono hd h𝒢m hA1 hA2 hA3 hL,
    exists_bound_condExpVersion_le hd hℋ𝒢 h𝒢m hA1 hA2 hA3 hL] with
    ω hω_mono hω_ruin x hx j hj h
  by_cases hh : |h| ≤ (K ω : ℝ)
  · simp only [hh, ↓reduceIte, le_rfl]
  · simp only [hh, ↓reduceIte]
    have hh_ge : (K ω : ℝ) ≤ |h| := le_of_not_ge hh
    have h_ex : ∃ n : ℕ, ω ∈ A n := by
      obtain ⟨R, hR⟩ := hω_ruin ((l : ℝ) + 1) (M₀ ω)
      obtain ⟨N, hN⟩ := exists_nat_ge R
      refine ⟨max 1 N, ?_⟩
      have h1 : 1 ≤ max 1 N := le_max_left 1 N
      simp only [A, h1, ↓reduceIte, Set.mem_iInter, Set.mem_ofPred_eq]
      intro qh hqh qj
      have hR_le : R ≤ |(qh : ℝ)| :=
        hN.trans ((Nat.cast_le.mpr (le_max_right 1 N)).trans hqh)
      exact hR (qh : ℝ) hR_le (fun i ↦ (qj i : ℝ))
    have hωA : ω ∈ A (K ω) := hK_spec ω h_ex
    simp only [A, hK_one ω, ↓reduceIte, Set.mem_iInter, Set.mem_ofPred_eq] at hωA
    have hf_cont : Continuous (fun p : (Fin d → ℝ) × ℝ ↦ L ω ((l : ℝ) + 1) p.1 p.2) :=
      (hL.continuous ω).comp (continuous_const.prodMk continuous_id)
    have h_step2 : L ω ((l : ℝ) + 1) j h ≤ M₀ ω :=
      le_of_rat_large_action hf_cont hωA hh_ge j
    calc L ω x j h
        ≤ L ω ((l : ℝ) + 1) j h := hω_mono x ((l : ℝ) + 1) hx.2 j h
      _ ≤ M₀ ω := h_step2
      _ ≤ L ω (l : ℝ) j 0 := hM_min ω j hj
      _ ≤ L ω x j 0 := hω_mono (l : ℝ) x hx.1 j 0

end ActionCutoff

/-! ### 2. Action Payoff Family and Pointwise Conditional Essential Supremum API -/

section PointwiseEssSupAPI

variable {Ω : Type*}

/-- Family of $\mathcal{H}$-measurable action payoffs
$\{\omega \mapsto L(\omega, x, j, H(\omega)) \mid H : \Omega \to \mathbb{R},\,
\mathrm{Measurable}[\mathcal{H}]\, H\}$ at fixed wealth $x \in \mathbb{R}$ and past trading
increments $j \in \mathbb{R}^d$. -/
def actionPayoffFamily {d : ℕ} (ℋ : MeasurableSpace Ω)
    (L : Ω → ℝ → (Fin d → ℝ) → ℝ → ℝ) (x : ℝ) (j : Fin d → ℝ) : Set (Ω → ℝ) :=
  {U : Ω → ℝ | ∃ H : Ω → ℝ, Measurable[ℋ] H ∧ U = fun ω ↦ L ω x j (H ω)}

/-- Definitional unfolding of `actionPayoffFamily`. -/
theorem actionPayoffFamily_def {d : ℕ} (ℋ : MeasurableSpace Ω)
    (L : Ω → ℝ → (Fin d → ℝ) → ℝ → ℝ) (x : ℝ) (j : Fin d → ℝ) :
    actionPayoffFamily ℋ L x j =
      {U : Ω → ℝ | ∃ H : Ω → ℝ, Measurable[ℋ] H ∧ U = fun ω ↦ L ω x j (H ω)} := by
  rfl

/-- Membership characterization for `actionPayoffFamily`. -/
@[simp, grind =]
theorem mem_actionPayoffFamily_iff {d : ℕ} {ℋ : MeasurableSpace Ω}
    {L : Ω → ℝ → (Fin d → ℝ) → ℝ → ℝ} {x : ℝ} {j : Fin d → ℝ} {U : Ω → ℝ} :
    U ∈ actionPayoffFamily ℋ L x j ↔
      ∃ H : Ω → ℝ, Measurable[ℋ] H ∧ U = fun ω ↦ L ω x j (H ω) := by
  rfl

/-- `actionPayoffFamily` is nonempty, witnessed by the zero action $H \equiv 0$. -/
theorem actionPayoffFamily_nonempty {d : ℕ} (ℋ : MeasurableSpace Ω)
    (L : Ω → ℝ → (Fin d → ℝ) → ℝ → ℝ) (x : ℝ) (j : Fin d → ℝ) :
    (actionPayoffFamily ℋ L x j).Nonempty :=
  ⟨fun ω ↦ L ω x j 0, 0, measurable_const, rfl⟩

/-- Predicate stating that $G : \Omega \to \mathbb{R} \to (\mathrm{Fin}\, d \to \mathbb{R}) \to
\mathbb{R}$ is jointly $(\mathcal{H} \otimes \mathcal{B}(\mathbb{R} \times \mathbb{R}^d))$-
measurable, everywhere continuous in $(x, j)$, everywhere monotone in $x$, and a
`(P.trim hℋ)`-essential supremum of `actionPayoffFamily ℋ L x j` at every fixed $(x, j)$. -/
def IsPointwiseEssSupVersion {mΩ : MeasurableSpace Ω} (P : Measure Ω) (d : ℕ)
    (ℋ : MeasurableSpace Ω) (hℋ : ℋ ≤ mΩ) (L : Ω → ℝ → (Fin d → ℝ) → ℝ → ℝ)
    (G : Ω → ℝ → (Fin d → ℝ) → ℝ) : Prop :=
  Measurable[ℋ.prod inferInstance] (fun p : Ω × ℝ × (Fin d → ℝ) ↦ G p.1 p.2.1 p.2.2) ∧
    (∀ ω : Ω, Continuous (fun p : ℝ × (Fin d → ℝ) ↦ G ω p.1 p.2)) ∧
    (∀ (ω : Ω) (j : Fin d → ℝ), Monotone (fun x : ℝ ↦ G ω x j)) ∧
    ∀ (x : ℝ) (j : Fin d → ℝ),
      IsFamilyEssSup (P.trim hℋ) (actionPayoffFamily ℋ L x j) (fun ω ↦ G ω x j)

/-- Unfolding characterization of `IsPointwiseEssSupVersion`. -/
theorem isPointwiseEssSupVersion_iff {mΩ : MeasurableSpace Ω} (P : Measure Ω) (d : ℕ)
    (ℋ : MeasurableSpace Ω) (hℋ : ℋ ≤ mΩ) (L : Ω → ℝ → (Fin d → ℝ) → ℝ → ℝ)
    (G : Ω → ℝ → (Fin d → ℝ) → ℝ) :
    IsPointwiseEssSupVersion P d ℋ hℋ L G ↔
      Measurable[ℋ.prod inferInstance] (fun p : Ω × ℝ × (Fin d → ℝ) ↦ G p.1 p.2.1 p.2.2) ∧
        (∀ ω : Ω, Continuous (fun p : ℝ × (Fin d → ℝ) ↦ G ω p.1 p.2)) ∧
        (∀ (ω : Ω) (j : Fin d → ℝ), Monotone (fun x : ℝ ↦ G ω x j)) ∧
        ∀ (x : ℝ) (j : Fin d → ℝ),
          IsFamilyEssSup (P.trim hℋ) (actionPayoffFamily ℋ L x j) (fun ω ↦ G ω x j) := by
  rfl

/-- Joint $(\mathcal{H} \otimes \mathcal{B}(\mathbb{R} \times \mathbb{R}^d))$-measurability
extracted from `IsPointwiseEssSupVersion`. -/
theorem IsPointwiseEssSupVersion.measurable {mΩ : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}
    {ℋ : MeasurableSpace Ω} {hℋ : ℋ ≤ mΩ} {L : Ω → ℝ → (Fin d → ℝ) → ℝ → ℝ}
    {G : Ω → ℝ → (Fin d → ℝ) → ℝ} (hG : IsPointwiseEssSupVersion P d ℋ hℋ L G) :
    Measurable[ℋ.prod inferInstance] (fun p : Ω × ℝ × (Fin d → ℝ) ↦ G p.1 p.2.1 p.2.2) :=
  hG.1

/-- Pathwise joint continuity in $(x, j)$ extracted from `IsPointwiseEssSupVersion`. -/
theorem IsPointwiseEssSupVersion.continuous {mΩ : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}
    {ℋ : MeasurableSpace Ω} {hℋ : ℋ ≤ mΩ} {L : Ω → ℝ → (Fin d → ℝ) → ℝ → ℝ}
    {G : Ω → ℝ → (Fin d → ℝ) → ℝ} (hG : IsPointwiseEssSupVersion P d ℋ hℋ L G) (ω : Ω) :
    Continuous (fun p : ℝ × (Fin d → ℝ) ↦ G ω p.1 p.2) :=
  hG.2.1 ω

/-- Pathwise monotonicity in wealth $x$ extracted from `IsPointwiseEssSupVersion`. -/
theorem IsPointwiseEssSupVersion.monotone {mΩ : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}
    {ℋ : MeasurableSpace Ω} {hℋ : ℋ ≤ mΩ} {L : Ω → ℝ → (Fin d → ℝ) → ℝ → ℝ}
    {G : Ω → ℝ → (Fin d → ℝ) → ℝ} (hG : IsPointwiseEssSupVersion P d ℋ hℋ L G)
    (ω : Ω) (j : Fin d → ℝ) :
    Monotone (fun x : ℝ ↦ G ω x j) :=
  hG.2.2.1 ω j

/-- Pointwise `(P.trim hℋ)`-essential-supremum property extracted from
`IsPointwiseEssSupVersion`. -/
theorem IsPointwiseEssSupVersion.isFamilyEssSup {mΩ : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}
    {ℋ : MeasurableSpace Ω} {hℋ : ℋ ≤ mΩ} {L : Ω → ℝ → (Fin d → ℝ) → ℝ → ℝ}
    {G : Ω → ℝ → (Fin d → ℝ) → ℝ} (hG : IsPointwiseEssSupVersion P d ℋ hℋ L G)
    (x : ℝ) (j : Fin d → ℝ) :
    IsFamilyEssSup (P.trim hℋ) (actionPayoffFamily ℋ L x j) (fun ω ↦ G ω x j) :=
  hG.2.2.2 x j

/-- Substitution of $\mathcal{H}$-measurable state variables $(X, J)$ into $G$ is
$\mathcal{H}$-measurable. -/
theorem IsPointwiseEssSupVersion.measurable_comp {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {d : ℕ} {ℋ : MeasurableSpace Ω} {hℋ : ℋ ≤ mΩ} {L : Ω → ℝ → (Fin d → ℝ) → ℝ → ℝ}
    {G : Ω → ℝ → (Fin d → ℝ) → ℝ} (hG : IsPointwiseEssSupVersion P d ℋ hℋ L G)
    {X : Ω → ℝ} {J : Ω → Fin d → ℝ} (hX : Measurable[ℋ] X) (hJ : Measurable[ℋ] J) :
    Measurable[ℋ] (fun ω ↦ G ω (X ω) (J ω)) :=
  hG.measurable.comp (measurable_id.prodMk (hX.prodMk hJ))

/-- When $d = d' + 1$, any `IsPointwiseEssSupVersion` satisfies `HasStepRegularity` at dimension
$d'$ with respect to $\mathcal{H}$. -/
theorem IsPointwiseEssSupVersion.hasStepRegularity {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {d' : ℕ} {ℋ : MeasurableSpace Ω} {hℋ : ℋ ≤ mΩ}
    {L : Ω → ℝ → (Fin (d' + 1) → ℝ) → ℝ → ℝ}
    {G : Ω → ℝ → (Fin (d' + 1) → ℝ) → ℝ}
    (hG : IsPointwiseEssSupVersion P (d' + 1) ℋ hℋ L G) :
    HasStepRegularity P d' ℋ G :=
  hasStepRegularity_iff P d' ℋ G |>.mpr
    ⟨hG.measurable, ae_of_all P fun ω ↦ ⟨hG.continuous ω, hG.monotone ω⟩⟩

/-- Pointwise almost-sure upper-bound property $L(\omega, x, j, H(\omega)) \le G(\omega, x, j)$
for every $\mathcal{H}$-measurable action $H : \Omega \to \mathbb{R}$. -/
theorem IsPointwiseEssSupVersion.le_ae {mΩ : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}
    {ℋ : MeasurableSpace Ω} {hℋ : ℋ ≤ mΩ} {L : Ω → ℝ → (Fin d → ℝ) → ℝ → ℝ}
    {G : Ω → ℝ → (Fin d → ℝ) → ℝ} (hG : IsPointwiseEssSupVersion P d ℋ hℋ L G)
    (x : ℝ) (j : Fin d → ℝ) {H : Ω → ℝ} (hH : Measurable[ℋ] H) :
    (fun ω ↦ L ω x j (H ω)) ≤ᵐ[P] fun ω ↦ G ω x j :=
  ae_of_ae_trim hℋ ((hG.isFamilyEssSup x j).le_ae ⟨H, hH, rfl⟩)

/-- Pointwise $P$-a.s. identification of `familyEssSup (P.trim hℋ) (actionPayoffFamily ℋ L x j)`
with $\omega \mapsto G(\omega, x, j)$. -/
theorem IsPointwiseEssSupVersion.familyEssSup_ae_eq {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ} {M : TransientMarket P ℱ} {d : ℕ}
    {ℋ : MeasurableSpace Ω} {hℋ : ℋ ≤ mΩ}
    {G₀ : Ω → ℝ → (Fin (d + 1) → ℝ) → ℝ} {L : Ω → ℝ → (Fin d → ℝ) → ℝ → ℝ}
    {G : Ω → ℝ → (Fin d → ℝ) → ℝ}
    (hG : IsPointwiseEssSupVersion P d ℋ hℋ L G)
    (hL : IsCondExpVersion M d ℋ G₀ L) (x : ℝ) (j : Fin d → ℝ) :
    familyEssSup (P.trim hℋ) (actionPayoffFamily ℋ L x j) =ᵐ[P] fun ω ↦ G ω x j := by
  have h𝒰_meas : ∀ U ∈ actionPayoffFamily ℋ L x j, AEMeasurable[ℋ] U (P.trim hℋ) := by
    rintro _ ⟨H, hH, rfl⟩
    exact (hL.measurable_comp measurable_const measurable_const hH).aemeasurable
  have hB : ∃ B : Ω → ℝ, AEMeasurable[ℋ] B (P.trim hℋ) ∧
      ∀ U ∈ actionPayoffFamily ℋ L x j, U ≤ᵐ[P.trim hℋ] B :=
    ⟨fun ω ↦ G ω x j, (hG.isFamilyEssSup x j).aemeasurable,
      fun _ hU ↦ (hG.isFamilyEssSup x j).le_ae hU⟩
  have h_fam : IsFamilyEssSup (P.trim hℋ) (actionPayoffFamily ℋ L x j)
      (familyEssSup (P.trim hℋ) (actionPayoffFamily ℋ L x j)) :=
    isFamilyEssSup_familyEssSup (μ := P.trim hℋ) (actionPayoffFamily_nonempty ℋ L x j) h𝒰_meas hB
  exact ae_of_ae_trim hℋ (h_fam.ae_eq (hG.isFamilyEssSup x j))

/-- Simultaneous almost-sure global upper bound $G(\omega, x, j) \le C$ inherited from $L$. -/
theorem IsPointwiseEssSupVersion.ae_le_const {ℋ 𝒢 mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {M : TransientMarket P ℱ} {d : ℕ} (hd : d < M.T)
    (hℋ𝒢 : ℋ ≤ 𝒢) (h𝒢m : 𝒢 ≤ mΩ) {hℋ : ℋ ≤ mΩ}
    {C : ℝ} {G₀ : Ω → ℝ → (Fin (d + 1) → ℝ) → ℝ} {Gbar₀ : Ω → ℝ → ℝ}
    (hA1 : HasStepRegularity P d 𝒢 G₀) (hA2 : HasStepUpperEnvelope P d C G₀ Gbar₀)
    (hA3 : HasStepLowerBound P M d 𝒢 G₀)
    {L : Ω → ℝ → (Fin d → ℝ) → ℝ → ℝ} {G : Ω → ℝ → (Fin d → ℝ) → ℝ}
    (hG : IsPointwiseEssSupVersion P d ℋ hℋ L G)
    (hL : IsCondExpVersion M d ℋ G₀ L) :
    ∀ᵐ ω ∂P, ∀ (x : ℝ) (j : Fin d → ℝ), G ω x j ≤ C := by
  have hL_bdd := hL.ae_le_const hd hℋ𝒢 h𝒢m hA1 hA2 hA3
  have h_pt : ∀ (x : ℝ) (j : Fin d → ℝ), (fun ω ↦ G ω x j) ≤ᵐ[P] fun _ ↦ C := by
    intro x j
    have hU_trim : ∀ U ∈ actionPayoffFamily ℋ L x j, U ≤ᵐ[P.trim hℋ] fun _ ↦ C := by
      rintro _ ⟨H, hH, rfl⟩
      have hset : MeasurableSet[ℋ] {ω : Ω | ¬ L ω x j (H ω) ≤ C} :=
        (measurableSet_le (hL.measurable_comp measurable_const measurable_const hH)
          measurable_const).compl
      rw [Filter.EventuallyLE, ae_iff, trim_measurableSet_eq hℋ hset]
      exact ae_iff.mp (hL_bdd.mono fun ω hω ↦ hω x j (H ω))
    exact ae_of_ae_trim hℋ ((hG.isFamilyEssSup x j).ae_le measurable_const.aemeasurable hU_trim)
  have h_rat : ∀ᵐ ω ∂P, ∀ p : ℚ × (Fin d → ℚ),
      G ω (p.1 : ℝ) (fun i ↦ (p.2 i : ℝ)) ≤ C :=
    ae_all_iff.mpr fun p ↦ h_pt (p.1 : ℝ) (fun i ↦ (p.2 i : ℝ))
  filter_upwards [h_rat] with ω hω x j
  choose qx hqx_err using fun k : ℕ ↦ exists_rat_approx x k
  choose qj hqj_err using fun k : ℕ ↦ exists_rat_pi_approx j k
  have ht := (hG.continuous ω).tendsto (x, j)
  rw [nhds_prod_eq] at ht
  exact le_of_tendsto
    (ht.comp ((tendsto_rat_of_abs_sub_lt hqx_err).prodMk
      (tendsto_rat_pi_of_abs_sub_lt hqj_err)))
    (Filter.Eventually.of_forall fun k ↦ hω (qx k, qj k))

end PointwiseEssSupAPI

/-! ### 3. Construction of the Pointwise Conditional Essential Supremum -/

section PointwiseEssSupConstruction

variable {Ω : Type*}

private lemma continuous_sSup_Icc_of_continuous {d : ℕ}
    {f : ℝ → (Fin d → ℝ) → ℝ → ℝ}
    (hf : Continuous (fun p : ℝ × (Fin d → ℝ) × ℝ ↦ f p.1 p.2.1 p.2.2))
    {r : ℝ} (hr : 0 ≤ r) :
    Continuous
      (fun p : ℝ × (Fin d → ℝ) ↦ sSup ((fun h : ℝ ↦ f p.1 p.2 h) '' Set.Icc (-r) r)) := by
  let B : ℝ × (Fin d → ℝ) → ℝ := fun p ↦ sSup ((fun h : ℝ ↦ f p.1 p.2 h) '' Set.Icc (-r) r)
  have hIcc_ne : (Set.Icc (-r) r).Nonempty := ⟨0, by linarith, hr⟩
  have h_img_ne :
      ∀ p : ℝ × (Fin d → ℝ), ((fun h : ℝ ↦ f p.1 p.2 h) '' Set.Icc (-r) r).Nonempty :=
    fun p ↦ hIcc_ne.image _
  have h_img_bdd :
      ∀ p : ℝ × (Fin d → ℝ), BddAbove ((fun h : ℝ ↦ f p.1 p.2 h) '' Set.Icc (-r) r) :=
    fun p ↦ (isCompact_Icc.image
      (hf.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))).bddAbove
  refine SeqContinuous.continuous fun u p hup ↦ tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    obtain ⟨_, ⟨h₀, hh₀_mem, rfl⟩, hah₀⟩ := (lt_csSup_iff (h_img_bdd p) (h_img_ne p)).mp ha
    have ht : Tendsto (fun n : ℕ ↦ f (u n).1 (u n).2 h₀) atTop (𝓝 (f p.1 p.2 h₀)) := by
      have h_pt := hf.tendsto (p.1, (p.2, h₀))
      rw [nhds_prod_eq, nhds_prod_eq] at h_pt
      exact h_pt.comp
        ((continuous_fst.tendsto p |>.comp hup).prodMk
          ((continuous_snd.tendsto p |>.comp hup).prodMk tendsto_const_nhds))
    filter_upwards [(tendsto_order.mp ht).1 a hah₀] with n hn
    exact hn.trans_le (le_csSup (h_img_bdd (u n)) ⟨h₀, hh₀_mem, rfl⟩)
  · intro b hb
    by_contra hnot
    rw [Filter.not_eventually] at hnot
    have hfreq : ∃ᶠ n : ℕ in atTop, b ≤ B (u n) := hnot.mono fun _ hn ↦ not_lt.mp hn
    have h_att : ∀ n : ℕ, ∃ h_star ∈ Set.Icc (-r) r, B (u n) = f (u n).1 (u n).2 h_star := by
      intro n
      have h_cont_n : Continuous (fun h : ℝ ↦ f (u n).1 (u n).2 h) :=
        hf.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
      obtain ⟨h_star, hh_mem, hh_max⟩ :=
        isCompact_Icc.exists_isMaxOn hIcc_ne h_cont_n.continuousOn
      refine ⟨h_star, hh_mem, le_antisymm ?_ (le_csSup (h_img_bdd (u n)) ⟨h_star, hh_mem, rfl⟩)⟩
      refine csSup_le (h_img_ne (u n)) ?_
      rintro _ ⟨h', hh', rfl⟩
      exact hh_max hh'
    choose h_star hh_star_mem hh_star_eq using h_att
    obtain ⟨nk, hnk_mono, hnk_ge⟩ := Filter.extraction_of_frequently_atTop hfreq
    obtain ⟨h_lim, hh_lim_mem, φ, hφ_mono, hφ_lim⟩ :=
      isCompact_Icc.tendsto_subseq fun k : ℕ ↦ hh_star_mem (nk k)
    let ak : ℕ → ℕ := fun k ↦ nk (φ k)
    have hak_tend : Tendsto ak atTop atTop :=
      hnk_mono.tendsto_atTop.comp hφ_mono.tendsto_atTop
    have hu_sub : Tendsto (fun k : ℕ ↦ u (ak k)) atTop (𝓝 p) := hup.comp hak_tend
    have hf_sub : Tendsto (fun k : ℕ ↦ f (u (ak k)).1 (u (ak k)).2 (h_star (ak k))) atTop
        (𝓝 (f p.1 p.2 h_lim)) := by
      have h_pt := hf.tendsto (p.1, (p.2, h_lim))
      rw [nhds_prod_eq, nhds_prod_eq] at h_pt
      exact h_pt.comp
        ((continuous_fst.tendsto p |>.comp hu_sub).prodMk
          ((continuous_snd.tendsto p |>.comp hu_sub).prodMk hφ_lim))
    have hb_le_lim : b ≤ f p.1 p.2 h_lim :=
      ge_of_tendsto hf_sub (Filter.Eventually.of_forall fun k ↦ by
        rw [← hh_star_eq (ak k)]
        exact hnk_ge (φ k))
    have h_lim_le_B : f p.1 p.2 h_lim ≤ B p :=
      le_csSup (h_img_bdd p) ⟨h_lim, hh_lim_mem, rfl⟩
    exact not_lt_of_ge (hb_le_lim.trans h_lim_le_B) hb

private lemma monotone_sSup_Icc_of_monotone {d : ℕ}
    {f : ℝ → (Fin d → ℝ) → ℝ → ℝ}
    (hf : Continuous (fun p : ℝ × (Fin d → ℝ) × ℝ ↦ f p.1 p.2.1 p.2.2))
    (hmono : ∀ (x₁ x₂ : ℝ), x₁ ≤ x₂ → ∀ (j : Fin d → ℝ) (h : ℝ), f x₁ j h ≤ f x₂ j h)
    {r : ℝ} (hr : 0 ≤ r) (j : Fin d → ℝ) :
    Monotone (fun x : ℝ ↦ sSup ((fun h : ℝ ↦ f x j h) '' Set.Icc (-r) r)) := by
  intro x₁ x₂ hx
  have hIcc_ne : (Set.Icc (-r) r).Nonempty := ⟨0, by linarith, hr⟩
  have h_bdd₂ : BddAbove ((fun h : ℝ ↦ f x₂ j h) '' Set.Icc (-r) r) :=
    (isCompact_Icc.image
      (hf.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))).bddAbove
  refine csSup_le (hIcc_ne.image _) ?_
  rintro _ ⟨h, hh, rfl⟩
  exact (hmono x₁ x₂ hx j h).trans (le_csSup h_bdd₂ ⟨h, hh, rfl⟩)

private lemma approx_rat_in_int_Icc {a b : ℤ} {x : ℝ}
    (hx : x ∈ Set.Icc (a : ℝ) (b : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℚ, (q : ℝ) ∈ Set.Icc (a : ℝ) (b : ℝ) ∧ |(q : ℝ) - x| < ε := by
  have hab : a ≤ b := Int.cast_le.mp (hx.1.trans hx.2)
  rcases eq_or_lt_of_le hab with rfl | hlt
  · refine ⟨(a : ℚ), ?_, ?_⟩
    · simp only [Rat.cast_intCast, Set.mem_Icc, le_rfl, and_self]
    · have hxa : x = (a : ℝ) := le_antisymm hx.2 hx.1
      simpa [hxa, Rat.cast_intCast] using hε
  · have h_lo_lt_hi : max (x - ε) (a : ℝ) < min (x + ε) (b : ℝ) := by
      have habR : (a : ℝ) < (b : ℝ) := Int.cast_lt.mpr hlt
      exact max_lt (lt_min (by linarith) (by linarith [hx.2]))
        (lt_min (by linarith [hx.1]) habR)
    obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn h_lo_lt_hi
    have hq_a : (a : ℝ) ≤ (q : ℝ) := (le_max_right _ _).trans hq₁.le
    have hq_b : (q : ℝ) ≤ (b : ℝ) := hq₂.le.trans (min_le_right _ _)
    have hq_lo : x - ε < (q : ℝ) := (le_max_left _ _).trans_lt hq₁
    have hq_hi : (q : ℝ) < x + ε := hq₂.trans_le (min_le_left _ _)
    exact ⟨q, ⟨hq_a, hq_b⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

private lemma eq_on_cell_overlap_of_rat_eq {d : ℕ}
    {F₁ F₂ : ℝ → (Fin d → ℝ) → ℝ}
    (hF₁ : Continuous (fun p : ℝ × (Fin d → ℝ) ↦ F₁ p.1 p.2))
    (hF₂ : Continuous (fun p : ℝ × (Fin d → ℝ) ↦ F₂ p.1 p.2))
    {l₁ l₂ : ℤ} {m₁ m₂ : ℕ}
    (h_rat : ∀ (qx : ℚ) (qj : Fin d → ℚ),
      (qx : ℝ) ∈ Set.Icc (l₁ : ℝ) (l₁ + 1) ∩ Set.Icc (l₂ : ℝ) (l₂ + 1) →
      (∀ i : Fin d, |(qj i : ℝ)| ≤ (min m₁ m₂ : ℕ)) →
      F₁ (qx : ℝ) (fun i ↦ (qj i : ℝ)) = F₂ (qx : ℝ) (fun i ↦ (qj i : ℝ)))
    {x : ℝ} {j : Fin d → ℝ}
    (hx₁ : x ∈ Set.Icc (l₁ : ℝ) (l₁ + 1)) (hx₂ : x ∈ Set.Icc (l₂ : ℝ) (l₂ + 1))
    (hj₁ : ∀ i : Fin d, |j i| ≤ (m₁ : ℝ)) (hj₂ : ∀ i : Fin d, |j i| ≤ (m₂ : ℝ)) :
    F₁ x j = F₂ x j := by
  let a : ℤ := max l₁ l₂
  let b : ℤ := min (l₁ + 1) (l₂ + 1)
  let M : ℕ := min m₁ m₂
  have hx_ab : x ∈ Set.Icc (a : ℝ) (b : ℝ) :=
    ⟨by simpa only [a, Int.cast_max] using max_le hx₁.1 hx₂.1,
      by simpa only [b, Int.cast_min, Int.cast_add, Int.cast_one] using le_min hx₁.2 hx₂.2⟩
  have hj_M : ∀ i : Fin d, j i ∈ Set.Icc ((-(M : ℤ) : ℤ) : ℝ) ((M : ℤ) : ℝ) := fun i ↦ by
    simpa [M, Int.cast_neg, Int.cast_natCast, Nat.cast_min, abs_le] using le_min (hj₁ i) (hj₂ i)
  have h_app : ∀ k : ℕ, ∃ (qx : ℚ) (qj : Fin d → ℚ),
      (qx : ℝ) ∈ Set.Icc (l₁ : ℝ) (l₁ + 1) ∩ Set.Icc (l₂ : ℝ) (l₂ + 1) ∧
      (∀ i : Fin d, |(qj i : ℝ)| ≤ (M : ℝ)) ∧
      |(qx : ℝ) - x| < 1 / ((k : ℝ) + 1) ∧
      ∀ i : Fin d, |(qj i : ℝ) - j i| < 1 / ((k : ℝ) + 1) := fun k ↦ by
    have hε : 0 < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨qx, hqx_ab, hqx_err⟩ := approx_rat_in_int_Icc hx_ab hε
    choose qj hqj_ab hqj_err using fun i : Fin d ↦ approx_rat_in_int_Icc (hj_M i) hε
    have hqx_mem : (qx : ℝ) ∈ Set.Icc (l₁ : ℝ) (l₁ + 1) ∩ Set.Icc (l₂ : ℝ) (l₂ + 1) :=
      ⟨⟨(Int.cast_le.mpr (le_max_left l₁ l₂)).trans hqx_ab.1,
          hqx_ab.2.trans (by simp [b, Int.cast_add, Int.cast_one])⟩,
        ⟨(Int.cast_le.mpr (le_max_right l₁ l₂)).trans hqx_ab.1,
          hqx_ab.2.trans (by simp [b, Int.cast_add, Int.cast_one])⟩⟩
    exact ⟨qx, qj, hqx_mem,
      fun i ↦ by simpa [Int.cast_neg, Int.cast_natCast, abs_le] using hqj_ab i,
      hqx_err, hqj_err⟩
  choose qx qj hqx_mem hqj_M hqx_err hqj_err using h_app
  have ht₁ := hF₁.tendsto (x, j)
  have ht₂ := hF₂.tendsto (x, j)
  rw [nhds_prod_eq] at ht₁ ht₂
  have h_prod := (tendsto_rat_of_abs_sub_lt hqx_err).prodMk
    (tendsto_rat_pi_of_abs_sub_lt hqj_err)
  exact tendsto_nhds_unique (ht₁.comp h_prod)
    ((ht₂.comp h_prod).congr fun k ↦ (h_rat (qx k) (qj k) (hqx_mem k) (hqj_M k)).symm)

private lemma isFamilyEssSup_sSup_Icc_cell {ℋ mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ}
    {M : TransientMarket P ℱ} {d : ℕ} (hℋ : ℋ ≤ mΩ)
    (hℋ_null : ∀ s : Set Ω, P s = 0 → MeasurableSet[ℋ] s)
    {G₀ : Ω → ℝ → (Fin (d + 1) → ℝ) → ℝ}
    {L : Ω → ℝ → (Fin d → ℝ) → ℝ → ℝ} (hL : IsCondExpVersion M d ℋ G₀ L)
    {K : Ω → ℕ} (hK_meas : Measurable[ℋ] K) (hK_one : ∀ ω : Ω, 1 ≤ K ω)
    {l : ℤ} {m : ℕ}
    (hK_cut : ∀ᵐ ω ∂P, ∀ x ∈ Set.Icc (l : ℝ) (l + 1),
      ∀ j : Fin d → ℝ, (∀ i : Fin d, |j i| ≤ (m : ℝ)) →
        ∀ h : ℝ, L ω x j h ≤ L ω x j (if |h| ≤ (K ω : ℝ) then h else 0))
    {x : ℝ} (hx : x ∈ Set.Icc (l : ℝ) (l + 1))
    {j : Fin d → ℝ} (hj : ∀ i : Fin d, |j i| ≤ (m : ℝ)) :
    Measurable[ℋ]
        (fun ω ↦ sSup ((fun h : ℝ ↦ L ω x j h) '' Set.Icc (-(K ω : ℝ)) (K ω : ℝ))) ∧
      IsFamilyEssSup (P.trim hℋ) (actionPayoffFamily ℋ L x j)
        (fun ω ↦ sSup ((fun h : ℝ ↦ L ω x j h) '' Set.Icc (-(K ω : ℝ)) (K ω : ℝ))) := by
  have hcomp : (P.trim hℋ).IsComplete := isComplete_trim_of_null hℋ hℋ_null
  let F : Ω → ℝ → ℝ := fun ω h ↦ L ω x j h
  let KR : Ω → ℝ := fun ω ↦ (K ω : ℝ)
  have hF_cont : ∀ᵐ ω ∂(P.trim hℋ), Continuous (F ω) :=
    ae_of_all _ fun ω ↦
      (hL.continuous ω).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hF_meas : ∀ y : ℝ, Measurable[ℋ] (fun ω ↦ F ω y) := fun y ↦
    hL.measurable_comp measurable_const measurable_const measurable_const
  have hKR_meas : Measurable[ℋ] KR := Measurable.of_discrete.comp hK_meas
  have hKR_nn : ∀ ω : Ω, 0 ≤ KR ω := fun ω ↦ Nat.cast_nonneg (K ω)
  have hKR_pos : ∀ᵐ ω ∂P, 0 < KR ω :=
    ae_of_all P fun ω ↦ Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (hK_one ω))
  have h_meas : Measurable[ℋ] (fun ω ↦ sSup ((F ω) '' Set.Icc (-KR ω) (KR ω))) :=
    measurable_sSup_Icc_of_trim_caratheodory hℋ hF_cont hF_meas hKR_meas hKR_pos
  have h_ess_bdd : IsFamilyEssSup (P.trim hℋ) (caratheodoryIccFamily (mΩ := ℋ) F KR)
      (fun ω ↦ sSup ((F ω) '' Set.Icc (-KR ω) (KR ω))) :=
    isFamilyEssSup_trim_caratheodory_Icc hℋ hF_cont hF_meas hKR_meas hKR_nn hKR_pos
  refine ⟨h_meas, isFamilyEssSup_iff _ _ _ |>.mpr ⟨h_meas.aemeasurable, ?_, ?_⟩⟩
  · rintro _ ⟨H, hH, rfl⟩
    let H_cut : Ω → ℝ := fun ω ↦ if |H ω| ≤ KR ω then H ω else 0
    have hH_cut_meas : Measurable[ℋ] H_cut :=
      Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hH) hKR_meas)
        hH measurable_const
    have hH_cut_bdd : ∀ ω : Ω, |H_cut ω| ≤ KR ω := fun ω ↦ by
      dsimp only [H_cut]
      split_ifs with hle
      · exact hle
      · simpa using hKR_nn ω
    have h_mem_bdd : (fun ω ↦ F ω (H_cut ω)) ∈ caratheodoryIccFamily (mΩ := ℋ) F KR :=
      (@mem_caratheodoryIccFamily_iff Ω ℋ F KR _).mpr ⟨H_cut, hH_cut_meas, hH_cut_bdd, rfl⟩
    have h_le_cut : (fun ω ↦ F ω (H ω)) ≤ᵐ[P.trim hℋ] fun ω ↦ F ω (H_cut ω) :=
      (ae_trim_iff_ae_of_null hℋ hℋ_null).mpr
        (hK_cut.mono fun ω hω ↦ hω x hx j hj (H ω))
    exact h_le_cut.trans (h_ess_bdd.le_ae h_mem_bdd)
  · intro Z hZ hUZ
    refine h_ess_bdd.ae_le hZ fun U hU ↦ ?_
    obtain ⟨ξ, hξ_meas, _, rfl⟩ := (@mem_caratheodoryIccFamily_iff Ω ℋ F KR U).mp hU
    exact hUZ _ ⟨ξ, hξ_meas, rfl⟩

private lemma continuous_glued_cells {d : ℕ}
    {B : ℤ → ℕ → ℝ → (Fin d → ℝ) → ℝ}
    (hB_cont : ∀ (l : ℤ) (m : ℕ), Continuous (fun p : ℝ × (Fin d → ℝ) ↦ B l m p.1 p.2))
    {g : ℝ → (Fin d → ℝ) → ℝ}
    (hg_eq : ∀ (l : ℤ) (m : ℕ) {x : ℝ} (_ : x ∈ Set.Icc (l : ℝ) (l + 1))
      {j : Fin d → ℝ} (_ : ∀ i : Fin d, |j i| ≤ (m : ℝ)), g x j = B l m x j) :
    Continuous (fun p : ℝ × (Fin d → ℝ) ↦ g p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, j₀⟩
  let l : ℤ := ⌊x₀⌋
  let m : ℕ := ⌈∑ i : Fin d, |j₀ i|⌉₊ + 1
  let F₁ : Set (ℝ × (Fin d → ℝ)) :=
    Set.Icc ((l - 1 : ℤ) : ℝ) ((l - 1 : ℤ) + 1) ×ˢ actionBox d m
  let F₂ : Set (ℝ × (Fin d → ℝ)) := Set.Icc (l : ℝ) (l + 1) ×ˢ actionBox d m
  have hF₁_closed : IsClosed F₁ := isClosed_Icc.prod (isCompact_actionBox d m).isClosed
  have hF₂_closed : IsClosed F₂ := isClosed_Icc.prod (isCompact_actionBox d m).isClosed
  have h_on₁ : ContinuousOn (fun p : ℝ × (Fin d → ℝ) ↦ g p.1 p.2) F₁ :=
    (hB_cont (l - 1) m).continuousOn.congr fun p hp ↦
      hg_eq (l - 1) m hp.1 (mem_actionBox_iff.mp hp.2)
  have h_on₂ : ContinuousOn (fun p : ℝ × (Fin d → ℝ) ↦ g p.1 p.2) F₂ :=
    (hB_cont l m).continuousOn.congr fun p hp ↦
      hg_eq l m hp.1 (mem_actionBox_iff.mp hp.2)
  have h_union : ContinuousOn (fun p : ℝ × (Fin d → ℝ) ↦ g p.1 p.2) (F₁ ∪ F₂) :=
    h_on₁.union_of_isClosed h_on₂ hF₁_closed hF₂_closed
  let U : Set (ℝ × (Fin d → ℝ)) :=
    Set.Ioo ((l : ℝ) - 1) ((l : ℝ) + 1) ×ˢ
      Set.pi Set.univ fun _ : Fin d ↦ Set.Ioo (-(m : ℝ)) (m : ℝ)
  have hU_open : IsOpen U :=
    isOpen_Ioo.prod (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo)
  have hx₀_U : (x₀, j₀) ∈ U := by
    refine ⟨⟨by linarith [Int.floor_le x₀], Int.lt_floor_add_one x₀⟩, ?_⟩
    simp only [Set.mem_univ_pi, Set.mem_Ioo]
    intro i
    have h1 : |j₀ i| ≤ (⌈∑ k : Fin d, |j₀ k|⌉₊ : ℝ) :=
      (Finset.single_le_sum (fun k _ ↦ abs_nonneg (j₀ k)) (Finset.mem_univ i)).trans
        (Nat.le_ceil _)
    have h2 : (⌈∑ k : Fin d, |j₀ k|⌉₊ : ℝ) < (m : ℝ) := by simp [m]
    exact abs_lt.mp (h1.trans_lt h2)
  have hU_sub : U ⊆ F₁ ∪ F₂ := by
    rintro ⟨x, j⟩ ⟨hxU, hjU⟩
    have hjB : j ∈ actionBox d m := mem_actionBox_iff.mpr fun i ↦ by
      simp only [Set.mem_univ_pi, Set.mem_Ioo] at hjU
      exact (abs_lt.mpr (hjU i)).le
    rcases le_total x (l : ℝ) with hxl | hxl
    · refine Or.inl ⟨⟨?_, ?_⟩, hjB⟩
      · simp only [Int.cast_sub, Int.cast_one]
        exact hxU.1.le
      · simpa [Int.cast_sub, Int.cast_one] using hxl
    · exact Or.inr ⟨⟨hxl, hxU.2.le⟩, hjB⟩
  exact h_union.continuousAt (Filter.mem_of_superset (hU_open.mem_nhds hx₀_U) hU_sub)

private lemma monotone_glued_cells {d : ℕ}
    {B : ℤ → ℕ → ℝ → (Fin d → ℝ) → ℝ}
    {g : ℝ → (Fin d → ℝ) → ℝ}
    (hg_eq : ∀ (l : ℤ) (m : ℕ) {x : ℝ} (_ : x ∈ Set.Icc (l : ℝ) (l + 1))
      {j : Fin d → ℝ} (_ : ∀ i : Fin d, |j i| ≤ (m : ℝ)), g x j = B l m x j)
    {j : Fin d → ℝ} {m : ℕ} (hj : ∀ i : Fin d, |j i| ≤ (m : ℝ))
    (hB_mono : ∀ l : ℤ, Monotone (fun x : ℝ ↦ B l m x j)) :
    Monotone (fun x : ℝ ↦ g x j) := by
  have hx_floor : ∀ x : ℝ, x ∈ Set.Icc (⌊x⌋ : ℝ) (⌊x⌋ + 1) := fun x ↦
    ⟨Int.floor_le x, (Int.lt_floor_add_one x).le⟩
  have h_int_step : ∀ l : ℤ, g (l : ℝ) j ≤ g (((l + 1 : ℤ) : ℝ)) j := fun l ↦ by
    have h1 : g (l : ℝ) j = B l m (l : ℝ) j := hg_eq l m ⟨le_rfl, by linarith⟩ hj
    have h2 : g (((l + 1 : ℤ) : ℝ)) j = B l m ((l : ℝ) + 1) j := by
      have hx1 : (((l + 1 : ℤ) : ℝ)) ∈ Set.Icc (l : ℝ) (l + 1) := by
        simp only [Int.cast_add, Int.cast_one, Set.mem_Icc]
        exact ⟨by linarith, le_rfl⟩
      simpa only [Int.cast_add, Int.cast_one] using hg_eq l m hx1 hj
    rw [h1, h2]
    exact hB_mono l (by linarith)
  have h_int_mono : Monotone (fun l : ℤ ↦ g (l : ℝ) j) := monotone_int_of_le_succ h_int_step
  intro x₁ x₂ hx
  dsimp only
  rcases eq_or_lt_of_le (Int.floor_mono hx) with h_eq | h_lt
  · have hx₂_cell : x₂ ∈ Set.Icc (⌊x₁⌋ : ℝ) (⌊x₁⌋ + 1) := h_eq ▸ hx_floor x₂
    rw [hg_eq ⌊x₁⌋ m (hx_floor x₁) hj, hg_eq ⌊x₁⌋ m hx₂_cell hj]
    exact hB_mono ⌊x₁⌋ hx
  · have h_le₁ : g x₁ j ≤ g (((⌊x₁⌋ + 1 : ℤ) : ℝ)) j := by
      have h_end : (((⌊x₁⌋ + 1 : ℤ) : ℝ)) ∈ Set.Icc (⌊x₁⌋ : ℝ) (⌊x₁⌋ + 1) := by
        simp only [Int.cast_add, Int.cast_one, Set.mem_Icc]
        exact ⟨by linarith, le_rfl⟩
      rw [hg_eq ⌊x₁⌋ m (hx_floor x₁) hj, hg_eq ⌊x₁⌋ m h_end hj]
      simpa only [Int.cast_add, Int.cast_one] using hB_mono ⌊x₁⌋ (hx_floor x₁).2
    have h_le₂ : g (((⌊x₁⌋ + 1 : ℤ) : ℝ)) j ≤ g (⌊x₂⌋ : ℝ) j :=
      h_int_mono (Int.add_one_le_iff.mpr h_lt)
    have h_le₃ : g (⌊x₂⌋ : ℝ) j ≤ g x₂ j := by
      rw [hg_eq ⌊x₂⌋ m ⟨le_rfl, by linarith⟩ hj, hg_eq ⌊x₂⌋ m (hx_floor x₂) hj]
      exact hB_mono ⌊x₂⌋ (hx_floor x₂).1
    exact (h_le₁.trans h_le₂).trans h_le₃

/-- Under `HasStepRegularity`, `HasStepUpperEnvelope`, `HasStepLowerBound`, and completeness of
$\mathcal{H}$ with respect to $P$-null sets, there exists a version
$G : \Omega \to \mathbb{R} \to (\mathrm{Fin}\, d \to \mathbb{R}) \to \mathbb{R}$ satisfying
`IsPointwiseEssSupVersion P d ℋ (hℋ𝒢.trans h𝒢m) L G`. -/
theorem exists_pointwise_essSup_condExpVersion {ℋ 𝒢 mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {M : TransientMarket P ℱ} {d : ℕ} (hd : d < M.T)
    (hℋ𝒢 : ℋ ≤ 𝒢) (h𝒢m : 𝒢 ≤ mΩ)
    (hℋ_null : ∀ s : Set Ω, P s = 0 → MeasurableSet[ℋ] s)
    {C : ℝ} {G₀ : Ω → ℝ → (Fin (d + 1) → ℝ) → ℝ} {Gbar₀ : Ω → ℝ → ℝ}
    (hA1 : HasStepRegularity P d 𝒢 G₀) (hA2 : HasStepUpperEnvelope P d C G₀ Gbar₀)
    (hA3 : HasStepLowerBound P M d 𝒢 G₀)
    {L : Ω → ℝ → (Fin d → ℝ) → ℝ → ℝ} (hL : IsCondExpVersion M d ℋ G₀ L) :
    ∃ G : Ω → ℝ → (Fin d → ℝ) → ℝ,
      IsPointwiseEssSupVersion P d ℋ (hℋ𝒢.trans h𝒢m) L G := by
  have hℋ : ℋ ≤ mΩ := hℋ𝒢.trans h𝒢m
  choose K hK_meas hK_one hK_cut using fun (l : ℤ) (m : ℕ) ↦
    exists_actionCutoff_le hd hℋ𝒢 h𝒢m hℋ_null hA1 hA2 hA3 hL l m
  let B : ℤ → ℕ → Ω → ℝ → (Fin d → ℝ) → ℝ := fun l m ω x j ↦
    sSup ((fun h : ℝ ↦ L ω x j h) '' Set.Icc (-(K l m ω : ℝ)) (K l m ω : ℝ))
  have hB_cont : ∀ (l : ℤ) (m : ℕ) (ω : Ω),
      Continuous (fun p : ℝ × (Fin d → ℝ) ↦ B l m ω p.1 p.2) := fun l m ω ↦
    continuous_sSup_Icc_of_continuous (hL.continuous ω) (Nat.cast_nonneg (K l m ω))
  have hB_cell : ∀ (l : ℤ) (m : ℕ) {x : ℝ} (_ : x ∈ Set.Icc (l : ℝ) (l + 1))
      {j : Fin d → ℝ} (_ : ∀ i : Fin d, |j i| ≤ (m : ℝ)),
      Measurable[ℋ] (fun ω ↦ B l m ω x j) ∧
        IsFamilyEssSup (P.trim hℋ) (actionPayoffFamily ℋ L x j) (fun ω ↦ B l m ω x j) :=
    fun l m _ hx _ hj ↦
      isFamilyEssSup_sSup_Icc_cell hℋ hℋ_null hL (hK_meas l m) (hK_one l m) (hK_cut l m) hx hj
  let m₀ : (Fin d → ℝ) → ℕ := fun j ↦ ⌈∑ i : Fin d, |j i|⌉₊
  have hm₀_le : ∀ (j : Fin d → ℝ) (i : Fin d), |j i| ≤ (m₀ j : ℝ) := fun j i ↦
    (Finset.single_le_sum (fun k _ ↦ abs_nonneg (j k)) (Finset.mem_univ i)).trans
      (Nat.le_ceil _)
  have hx_floor : ∀ x : ℝ, x ∈ Set.Icc (⌊x⌋ : ℝ) (⌊x⌋ + 1) := fun x ↦
    ⟨Int.floor_le x, (Int.lt_floor_add_one x).le⟩
  let G_raw : Ω → ℝ → (Fin d → ℝ) → ℝ := fun ω x j ↦ B ⌊x⌋ (m₀ j) ω x j
  let E_agree : Set Ω :=
    ⋂ (q : ℤ × ℤ × ℕ × ℕ × ℚ × (Fin d → ℚ))
      (_ : (q.2.2.2.2.1 : ℝ) ∈
        Set.Icc (q.1 : ℝ) (q.1 + 1) ∩ Set.Icc (q.2.1 : ℝ) (q.2.1 + 1))
      (_ : ∀ i : Fin d, |(q.2.2.2.2.2 i : ℝ)| ≤ (min q.2.2.1 q.2.2.2.1 : ℕ)),
      {ω : Ω | B q.1 q.2.2.1 ω (q.2.2.2.2.1 : ℝ) (fun i ↦ (q.2.2.2.2.2 i : ℝ)) =
        B q.2.1 q.2.2.2.1 ω (q.2.2.2.2.1 : ℝ) (fun i ↦ (q.2.2.2.2.2 i : ℝ))}
  have hE_agree_meas : MeasurableSet[ℋ] E_agree := by
    refine MeasurableSet.iInter fun ⟨l₁, l₂, m₁, m₂, qx, qj⟩ ↦
      MeasurableSet.iInter fun hqx ↦ MeasurableSet.iInter fun hqj ↦ ?_
    exact measurableSet_eq_fun
      (hB_cell l₁ m₁ hqx.1 fun i ↦ (hqj i).trans (Nat.cast_le.mpr (min_le_left m₁ m₂))).1
      (hB_cell l₂ m₂ hqx.2 fun i ↦ (hqj i).trans (Nat.cast_le.mpr (min_le_right m₁ m₂))).1
  have hE_agree_ae : ∀ᵐ ω ∂P, ω ∈ E_agree := by
    simp only [E_agree, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [ae_all_iff]
    rintro ⟨l₁, l₂, m₁, m₂, qx, qj⟩
    by_cases h : ((qx : ℝ) ∈ Set.Icc (l₁ : ℝ) (l₁ + 1) ∩ Set.Icc (l₂ : ℝ) (l₂ + 1)) ∧
        ∀ i : Fin d, |(qj i : ℝ)| ≤ (min m₁ m₂ : ℕ)
    · have h_eq :=
        (hB_cell l₁ m₁ h.1.1 fun i ↦ (h.2 i).trans (Nat.cast_le.mpr (min_le_left m₁ m₂))).2.ae_eq
          (hB_cell l₂ m₂ h.1.2 fun i ↦ (h.2 i).trans (Nat.cast_le.mpr (min_le_right m₁ m₂))).2
      exact (ae_of_ae_trim hℋ h_eq).mono fun _ hω _ _ ↦ hω
    · exact Filter.Eventually.of_forall fun _ h₁ h₂ ↦ False.elim (h ⟨h₁, h₂⟩)
  let E_mono : Set Ω :=
    {ω : Ω | ∀ (x₁ x₂ : ℝ), x₁ ≤ x₂ → ∀ (j : Fin d → ℝ) (h : ℝ), L ω x₁ j h ≤ L ω x₂ j h}
  have hE_mono_ae : ∀ᵐ ω ∂P, ω ∈ E_mono := condExpVersion_mono hd h𝒢m hA1 hA2 hA3 hL
  have hE_mono_meas : MeasurableSet[ℋ] E_mono := by
    simpa only [compl_compl] using (hℋ_null (E_monoᶜ) (ae_iff.mp hE_mono_ae)).compl
  let Ω_good : Set Ω := E_agree ∩ E_mono
  have hΩ_good_meas : MeasurableSet[ℋ] Ω_good := hE_agree_meas.inter hE_mono_meas
  have hΩ_good_ae : ∀ᵐ ω ∂P, ω ∈ Ω_good := hE_agree_ae.and hE_mono_ae
  have hG_raw_eq_B : ∀ {ω : Ω}, ω ∈ E_agree → ∀ (l : ℤ) (m : ℕ) {x : ℝ}
      (_ : x ∈ Set.Icc (l : ℝ) (l + 1)) {j : Fin d → ℝ} (_ : ∀ i : Fin d, |j i| ≤ (m : ℝ)),
      G_raw ω x j = B l m ω x j := fun {ω} hω l m x hx j hj ↦
    eq_on_cell_overlap_of_rat_eq (hB_cont ⌊x⌋ (m₀ j) ω) (hB_cont l m ω)
      (fun qx qj hqx hqj ↦ by
        simp only [E_agree, Set.mem_iInter, Set.mem_ofPred_eq] at hω
        exact hω (⌊x⌋, l, m₀ j, m, qx, qj) hqx hqj)
      (hx_floor x) hx (hm₀_le j) hj
  let G : Ω → ℝ → (Fin d → ℝ) → ℝ := fun ω x j ↦ Ω_good.indicator (fun ω' ↦ G_raw ω' x j) ω
  have hG_cont : ∀ ω : Ω, Continuous (fun p : ℝ × (Fin d → ℝ) ↦ G ω p.1 p.2) := fun ω ↦ by
    by_cases hω : ω ∈ Ω_good
    · have h_fn : (fun p : ℝ × (Fin d → ℝ) ↦ G ω p.1 p.2) =
          fun p : ℝ × (Fin d → ℝ) ↦ G_raw ω p.1 p.2 :=
        funext fun _ ↦ Set.indicator_of_mem hω _
      rw [h_fn]
      exact continuous_glued_cells (fun l m ↦ hB_cont l m ω) (hG_raw_eq_B hω.1)
    · have h_fn : (fun p : ℝ × (Fin d → ℝ) ↦ G ω p.1 p.2) = 0 :=
        funext fun _ ↦ Set.indicator_of_notMem hω _
      rw [h_fn]
      exact continuous_const
  have hG_mono : ∀ (ω : Ω) (j : Fin d → ℝ), Monotone (fun x : ℝ ↦ G ω x j) := fun ω j ↦ by
    by_cases hω : ω ∈ Ω_good
    · have h_fn : (fun x : ℝ ↦ G ω x j) = fun x : ℝ ↦ G_raw ω x j :=
        funext fun _ ↦ Set.indicator_of_mem hω _
      rw [h_fn]
      exact monotone_glued_cells (B := fun l m x' j' ↦ B l m ω x' j') (hG_raw_eq_B hω.1)
        (hm₀_le j) fun l ↦
          monotone_sSup_Icc_of_monotone (hL.continuous ω) hω.2 (Nat.cast_nonneg _) j
    · intro _ _ _
      simp [G, Set.indicator_of_notMem hω]
  have hG_pt_meas : ∀ p : ℝ × (Fin d → ℝ), Measurable[ℋ] (fun ω ↦ G ω p.1 p.2) := fun p ↦
    ((hB_cell ⌊p.1⌋ (m₀ p.2) (hx_floor p.1) (hm₀_le p.2)).1).indicator hΩ_good_meas
  have hG_joint_meas :
      Measurable[ℋ.prod inferInstance] (fun p : Ω × ℝ × (Fin d → ℝ) ↦ G p.1 p.2.1 p.2.2) :=
    @measurable_of_continuous_right_of_measurable_denseSeq Ω (ℝ × (Fin d → ℝ)) ℝ
      ℋ _ _ _ _ _ _ _ _ (fun p ↦ G p.1 p.2.1 p.2.2)
      (TopologicalSpace.denseSeq (ℝ × (Fin d → ℝ)))
      (TopologicalSpace.denseRange_denseSeq (ℝ × (Fin d → ℝ)))
      hG_cont (fun i ↦ hG_pt_meas _)
  refine ⟨G, isPointwiseEssSupVersion_iff P d ℋ hℋ L G |>.mpr
    ⟨hG_joint_meas, hG_cont, hG_mono, fun x j ↦ ?_⟩⟩
  have h_raw_ess := (hB_cell ⌊x⌋ (m₀ j) (hx_floor x) (hm₀_le j)).2
  have h_ae_eq : (fun ω ↦ G_raw ω x j) =ᵐ[P.trim hℋ] fun ω ↦ G ω x j :=
    (ae_trim_iff_ae_of_null hℋ hℋ_null).mpr
      (hΩ_good_ae.mono fun ω hω ↦ (Set.indicator_of_mem hω (fun ω' ↦ G_raw ω' x j)).symm)
  exact h_raw_ess.congr_ae h_ae_eq

end PointwiseEssSupConstruction

end Papers.arxiv_2511_12093
